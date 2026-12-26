//! Index decisions, dispatch statements and macro inputs before expansion.
//! Expansion itself belongs to the documented Rust toolchain assumption.
use proc_macro2::{TokenStream, TokenTree};
use std::{env, fs, process::ExitCode};
use syn::{
    parse::Parser,
    spanned::Spanned,
    visit::{self, Visit},
    BinOp, Expr,
};

// The generated dispatchers receive labelled Rust blocks. Keep them in
// the pre-expansion inventory, including nested control flow and exits.
struct Probes {
    args: Vec<Expr>,
    cases: Vec<(syn::Ident, syn::Block)>,
}

impl syn::parse::Parse for Probes {
    fn parse(input: syn::parse::ParseStream<'_>) -> syn::Result<Self> {
        let args =
            syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_separated_nonempty(input)?;
        input.parse::<syn::Token![;]>()?;
        let mut cases = Vec::new();
        while !input.is_empty() {
            cases.push((input.parse()?, input.parse()?));
        }
        Ok(Self {
            args: args.into_iter().collect(),
            cases,
        })
    }
}

fn probes(m: &syn::Macro) -> bool {
    let mut path = m.path.segments.iter().map(|s| &s.ident);
    matches!((path.next(), path.next(), path.next()), (Some(a), Some(b), None)
        if a == "render_plan" && (b == "early" || b == "typed"))
}

struct Cases<'a> {
    path: &'a str,
    function: String,
}

impl Cases<'_> {
    fn embedded(&self, name: &str, input: TokenStream, span: proc_macro2::Span) {
        if name == "include_str" {
            match syn::parse2::<syn::LitStr>(input) {
                Ok(path) if !path.value().contains(['\n', '\r', '\t']) => {
                    self.record(&format!("include:{}", path.value()), span);
                }
                _ => self.record("opaque", span),
            }
        }
    }
    fn record(&self, kind: &str, span: proc_macro2::Span) {
        let p = span.start();
        let q = span.end();
        println!(
            "{}\t{}\t{}\t{}:{}-{}:{}",
            self.path, self.function, kind, p.line, p.column, q.line, q.column
        );
    }

    // syn deliberately treats a macro's arguments as a token stream. Do not
    // discard nested templates such as json!(format!(...)). String contents
    // are single tokens and cannot introduce fictitious macro calls.
    fn nested(&self, stream: TokenStream) {
        let tokens: Vec<_> = stream.into_iter().collect();
        for (i, token) in tokens.iter().enumerate() {
            if let TokenTree::Group(group) = token {
                if i >= 2 {
                    if let (TokenTree::Ident(name), TokenTree::Punct(bang)) =
                        (&tokens[i - 2], &tokens[i - 1])
                    {
                        if bang.as_char() == '!' && name != "if" {
                            let mut path = name.to_string();
                            let mut j = i - 2;
                            while let [prefix @ .., TokenTree::Ident(segment), TokenTree::Punct(a), TokenTree::Punct(b)] =
                                &tokens[..j]
                            {
                                if a.as_char() != ':' || b.as_char() != ':' {
                                    break;
                                }
                                path = format!("{segment}::{path}");
                                j = prefix.len();
                            }
                            self.record(&format!("nested:{path}"), group.span());
                            self.embedded(&path, group.stream(), group.span());
                        }
                    }
                }
                self.nested(group.stream());
            }
        }
    }
}

impl<'ast> Visit<'ast> for Cases<'_> {
    fn visit_item_impl(&mut self, n: &'ast syn::ItemImpl) {
        if self.path == "rust/src/emit.rs" && n.trait_.is_none() {
            if let syn::Type::Path(p) = n.self_ty.as_ref() {
                if p.path.is_ident("Code") {
                    for item in &n.items {
                        if let syn::ImplItem::Fn(f) = item {
                            self.record(&format!("fragment:{}", f.sig.ident), f.sig.span());
                        } else {
                            self.record("opaque", item.span());
                        }
                    }
                }
            }
        }
        visit::visit_item_impl(self, n);
    }

    fn visit_item_mod(&mut self, n: &'ast syn::ItemMod) {
        if !n.attrs.iter().any(|a| {
            a.path().is_ident("cfg") && a.parse_args::<syn::Ident>().is_ok_and(|id| id == "test")
        }) {
            visit::visit_item_mod(self, n);
        }
    }

    fn visit_item_fn(&mut self, n: &'ast syn::ItemFn) {
        let old = std::mem::replace(&mut self.function, n.sig.ident.to_string());
        self.record("fn", n.span());
        visit::visit_item_fn(self, n);
        self.function = old;
    }

    fn visit_impl_item_fn(&mut self, n: &'ast syn::ImplItemFn) {
        let old = std::mem::replace(&mut self.function, n.sig.ident.to_string());
        self.record("method", n.span());
        if self.function == "render_inner" {
            for s in &n.block.stmts {
                self.record("dispatch", s.span());
                if let syn::Stmt::Macro(stmt) = s {
                    if probes(&stmt.mac) {
                        if let Ok(plan) = syn::parse2::<Probes>(stmt.mac.tokens.clone()) {
                            for (label, _) in plan.cases {
                                self.record("dispatch", label.span());
                            }
                        }
                    }
                }
            }
        }
        visit::visit_impl_item_fn(self, n);
        self.function = old;
    }

    fn visit_trait_item_fn(&mut self, n: &'ast syn::TraitItemFn) {
        let old = std::mem::replace(&mut self.function, n.sig.ident.to_string());
        self.record("trait", n.span());
        visit::visit_trait_item_fn(self, n);
        self.function = old;
    }

    fn visit_expr(&mut self, n: &'ast Expr) {
        match n {
            Expr::MethodCall(e) => {
                let method = e.method.to_string();
                match method.as_str() {
                    "module" | "native" if e.args.len() == 1 => {
                        let arg = &e.args[0];
                        let name = match arg {
                            Expr::Lit(syn::ExprLit {
                                lit: syn::Lit::Str(s),
                                ..
                            }) => s.value(),
                            _ => format!("{}#{}", self.path, self.function),
                        };
                        if name.contains(['\t', '\n', '\r']) {
                            self.record("opaque", e.span());
                        } else {
                            self.record(&format!("{method}:{name}"), e.span());
                        }
                    }
                    "g" | "gen" | "helper_call" | "splice" | "copy" | "region" | "witness"
                    | "at_use" | "expansion" | "annotated" => {
                        self.record(&format!("emit:{method}"), e.span());
                    }
                    _ => (),
                }
            }
            Expr::Call(e) => {
                if let Expr::Path(p) = e.func.as_ref() {
                    let mut path = p.path.segments.iter().rev();
                    if let (Some(method), Some(ty)) = (path.next(), path.next()) {
                        if ty.ident == "Code" {
                            self.record(&format!("emit:Code::{}", method.ident), e.span());
                        }
                    }
                }
            }
            Expr::If(e) => {
                self.record("if", e.cond.span());
                self.record("then", e.then_branch.span());
                if let Some((_, other)) = &e.else_branch {
                    self.record("else", other.span());
                } else {
                    self.record("fallthrough", e.if_token.span);
                }
            }
            Expr::Match(e) => self.record("match", e.expr.span()),
            Expr::Binary(e) if matches!(e.op, BinOp::And(_) | BinOp::Or(_)) => {
                self.record("short-circuit", n.span())
            }
            Expr::Try(_) => self.record("propagate", n.span()),
            Expr::ForLoop(_) | Expr::Loop(_) | Expr::While(_) => self.record("loop", n.span()),
            Expr::Closure(_) => self.record("closure", n.span()),
            Expr::Return(_) | Expr::Break(_) | Expr::Continue(_) => self.record("exit", n.span()),
            Expr::Verbatim(_) => self.record("opaque", n.span()),
            _ => (),
        }
        visit::visit_expr(self, n);
    }

    fn visit_arm(&mut self, n: &'ast syn::Arm) {
        self.record("arm", n.span());
        if let Some((_, guard)) = &n.guard {
            self.record("guard", guard.span());
        }
        visit::visit_arm(self, n);
    }

    fn visit_local(&mut self, n: &'ast syn::Local) {
        if let Some((_, otherwise)) = n.init.as_ref().and_then(|i| i.diverge.as_ref()) {
            self.record("let-else", otherwise.span());
        }
        visit::visit_local(self, n);
    }

    fn visit_macro(&mut self, n: &'ast syn::Macro) {
        self.record("macro", n.span());
        let name = n
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::");
        self.record(&format!("invoke:{name}"), n.span());
        self.embedded(&name, n.tokens.clone(), n.span());
        if probes(n) {
            match syn::parse2::<Probes>(n.tokens.clone()) {
                Ok(plan) => {
                    for e in &plan.args {
                        self.visit_expr(e);
                    }
                    for (_, body) in &plan.cases {
                        self.visit_block(body);
                    }
                }
                Err(_) => self.record("opaque", n.span()),
            }
            return;
        }
        // These macros consume comma-separated Rust expressions. Visiting
        // them also sees conditionals inside generated helper arguments.
        if matches!(
            name.as_str(),
            "format"
                | "write"
                | "print"
                | "println"
                | "eprint"
                | "eprintln"
                | "run"
                | "same_prefix"
                | "known"
                | "vec"
                | "concat"
        ) {
            let args = syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated;
            if let Ok(exprs) = args.parse2(n.tokens.clone()) {
                for e in &exprs {
                    self.visit_expr(e);
                }
                return;
            }
            if name == "vec" {
                if let Ok(e) = syn::parse2::<syn::ExprRepeat>(
                    proc_macro2::TokenTree::Group(proc_macro2::Group::new(
                        proc_macro2::Delimiter::Bracket,
                        n.tokens.clone(),
                    ))
                    .into(),
                ) {
                    self.visit_expr(&e.expr);
                    self.visit_expr(&e.len);
                    return;
                }
            }
            self.record("opaque", n.span());
        }
        self.nested(n.tokens.clone());
        visit::visit_macro(self, n);
    }

    fn visit_item_macro(&mut self, n: &'ast syn::ItemMacro) {
        if let Some(name) = &n.ident {
            self.record(&format!("definition:{name}"), n.span());
        }
        visit::visit_item_macro(self, n);
    }

    fn visit_attribute(&mut self, n: &'ast syn::Attribute) {
        let name = n
            .path()
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::");
        self.record(&format!("attribute:{name}"), n.span());
        if name == "derive" {
            let paths = n.parse_args_with(
                syn::punctuated::Punctuated::<syn::Path, syn::Token![,]>::parse_terminated,
            );
            if let Ok(paths) = paths {
                for p in paths {
                    let kind = p
                        .segments
                        .iter()
                        .map(|s| s.ident.to_string())
                        .collect::<Vec<_>>()
                        .join("::");
                    self.record(&format!("derive:{kind}"), p.span());
                }
            } else {
                self.record("opaque", n.span());
            }
        }
        visit::visit_attribute(self, n);
    }
}

fn main() -> ExitCode {
    for path in env::args().skip(1) {
        let input = match fs::read_to_string(&path) {
            Ok(s) => s.replace("\r\n", "\n"),
            Err(e) => {
                eprintln!("{path}: {e}");
                return ExitCode::FAILURE;
            }
        };
        let file = match syn::parse_file(&input) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("{path}: {e}");
                return ExitCode::FAILURE;
            }
        };
        Cases {
            path: &path,
            function: "<module>".into(),
        }
        .visit_file(&file);
    }
    ExitCode::SUCCESS
}
