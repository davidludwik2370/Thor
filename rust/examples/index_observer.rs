//! Test-side observations of the production resolver and lowering pass.
//! Takes pairs of source and parser-output files. No changes to the driver.
use serde_json::{json, Value};
use std::{env, fs, path::PathBuf};
use thor_compiler::{
    ast::{NodeId, Source},
    lower::Lower,
    semantics::{Constant, Ref, Resolver, Type},
};

fn facts(r: &mut Resolver<'_>, node: NodeId) -> Value {
    let at = Ref { file: 0, node };
    let ty = r.type_of(at);
    let int =
        |t: &Type| matches!(t, Type::Scalar { name, untyped: false } if name.as_str() == "int");
    let tag = match &ty {
        Type::Slice(t) if int(t) => "slice",
        t if int(t) => "int",
        Type::Constant(Constant::Integer(_)) => "literal",
        Type::Scalar {
            name,
            untyped: true,
        } if name.as_str() == "int" => "literal",
        _ => panic!("unexpected operand type {ty:?}"),
    };
    let binding = r.symbol(at).map(|i| {
        let s = &r.symbols[i];
        json!([
            s.scope.0,
            s.reference.node.0,
            s.name_node.0,
            s.index,
            s.annotation.map(|a| a.0),
            s.parameter,
            s.name
        ])
    });
    json!([node.0, tag, binding, r.constant_int(at)])
}

fn main() {
    let mut args = env::args_os().skip(1);
    while let Some(path) = args.next() {
        let raw = fs::read_to_string(&path).unwrap();
        let packet = fs::read(args.next().expect("missing parser response")).unwrap();
        let mut sources = [Source::from_frontend(
            PathBuf::from(path),
            raw,
            serde_json::from_slice(&packet).unwrap(),
            true,
        )
        .unwrap()];
        // Project discovery selects this support name for an empty collection map.
        sources[0].support_collection = "__thor_runtime".into();
        let src = &sources[0];
        let idx = NodeId(src.nodes.iter().position(|n| n.kind == "Index").unwrap());
        let base = src.role(idx, "expr").unwrap();
        let bound = src.role(idx, "index").unwrap();
        let mut r = Resolver::new(&sources);
        let first = [facts(&mut r, base), facts(&mut r, bound)];
        let second = [facts(&mut r, bound), facts(&mut r, base)];
        let (code, errors) = Lower::new(0, &mut r).unwrap().finish().unwrap();
        let mut cold = Resolver::new(&sources);
        let (other, more) = Lower::new(0, &mut cold).unwrap().finish().unwrap();
        if !errors.is_empty() || !more.is_empty() || code.text != other.text {
            panic!("resolver query order changed lowering");
        }
        println!(
            "{}",
            json!({"index":idx.0,"first":first,"second":second,"text":code.text})
        );
    }
}
