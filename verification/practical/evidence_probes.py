"""Read-only observation points for an isolated copy of the production analyzers.

These insertions sample existing facts. No extra search, decisions or state
fields. A changed anchor stops the job until the observer has been reviewed.
"""
from contextlib import contextmanager
import subprocess

from . import isolated
from .checks import ROOT, require
from .mutation_campaign import revision


COMMON = r"""
mod evidence {
    use crate::semantics::{Ref, Resolver, Substitutions, Type};
    use std::io::Write;
    pub(crate) fn site(r: &Resolver, at: Ref) -> usize {
        let s = &r.sources[at.file];
        if !s.thor || s.excluded || s.shared_native { panic!("site outside the observed source"); }
        s.node(at.node).span.start
    }
    pub(crate) fn types(b: &Substitutions) -> serde_json::Value {
        let mut m = serde_json::Map::new();
        for (k, t) in b {
            let Type::Scalar { name, untyped: false } = t else { panic!("outside scalar evidence"); };
            m.insert(k.clone(), serde_json::json!(name));
        }
        serde_json::Value::Object(m)
    }
    pub(crate) fn limits(event: serde_json::Value) {
        if std::env::var_os("THOR_OBSERVE_LIMITS").is_some() { log(event); }
    }
    pub(crate) fn log(event: serde_json::Value) {
        let path = std::env::var_os("THOR_OBSERVE").expect("missing observer destination");
        let mut file = std::fs::OpenOptions::new().create(true).append(true).open(path).unwrap();
        writeln!(file, "{event}").unwrap();
    }
}
"""

OWNERS = r"""
fn observed(r: &Resolver, o: &Origin) -> Json {
    match o {
        Origin::Owned(a, i) => json!([site(r,*a),i]),
        Origin::Input(i,p) if p.is_empty() => json!(["input",i]),
        Origin::Static => json!(["static"]),
        Origin::Stack(a) => json!(["local",site(r,*a)]),
        _ => panic!("outside flat owner evidence: {o:?}"),
    }
}
fn refs(r: &Resolver, v: &Value) -> Vec<Json> {
    let mut origins = BTreeSet::new();
    v.origins(&mut origins);
    origins.iter().map(|o| observed(r,o)).collect()
}
fn effects(r: &Resolver, s: &Summary) -> Json {
    json!([s.complete, s.reads.iter().map(|o| observed(r,o)).collect::<Vec<_>>(),
           s.results.iter().map(|v| refs(r,v)).collect::<Vec<_>>()])
}
"""

# Insert immediately before the indicated statement.
HOOKS = {
    "fnsafety": [
        ('let _phase = crate::profile::span("analysis.fn_safety");',
         'watch::log(json!(["analysis", plan.is_some(), r.sources.iter().filter(|s|s.thor && !s.excluded && !s.shared_native).map(|s|crate::digest::sha256(s.raw.as_bytes())).collect::<Vec<_>>() ]));'),
        ('state.life.insert(origin.clone(), LIVE);\n        state.releases.remove(&origin);',
         'watch::log(json!(["fresh",observed(self.r,&origin)]));'),
        ('if matches!(&origin, Origin::Input(..)) {\n                frame.reads.insert(origin.clone());', """
         if !matches!(usage, StorageUse::Return(_)) {
             watch::log(json!([if matches!(usage, StorageUse::Read) {"read"} else {"cleanup"},
                 watch::site(self.r,at), observed(self.r,&origin),state.life.get(&origin)]));
         }"""),
    ],
    "fnsafety_contracts": [
        ('self.store_memory(state, frame, &locations, &new, at, true);\n        if let Some(nil_state)', """
         watch::log(json!(["grow",watch::site(self.r,at),name,
            old.refs.iter().map(|o| observed(self.r,o)).collect::<Vec<_>>(),
            new.refs.iter().map(|o| observed(self.r,o)).collect::<Vec<_>>(),
            length,capacity,required,new.length,new.capacity,stable]));"""),
    ],
    "fnsafety_flow": [
        ('if exit.control == Control::Stop {\n                continue;\n            }\n            if prior_result', """
         if exit.control == Control::Stop {
             watch::log(json!(["stop", watch::site(self.r,exit.at),
                 exit.state.life.iter().map(|(o,l)| (observed(self.r,o),l)).collect::<Vec<_>>()]));
         }"""),
        ('crate::profile::count("fn_safety.summary_hits", 1);',
         'watch::log(json!(["reuse",watch::site(self.r,procedure),watch::types(&bindings),entry.is_empty(),effects(self.r,summary)]));'),
        ('let mut frame = Frame {',
         'watch::log(json!(["enter",watch::site(self.r,procedure),watch::types(&bindings),entry.is_empty()]));'),
        ('for (index, value) in exit.values.iter().enumerate() {', """
         watch::log(json!(["exit", watch::site(self.r,exit.at),
            exit.values.iter().map(|v| refs(self.r,v)).collect::<Vec<_>>(),
            exit.state.life.iter().map(|(o,l)| (observed(self.r,o),l)).collect::<Vec<_>>()]));
         """),
        ('self.active.remove(&key);\n        self.summaries.insert(key, summary.clone());',
         'watch::log(json!(["publish",watch::site(self.r,procedure),effects(self.r,&summary)]));'),
        ('let kind = self.kind(at).to_string();\n        let mut exits = match kind.as_str() {',
         'watch::log(json!(["stmt",watch::site(self.r,at),self.kind(at)]));'),
    ],
    "fnsafety_expr": [
        ('let repeated = !state.opaque_calls.insert(at);',
         'watch::log(json!(["indirect",watch::site(self.r,at),callable.callbacks.iter().map(|o| observed(self.r,o)).collect::<Vec<_>>() ]));'),
        ('let mut summary = self.procedure(procedure, bindings.clone(), EntryFacts::new(), depth + 1);',
         '''watch::log(json!(["call",watch::site(self.r,at),watch::site(self.r,procedure),watch::types(bindings),
                    actuals.iter().map(|v| refs(self.r,v)).collect::<Vec<_>>() ]));'''),
        ('let input_state = branch.clone();',
         'watch::log(json!(["consume",watch::site(self.r,at),effects(self.r,&summary)]));'),
    ],
    "memory_scalar": [
        ('let mut check = checker(r, proc, procedures, values::Shapes::new(r, folded), proofs, startup, detailed, coverage);',
         'watch::log(json!(["structural",watch::site(r,proc)]));'),
        ('let result = self.stmt_proof(at, depth);',
         'watch::log(json!(["struct-stmt",watch::site(self.r,at)]));'),
        ('if result && self.cleanup.is_some(){self.cleanup_statement(at);}',
         'watch::log(json!(["struct-checked",watch::site(self.r,at),result]));'),
        ('*extra = check.gap;',
         'watch::log(json!(["struct-end",safe,matches!(check.window, Window::Cold | Window::Closed)]));'),
    ],
    "memory_arrays": [
        ('self.coverage.checked(at);\n        if at != value { self.coverage.checked(value); }',
         'watch::log(json!(["struct-tuple",watch::site(self.r,at),watch::site(self.r,proc),watch::types(&bindings),layout.iter().map(|v| *v == Local::SliceOwner).collect::<Vec<_>>()]));'),
        ('        Some(result)\n    }\n\n    fn checked_inputs(',
         'watch::log(json!(["struct-call",watch::site(self.r,at),watch::site(self.r,proc),watch::types(&bindings),owner]));'),
    ],
    "memory_verdict": [
        ('let (maximum, message) = kind.details();',
         'watch::limits(json!(["limit",kind,kind.details().0,watch::site(r,at)]));'),
        ('if runs > EXECUTIONS {',
         'watch::limits(json!(["pending",runs,path,pending.len(),watch::site(&r,origin)]));'),
        ('report.verdict = decision::verdict(closed_start && verified, witness, complete, alternative);',
         'watch::limits(json!(["decision",closed_start && verified,witness,complete,alternative]));'),
        ('let outcome=execution.main(main[0]);', 'watch::log(json!(["path",path]));'),
        ('if execution.uses_runtime {startup.runtime(main[0]);}', """
         watch::log(match &outcome {
             Ok(()) => json!(["end","normal"]),
             Err(execution::Stop::Branch(at)) => json!(["end","fork",watch::site(&r,*at)]),
             Err(execution::Stop::Trap(at)) => json!(["end","trap",at.map(|a|watch::site(&r,a))]),
             Err(execution::Stop::Violation(_)) => json!(["end","violation"]),
             Err(execution::Stop::Gap(_)) => json!(["end","gap"]),
         });"""),
    ],
    "memory_execution": [
        ('*old = decision::observe(*old, !matches!(flow, Flow::Next));',
         'watch::limits(json!(["successor",watch::site(self.r,a),watch::site(self.r,site),!matches!(flow, Flow::Next)]));'),
        ('Err(Stop::Gap(Event::limit(self.r, a, limit, &self.calls, self.detailed)))',
         'watch::limits(json!(["spent",self.steps,depth]));'),
        ('self.step(site, depth)?;\n        let recursive = self.calls.contains(&proc)',
         'watch::log(json!(["invoke",watch::site(self.r,site),watch::site(self.r,proc)]));'),
        ('self.record(a, format!("The condition evaluates to {taken}."));',
         'watch::log(json!(["if",watch::site(self.r,a),taken]));'),
        ('self.record(site, "Run the deferred statement with its current bindings.");',
         'watch::log(json!(["defer",watch::site(self.r,site)]));'),
        ('match access::check(Op::Release, whole, !self.allocations[id].freed) {',
         'watch::log(json!(["free",watch::site(self.r,a),id,whole,self.allocations[id].freed]));'),
        ('match access::check(Op::Access, n < len, !self.released(id)) {',
         'watch::log(json!(["index",watch::site(self.r,a),id,start,len,n,self.released(id)]));'),
        ('match access::check(Op::Project, lo <= hi && hi <= len, live) {',
         'watch::log(json!(["slice",watch::site(self.r,a),lo,hi,len,live]));'),
        ('self.allocations.push(Allocation {\n            site: a,\n            local: false,\n            region,',
         'watch::log(json!(["alloc",watch::site(self.r,a),id,n]));'),
    ],
    "memory_execution_rows": [
        ('self.buffers.insert(id);\n        if success', '''
         watch::log(json!(["buffer",watch::site(self.r,at),id,len,cap]));'''),
        ('self.coverage.checked(at);\n                return Ok(true);', '''
         watch::log(json!(["retained",watch::site(self.r,at),id,len,cap]));'''),
        ('frame.insert(\n            name,\n            Value::Buffer {', '''
         watch::log(json!(["resize",watch::site(self.r,at),id,new_len,new_cap]));'''),
    ],
    "memory_execution_callbacks": [
        ('Ok(Value::Callback(self.callbacks.tables[id][i]))',
         'watch::log(json!(["slot",watch::site(self.r,at),id,i,match self.callbacks.tables[id][i] { Target::Body(p) => watch::site(self.r,p), _ => panic!("unknown slot") }]));'),
        ('entries[i] = target;',
         'watch::log(json!(["store",watch::site(self.r,at),id,i,match target { Target::Body(p) => watch::site(self.r,p), _ => panic!("unknown store") }]));'),
        ('self.output_frames.push((proc, outputs, bindings));',
         'watch::log(json!(["factory",watch::site(self.r,site),watch::site(self.r,proc),watch::types(&bindings),mark]));'),
        ('self.record(\n                site,\n                format!(\n                    "Transfer ownership',
         'watch::log(json!(["transfer",watch::site(self.r,site),id]));'),
        ('let s = &self.r.sources[proc.file];\n            let at = |node| Ref { node, ..proc };',
         'watch::log(json!(["use",watch::site(self.r,call),watch::site(self.r,proc),watch::types(&bindings)]));'),
    ],
}


def instrument(root):
    base = (root / 'rust/src').resolve()
    require(base != (ROOT/'rust/src').resolve(), "need isolated observer copy")
    prepared = {}
    for module, hooks in HOOKS.items():
        path = base / (module + '.rs')
        text = path.read_text()
        for anchor, probe in hooks:
            require(text.count(anchor) == 1, f"review {module} observer at {anchor!r}")
            text = text.replace(anchor, probe + '\n' + anchor)
        text += '\nuse crate::evidence as watch;\n'
        if module == 'fnsafety':
            text += '\nuse crate::evidence::site;\n' + OWNERS
        prepared[path] = text
    with (base/'lib.rs').open('a') as f:
        f.write(COMMON)
    for path, text in prepared.items():
        path.write_text(text)


@contextmanager
def observer():
    with isolated.workspace() as root:
        require(revision(root) == revision(ROOT), 'observer snapshot differs from compiler sources')
        instrument(root)
        try:
            binary = isolated.compile_variant(root)
        except subprocess.CalledProcessError as failure:
            raise RuntimeError(failure.stderr[-3000:]) from failure
        yield binary
