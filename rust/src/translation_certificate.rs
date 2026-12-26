//! Optional evidence for a saved host translation. All positions are half-open
//! UTF-8 byte ranges. The consumer re-derives file membership and parses both
//! snapshots. Neither path selection nor proof code comes from this document.
use crate::{diagnostic::Result, digest::sha256, project::Project};
use serde_json::json;
use std::env::consts::{ARCH, OS};

impl Project {
    pub(crate) fn translation_certificate(&self) -> Result<Vec<u8>> {
        let mut files = Vec::with_capacity(self.outputs.len());
        for (path, (file, emitted)) in &self.outputs {
            let source = &self.sources[*file];
            let mut steps = Vec::with_capacity(emitted.witnesses.len());
            for witness in &emitted.witnesses {
                let node = source.node(witness.node);
                // The signature and return operands are identified by their
                // source places, not spelling or a guessed generated name.
                let inputs: Vec<_> = node
                    .children
                    .iter()
                    .map(|child| {
                        let span = source.node(*child).span;
                        [span.start, span.end]
                    })
                    .collect();
                steps.push(json!({
                    "rule": witness.rule, "node": witness.node.0,
                    "source": [node.span.start, node.span.end],
                    "target": [witness.target.start, witness.target.end],
                    "next": witness.next, "inputs": inputs
                }));
            }
            let output = path
                .strip_prefix(&self.destination)
                .map_err(|_| crate::diagnostic::Error::new("certificate output outside project"))?;
            files.push(json!({
                "file": output.to_string_lossy().replace(std::path::MAIN_SEPARATOR, "/"),
                "source": sha256(source.raw.as_bytes()),
                "target": sha256(emitted.text.as_bytes()),
                "steps": steps
            }));
        }
        Ok(serde_json::to_vec(&json!({
            "schema":"thor-control-v1", "comptime": self.options.comptime.name(),
            "system":OS, "arch":ARCH, "profile":"checked", "files":files
        }))?)
    }
}
