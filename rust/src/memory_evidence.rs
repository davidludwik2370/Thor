//! Only complete proofs can supply this evidence. Keep observations scoped
//! to a single proof attempt and keyed by the exact allocation site.
use super::{decision, HashMap, Ref};
use decision::Kind;

#[derive(Default)]
pub(super) struct Cleanup(HashMap<Ref, Option<bool>>);

impl Cleanup {
    pub(super) fn track(sites: impl Iterator<Item = Ref>) -> Self {
        Self(sites.map(|site| (site, None)).collect())
    }

    pub(super) fn contains_key(&self, site: &Ref) -> bool {
        self.0.contains_key(site)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn unseen(&self) -> impl Iterator<Item = Ref> + '_ {
        self.0
            .iter()
            .filter_map(|(&site, state)| state.is_none().then_some(site))
    }

    pub(super) fn released(&self, site: Ref) -> bool {
        self.0.get(&site) == Some(&Some(true))
    }

    // Return whether this is the first observation of a requested site.
    // The state transition is the only way to write cleanup evidence.
    pub(super) fn observe(&mut self, site: Ref, released: bool) -> bool {
        let Some(state) = self.0.get_mut(&site) else {
            return false;
        };
        let first = state.is_none();
        *state = decision::observe(*state, released);
        first
    }

    pub(super) fn preserves(&self, old: &Self) -> bool {
        old.0.iter().all(|(site, &before)| {
            self.0
                .get(site)
                .is_some_and(|&after| decision::compatible(before, after))
        })
    }
}

// Only these four shapes are emitted by lifetime analysis. A mismatched
// code, mixed evidence, unknown schema or empty list gives no credit.
pub(super) fn classify<'a>(
    code: &str,
    evidence: &'a super::Json,
) -> Option<(Kind, &'a [super::Json])> {
    let (kind, sites) = match (code, evidence) {
        ("thor/lifetime-unknown", super::Json::Array(sites)) => (Kind::Lifetime, sites),
        ("thor/leak-unknown", super::Json::Array(sites)) => (Kind::Owner, sites),
        ("thor/leak-unknown", super::Json::Object(fields)) if fields.len() == 1 => {
            (Kind::Callback, fields.get("pmap_callback")?.as_array()?)
        }
        ("thor/cleanup-incomplete" | "thor/lifetime-unknown", super::Json::Object(fields))
            if fields.len() == 1 =>
        {
            (Kind::Budget, fields.get("cleanup_roots")?.as_array()?)
        }
        _ => return None,
    };
    (!sites.is_empty()).then_some((kind, sites))
}

#[cfg(test)]
mod tests {
    use super::super::{Coverage, NodeId, Obligation};
    use super::*;
    use serde_json::json;

    fn site(file: usize) -> Ref {
        Ref {
            file,
            node: NodeId(4),
        }
    }

    #[test]
    fn histories_track_every_exit_without_crossing_files() {
        let (a, b) = (site(0), site(1));
        for n in 0..=8 {
            for bits in 0..(1 << n) {
                let mut records = Cleanup::track([a, b].into_iter());
                let ignored = records.observe(site(2), true);
                let first = records.observe(b, true);
                assert!(!ignored && first);
                for i in 0..n {
                    let fresh = records.observe(a, bits & (1 << i) != 0);
                    assert_eq!(fresh, i == 0);
                }
                assert_eq!(records.released(a), n > 0 && bits == (1 << n) - 1);
                assert!(records.released(b));
                assert!(!records.contains_key(&site(2)));
                assert_eq!(records.unseen().count(), usize::from(n == 0));
            }
        }
    }

    #[test]
    fn independent_proof_must_preserve_previous_observations() {
        let ledger = |state: Option<bool>| {
            let mut records = Cleanup::track([site(0)].into_iter());
            if let Some(released) = state {
                records.observe(site(0), released);
            }
            records
        };
        for a in [None, Some(true), Some(false)] {
            for b in [None, Some(true), Some(false)] {
                let old = ledger(a);
                let new = ledger(b);
                assert_eq!(new.preserves(&old), a.is_none() || a == b);
            }
        }
    }

    #[test]
    fn local_advice_and_project_proofs_need_distinct_evidence() {
        use Kind::*;
        let (origin, caller) = (site(0), site(1));
        for bits in 0..64 {
            let [at, edge, partition, released, callback, audit] =
                [1, 2, 4, 8, 16, 32].map(|i| bits & i != 0);
            let mut coverage = Coverage {
                pending: [origin, caller].into_iter().collect(),
                pending_callbacks: [origin].into_iter().collect(),
                reclaimed: Cleanup::track([origin].into_iter()),
                cleanup_complete: audit,
                ..Coverage::default()
            };
            if at {
                coverage.checked(origin);
            }
            if edge {
                coverage.checked(caller);
            }
            if partition {
                coverage.closed_partitions.insert(origin);
            }
            if callback {
                coverage.pending_callbacks.remove(&origin);
            }
            coverage.reclaimed.observe(origin, released);
            for kind in [Lifetime, Owner, Callback, Budget] {
                let o = Obligation {
                    index: 0,
                    sites: vec![origin, caller],
                    kind,
                };
                let all = at && edge;
                let expect = match kind {
                    Lifetime => all || partition,
                    Owner => all && released,
                    Callback => all && callback,
                    Budget => all && audit,
                };
                let proved = o.project_proved(&coverage, true);
                assert_eq!(proved, expect);
                for extra in [false, true] {
                    let local = decision::discharge(kind, false, all, extra);
                    assert_eq!(local, all && (kind == Lifetime || (kind == Owner && extra)));
                }
            }
        }
    }

    #[test]
    fn only_exhaustive_unanimous_bypasses_cover_a_local_lifetime() {
        use Kind::*;
        let (at, other) = (site(0), site(1));
        for n in 0..=5 {
            for bits in 0..(1 << n) {
                let mut c = Coverage::default();
                c.pending.extend([at,other]);
                for i in 0..n {
                    let old = c.bypassed.entry(at).or_default();
                    *old = decision::observe(*old, bits & (1 << i) != 0);
                }
                for exhaustive in [false,true] {
                    for kind in [Lifetime, Owner, Callback, Budget] {
                        for sites in [vec![at],vec![other],vec![at,other]] {
                            let local = sites == [at];
                            let obligation = Obligation { kind, sites, index: 0 };
                            let proved = obligation.project_proved(&c, exhaustive);
                            let expected = local && kind == Lifetime && exhaustive
                                && n > 0 && bits == (1 << n) - 1;
                            assert_eq!(proved, expected);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn ambiguous_or_mislabelled_evidence_cannot_hide_a_finding() {
        let list = json!([["b.thor", 4, 10, 20, "Call"]]);
        let callback = json!({"pmap_callback":list});
        let budget = json!({"cleanup_roots":list});
        let mixed = json!({"cleanup_roots":list,"pmap_callback":list});
        for code in [
            "thor/lifetime-unknown",
            "thor/leak-unknown",
            "thor/cleanup-incomplete",
            "thor/lifetime",
            "thor/leak",
            "unrecognized",
        ] {
            assert_eq!(
                classify(code, &list).is_some(),
                matches!(code, "thor/lifetime-unknown" | "thor/leak-unknown")
            );
            assert_eq!(
                classify(code, &callback).is_some(),
                code == "thor/leak-unknown"
            );
            assert_eq!(
                classify(code, &budget).is_some(),
                matches!(code, "thor/lifetime-unknown" | "thor/cleanup-incomplete")
            );
            for invalid in [
                &mixed,
                &json!([]),
                &json!({"cleanup_roots":[]}),
                &json!({"bogus":list}),
            ] {
                assert!(classify(code, invalid).is_none());
            }
        }
    }
}
