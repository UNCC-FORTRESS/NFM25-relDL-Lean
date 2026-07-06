# Status

All milestones complete; full project builds; `#print axioms` clean
(`propext, Classical.choice, Quot.sound` only) on every headline result.

| Milestone | Result | Status |
|-----------|--------|--------|
| M1 relDDL syntax (Fig 2 + Fig 6) | `DLRel/Syntax.lean` | ✅ |
| M2 bi-state semantics (Fig 2) | `DLRel/Semantics.lean` | ✅ |
| M3 dL instantiation (Fig 6 atomics as smart constructors) | `Syntax.lean` (`rassign`, `skip`) | ✅ |
| M4 encoding `π ∘ ξ` (Def 1) | `DLRel/Encoding.lean` | ✅ |
| — rename footprint bookkeeping | `DLRel/Footprint.lean` | ✅ |
| **M5 Theorem 2 (sound + complete `iff`)** | `RFormula.encoding_correct`, `..._exists`, `exists_bridge` (`DLRel/Bridge.lean`) | ✅ |
| ∀∃-modality reuse (`faModal`) | `sat_encode_faShape` (`DLRel/Modality.lean`) | ✅ |

## Key design decisions (confirmed with Jian)

1. **Target = Theorem 2 `iff` (soundness + completeness)**, from which Theorem 1
   (equi-expressiveness) follows. The session's framing hint ("expressiveness
   equivalence likely false") is contradicted by the paper: it is true here
   because `dL_REL`'s atomic relational programs are relational versions of dL
   programs (Fig 6).
2. **General `π` (self-composition `π((α,β)) = α;β`)**, reusing dL-caltiming's
   `faModal` only for the derived ∀∃ fragment. The prompt's "∀∃-modality encoding"
   is one instance of the general encoding, not the whole of it.

## Bi-state vs. renamed-single-state bridge (the crux)

dL-lean states are total `V → ℝ`, so the paper's partial `⊗`/`⇓` is realized by
quantifying over any `σ` with `Bridges ρ VARl VARr (ωL,ωR) σ` (`σ = ωL` on
`VARl`, `σ ∘ ρ = ωR` on `VARr`). `exists_bridge` supplies the canonical join, so
the total-state form is equivalent to the paper's partial-state statement. The
freshness side condition `Disjoint VARl (ρ '' VARr)` is carried explicitly and is
load-bearing in the biprogram case.

## Reuse (pinned tags)

* dL-lean `v0.1.0-DI` — host dL syntax, `Program.sem`/`Formula.sat`,
  `Program.coincidence`, `Program.bound_effect`.
* dL-caltiming `v0.1.0-CSF25` — renaming ξ (`Program.rename` + `sem_rename`
  pullback) and the ∀∃-modality `faModal`.

## Suggested release tag

`v0.1.0-NFM25` (not yet created — no remote configured).
