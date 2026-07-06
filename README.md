# dL-rel — a Lean 4 formalization of the REL extension of dL (NFM'25)

A machine-checked formalization of the **REL extension of differential dynamic
logic** (`dL_REL`) from

> Jian Xiang and Stephen Chong.
> *Extending Dynamic Logics with First-Class Relational Reasoning.* NFM'25.

We formalize the `dL_REL` instantiation: its **syntax** (Fig 2 + Fig 6), its
**bi-state semantics** (Fig 2), the **encoding into host dL** (`π ∘ ξ`, Def 1 +
Def 8), and — the paper's central result — the **soundness *and* completeness of
that encoding** (Theorem 2), from which the equi-expressiveness Theorem 1
follows.

Built on, and pinned to, two upstream libraries (`lakefile.toml`):

* [**dL-lean**](https://github.com/UNCC-FORTRESS/dL-formalization-Lean) `v0.1.0-DI`
  — the host logic dL: syntax, denotational semantics `⟦·⟧`, static semantics,
  and the frame metatheory (coincidence / bound-effect) we lean on.
* [**dL-caltiming**](https://github.com/UNCC-FORTRESS/CSF25-Timed-Qsafety-Lean)
  `v0.1.0-CSF25` — the renaming ξ (Def 8) and the ∀∃-modality `faModal`.

```
lake exe cache get      # prebuilt mathlib oleans
lake build
```

Every headline result is axiom-clean: `#print axioms` reports only
`propext, Classical.choice, Quot.sound` — no `sorryAx`.

---

## Paper → Lean map

| Paper | Lean | Notes |
|-------|------|-------|
| Fig 1 — PDL host (`⟦α⟧`, `⊨`) | (upstream) `DL.Program.sem`, `DL.Formula.sat` | host is dL, not abstract PDL; states are total `V → ℝ` |
| Fig 2 — rel program grammar `αr ::= Pr \| ?ϕr \| ; \| ∪ \| * \| (α,β)` | `DLRel.RProgram` (`Syntax.lean`) | biprogram `(α,β)` is taken as the sole atomic; abstract `Pr` is subsumed by it in the dL instantiation |
| Fig 2 — rel formula grammar `ϕr ::= Ar \| ¬ \| ∧ \| [\|αr\|]ϕr \| ⌊ϕ⌋_B` | `DLRel.RFormula` | keeps **both** projection kinds — see below |
| Fig 6 — `dL_REL` rel terms `⌊θ⌋_B ⊕ …` | `DLRel.RTerm` | atomic rel formula `θr ∼ δr` = `RFormula.cmp` |
| Fig 6 — relational atomics (`x:=θ`, `x:=*`, ODE) | `RProgram.rassign`, `RProgram.skip`, … | smart constructors: `⟦x:=θ⟧rl = ⟦(x:=θ, x:=θ)⟧rl` |
| Fig 2 — bi-state semantics `⟦αr⟧rl`, `⊨rl` | `RProgram.sem`, `RFormula.sat` (`Semantics.lean`) | over `BiState := State × State` |
| Fig 2 — biprogram `⟦(α,β)⟧rl` | `RProgram.sem.biprog` + `sem_biprog` | **independent** composition, verified no coupling |
| Fig 2 — projection `(ωL,ωR) ⊨rl ⌊ϕ⌋_B` | `sat_projL`, `sat_projR` | reads one side |
| Def 8 — renaming ξ (bijection, `V ∩ VAR(P)=∅`) | (upstream) `DL.Program.rename`, `DL.Formula.rename` (`ρ : V ≃ V`) | reused verbatim from dL-caltiming; freshness is a side condition, not baked in |
| Def 1 — translation `π` (`π((α,β))=α;β`, strip projections) | `RProgram.enc`, `RFormula.enc`, `RTerm.enc` (`Encoding.lean`) | `π` alone is unsound; only ever used **after** ξ |
| Def 1 — full encoding `π(ξ(ϕr))` | `DLRel.encode` | `encode ρ ϕ = (ϕ.renameR ρ).enc` |
| **Theorem 2** — encoding sound & complete | `RFormula.encoding_correct`, `encoding_correct_exists`, `exists_bridge` (`Bridge.lean`) | the `iff` bridge |
| Fig 3 — mixed `∀∃` modality `[\|(α,?⊤)\|]⟨⟨(?⊤,β)⟩⟩` | `DLRel.faShape`, `sat_encode_faShape` (`Modality.lean`) | equals dL-caltiming `faModal ρ α β = [α]⟨ρβ⟩` |

### The headline theorem

```lean
theorem RFormula.encoding_correct (ρ : V ≃ V) (ϕ : RFormula V)
    (hd : Disjoint ϕ.varsL (ρ '' ϕ.varsR)) (bs : BiState V) (σ : State V)
    (hb : Bridges ρ ϕ.varsL ϕ.varsR bs σ) :
    RFormula.sat ϕ bs ↔ Formula.sat (encode ρ ϕ) σ
```

Read: the bi-state truth `(ωL,ωR) ⊨rl ϕ` coincides with the host truth of the
encoding `π(ξ ϕ)` at any single state `σ` realizing the join `ωL ⊗ ξ(ωR)`.

---

## Key auxiliary techniques (what makes the proof go through)

### 1. Total states, so `⊗`/`⇓` becomes a `Bridges` relation

The paper's statement joins two *partial* states,
`(ωL⇓VARl) ⊗ ξ(ωR⇓VARr)`. dL-lean states are **total** `V → ℝ`, so there is no
partial join to build. Instead we quantify over any single `σ` that *realizes*
the join on the relevant variables:

```lean
structure Bridges (ρ) (L R : Set V) (bs : BiState V) (σ : State V) : Prop where
  left  : EqOn σ bs.1 L          -- σ = ωL on the left variables
  right : EqOn (σ ∘ ρ) bs.2 R     -- σ ∘ ρ = ωR on the right variables
```

`ξ(ωR)` (push `ωR` into the fresh right block) is read as the `ρ`-pullback
`σ ∘ ρ`. Coincidence (below) makes `σ` off `L ∪ ρ''R` irrelevant, so this
total-state form is equivalent to the paper's partial one. `exists_bridge`
constructs the canonical join (classical case-split on membership in `ρ''R`), so
the theorem is never vacuous.

### 2. Renaming as a total bijection + the pullback lemma

Def 8 asks for a bijection onto a *fresh* block. Any such partial bijection
extends to a total `ρ : V ≃ V` (swap the two blocks, identity elsewhere), which
is what dL-caltiming provides. The one load-bearing semantic fact is the
**pullback lemma** (upstream): `Program.sem (α.rename ρ) s s' ↔ Program.sem α
(s∘ρ) (s'∘ρ)`. It is what lets a right-execution run of `β` be read as a run of
`ρβ` over the fresh block, and vice versa.

### 3. Frame metatheory: coincidence + bound-effect (the crux)

The biprogram encodes to a **sequential composition** `π((α,β)) = α ; ρβ`. Its
soundness rests entirely on the two host programs not interfering: `α` touches
only `L`, `ρβ` only `ρ''R`, and `Disjoint L (ρ''R)` keeps them apart. Two
upstream lemmas do the work:

* `Program.coincidence` — a *frame-aware* coincidence: from a run and a source
  state agreeing on a superset `W ⊇ FV(α)`, it produces a matching run whose
  endpoints agree on `W ∪ MBV(α)`. Used to transport a run between `σ` and `ωL`
  (resp. `μ∘ρ` and `ωR`).
* `Program.bound_effect` — a run changes only bound variables. Used to show `α`
  leaves the right block (`ρ''R`) untouched, and `ρβ` leaves `L` untouched.

**Biprogram forward case, in one paragraph.** Given `(ωL,νL)∈⟦α⟧`,
`(ωR,νR)∈⟦β⟧`, and `Bridges L R (ωL,ωR) σ`: run `α` from `σ` by coincidence to
get `μ` with `μ = νL` on `L`; `bound_effect` gives `μ = σ` off `α.bv ⊆ L`, so
`μ` still agrees with `ωR` on the right block. Convert the `β`-run to a
`ρβ`-run by the pullback lemma, then apply coincidence to `ρβ` from `μ` to get
`σ'` with `σ' = μ` off `ρβ.bv ⊆ ρ''R` (so `σ' = νL` on `L`) and `σ'∘ρ = νR` on
`R`. Then `⟨μ, α-run, ρβ-run⟩` witnesses `⟦α;ρβ⟧` and `σ'` bridges `(νL,νR)`.
Backward is symmetric. (`Bridge.lean`, `RProgram.bridge_fwd`/`bridge_bwd`.)

### 4. Footprint-under-renaming bookkeeping

The disjointness side condition is stated on `L, ρ''R`, but the encoded program
mentions `ρβ`, whose footprint is `ρ''(VAR β)`. `Footprint.lean` proves
`fv/bv/mbv (·.rename ρ) = ρ '' ·` (mechanical; `ρ` bijective ⟹ `ρ''` commutes
with `∪`, `∩`, `\`), so `Disjoint L (ρ''R)` transports to
`Disjoint (α.bv) (ρβ.bv)` etc.

### 5. Generalizing over `L, R ⊇ VARl, VARr`

The three bridge lemmas are stated for *any* `L ⊇ VARl(ϕ)`, `R ⊇ VARr(ϕ)`, not
just the exact footprints. This is essential for the `[|αr|]ϕr` case: after
running `αr`, the postcondition `ϕr` may read variables outside `αr`'s
footprint. Those are untouched by the run (bound-effect) and already bridged, so
carrying the larger `L, R` through keeps the bridge intact across the box. The
headline `encoding_correct` instantiates `L := ϕ.varsL`, `R := ϕ.varsR`.

### 6. Mutual structure, `cases` + manual recursion

`RProgram.bridge_fwd`, `RProgram.bridge_bwd`, `RFormula.bridge` are one `mutual`
block (the box case needs the program lemmas; the test case needs the formula
lemma). Because `RProgram`/`RFormula` are mutually inductive, the `induction`
tactic is unavailable — we recurse with `cases` + explicit calls on structural
subterms. The `*` (Kleene star) cases run a nested `ReflTransGen` induction that
threads the single-step bridge for the loop body.

### 7. Two projection kinds are both primitive

`⌊θ⌋_B` (a rel *term*, `RTerm.proj`) and `⌊ϕ⌋_B` (a rel *formula*,
`RFormula.proj`) are independent: a **mixed-side** comparison `⌊x⌋_L < ⌊x⌋_R`
needs the term projection, while a one-sided host box `⌊[α]ψ⌋_L` needs the
formula projection. Their encodings differ — `π` strips a term projection to `θ`
and a formula projection to `ϕ`, but ξ has already renamed the right side, so
`⌊θ⌋_R` becomes `ρθ` and `⌊ϕ⌋_R` becomes `ρϕ`.

### 8. The ∀∃-modality as a special case

`Modality.lean` shows the encoding of the mixed `∀∃` rel formula
`[|(α,?⊤)|]⟨⟨(?⊤,β)⟩⟩ϕr` equals dL-caltiming's `faModal ρ α β = [α]⟨ρβ⟩` on the
encoded postcondition — up to the `?⊤` skips that `π` leaves in place, discharged
by two one-line "skip-collapse" lemmas (`sem_seq_test_tt`, `sem_test_tt_seq`).
This is the *reuse* of the ∀∃-modality; the general biprogram encoding
(self-composition) subsumes it.

---

## Faithfulness notes

* **Target = Theorem 2 (soundness *and* completeness).** The `iff` is what makes
  Theorem 1 (`dL_REL` and `dL` equally expressive) hold. Equi-expressiveness is
  genuine here because `dL_REL`'s atomic relational programs are relational
  versions of dL programs (Fig 6) — not arbitrary bi-state relations.
* **The encoding is self-composition**, `π((α,β)) = α ; ρβ`. The ∀∃-modality is a
  derived instance (§8), not the core mechanism.

## Module index

| File | Lines | Contents |
|------|------:|----------|
| `DLRel/Syntax.lean` | 140 | rel terms / programs / formulas (Fig 2 + Fig 6) |
| `DLRel/Semantics.lean` | 139 | bi-state `⟦·⟧rl`, `⊨rl` + rewriting lemmas |
| `DLRel/Encoding.lean` | 108 | ξ (`renameR`) and `π` (`enc`); `encode` |
| `DLRel/Footprint.lean` | 136 | `fv/bv/mbv` of renamed host constructs |
| `DLRel/Bridge.lean` | 478 | `Bridges`, the mutual bridge, **Theorem 2** |
| `DLRel/Modality.lean` | 80 | ∀∃-modality reuse (`faModal`) |
