/-
Copyright (c) 2026 dL-rel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dL-rel contributors
-/
import DLRel.Syntax

/-!
# relDDL bi-state semantics (NFM'25, Fig 2 + Fig 6)

Denotational semantics of dL_REL over **bi-states** `(ωL, ωR)` — pairs of host dL
states. Reuses dL-lean's host semantics `DL.Program.sem` (`⟦·⟧`) and
`DL.Formula.sat` (`⊨`) for the host-program / host-formula components.

* `BiState V := State V × State V`.
* `RTerm.eval : RTerm V → BiState V → ℝ`.
* `RProgram.sem : RProgram V → BiState V → BiState V → Prop` (`⟦αr⟧rl`).
* `RFormula.sat : RFormula V → BiState V → Prop` (`⊨rl`).

The two crux cases (Fig 2 / Fig 6):

* **Biprogram (independent composition):**
  `⟦(α,β)⟧rl = {((ωL,ωR),(νL,νR)) | (ωL,νL)∈⟦α⟧ ∧ (ωR,νR)∈⟦β⟧}` — left runs `α`,
  right runs `β`, with **no coupling** (`sem_biprog` below makes this literal).
* **Projection:** `(ωL,ωR) ⊨rl ⌊ϕ⌋_L iff ωL ⊨ ϕ` (and `R` symmetric).
-/

namespace DLRel

open DL

/-- A bi-state `(ωL, ωR)`: the left and right host states of the two executions. -/
abbrev BiState (V : Type*) := State V × State V

/-- REL term evaluation `⌊θ⌋_B` picks the host term value in the `B` execution;
`⊕` is host arithmetic. -/
def RTerm.eval {V : Type*} : RTerm V → BiState V → ℝ
  | .proj .L θ, ω => θ.eval ω.1
  | .proj .R θ, ω => θ.eval ω.2
  | .binop op a b, ω => op.interp (a.eval ω) (b.eval ω)

/-! ## Program transition relation `⟦αr⟧rl` and formula satisfaction `⊨rl`

Mutually recursive: `?ϕr` needs `⊨rl`; `[|αr|]ϕr` needs `⟦αr⟧rl`. -/

mutual

/-- REL program semantics `⟦αr⟧rl : BiState → BiState → Prop`.
`RProgram.sem αr (ωL,ωR) (νL,νR)` means an execution of `αr` takes bi-state
`(ωL,ωR)` to `(νL,νR)`. -/
def RProgram.sem {V : Type*} : RProgram V → BiState V → BiState V → Prop
  -- `⟦(α,β)⟧rl` — independent: left runs `α`, right runs `β`.
  | .biprog α β, (ωL, ωR), (νL, νR) =>
      Program.sem α ωL νL ∧ Program.sem β ωR νR
  -- `⟦?ϕr⟧rl = {(bs,bs) | bs ⊨rl ϕr}` — no change, precondition `ϕr`.
  | .test ϕ, bs, bs' =>
      bs = bs' ∧ RFormula.sat ϕ bs
  -- `⟦αr;βr⟧rl` — relational composition.
  | .seq α β, bs, bs' =>
      ∃ mid, RProgram.sem α bs mid ∧ RProgram.sem β mid bs'
  -- `⟦αr∪βr⟧rl = ⟦αr⟧rl ∪ ⟦βr⟧rl`.
  | .choice α β, bs, bs' =>
      RProgram.sem α bs bs' ∨ RProgram.sem β bs bs'
  -- `⟦αr*⟧rl = ⟦αr⟧rl*` — refl-trans closure; `αr^0 = (?⊤,?⊤)` gives lock-step.
  | .star α, bs, bs' =>
      Relation.ReflTransGen (RProgram.sem α) bs bs'

/-- REL formula satisfaction `⊨rl`, as a predicate `BiState V → Prop`.
`RFormula.sat ϕr (ωL,ωR)` means `(ωL,ωR) ⊨rl ϕr`. -/
def RFormula.sat {V : Type*} : RFormula V → BiState V → Prop
  -- `θr ∼ δr` (Fig 6 atomic rel formula).
  | .cmp op a b, ω => op.interp (a.eval ω) (b.eval ω)
  -- `¬ϕr`.
  | .neg ϕ, ω => ¬ RFormula.sat ϕ ω
  -- `ϕr ∧ ψr`.
  | .and ϕ ψ, ω => RFormula.sat ϕ ω ∧ RFormula.sat ψ ω
  -- `[|αr|]ϕr` — `ϕr` holds at every reachable bi-state.
  | .rbox α ϕ, ω =>
      ∀ ω', RProgram.sem α ω ω' → RFormula.sat ϕ ω'
  -- `⌊ϕ⌋_L iff ωL ⊨ ϕ`; `⌊ϕ⌋_R iff ωR ⊨ ϕ`.
  | .proj .L ϕ, ω => Formula.sat ϕ ω.1
  | .proj .R ϕ, ω => Formula.sat ϕ ω.2

end

/-! ## Rewriting lemmas (definitional unfolds for later proofs) -/

namespace RProgram
variable {V : Type*}

@[simp] theorem sem_biprog (α β : Program V) (ωL ωR νL νR : State V) :
    RProgram.sem (.biprog α β) (ωL, ωR) (νL, νR)
      ↔ Program.sem α ωL νL ∧ Program.sem β ωR νR := Iff.rfl

@[simp] theorem sem_test (ϕ : RFormula V) (bs bs' : BiState V) :
    RProgram.sem (.test ϕ) bs bs' ↔ bs = bs' ∧ RFormula.sat ϕ bs := Iff.rfl

@[simp] theorem sem_seq (α β : RProgram V) (bs bs' : BiState V) :
    RProgram.sem (.seq α β) bs bs'
      ↔ ∃ mid, RProgram.sem α bs mid ∧ RProgram.sem β mid bs' := Iff.rfl

@[simp] theorem sem_choice (α β : RProgram V) (bs bs' : BiState V) :
    RProgram.sem (.choice α β) bs bs'
      ↔ RProgram.sem α bs bs' ∨ RProgram.sem β bs bs' := Iff.rfl

@[simp] theorem sem_star (α : RProgram V) (bs bs' : BiState V) :
    RProgram.sem (.star α) bs bs'
      ↔ Relation.ReflTransGen (RProgram.sem α) bs bs' := Iff.rfl

end RProgram

namespace RFormula
variable {V : Type*}

@[simp] theorem sat_cmp (op : CompOp) (a b : RTerm V) (ω : BiState V) :
    RFormula.sat (.cmp op a b) ω ↔ op.interp (a.eval ω) (b.eval ω) := Iff.rfl

@[simp] theorem sat_neg (ϕ : RFormula V) (ω : BiState V) :
    RFormula.sat (.neg ϕ) ω ↔ ¬ RFormula.sat ϕ ω := Iff.rfl

@[simp] theorem sat_and (ϕ ψ : RFormula V) (ω : BiState V) :
    RFormula.sat (.and ϕ ψ) ω ↔ RFormula.sat ϕ ω ∧ RFormula.sat ψ ω := Iff.rfl

@[simp] theorem sat_rbox (α : RProgram V) (ϕ : RFormula V) (ω : BiState V) :
    RFormula.sat (.rbox α ϕ) ω
      ↔ ∀ ω', RProgram.sem α ω ω' → RFormula.sat ϕ ω' := Iff.rfl

@[simp] theorem sat_projL (ϕ : Formula V) (ω : BiState V) :
    RFormula.sat (.proj Side.L ϕ) ω ↔ Formula.sat ϕ ω.1 := Iff.rfl

@[simp] theorem sat_projR (ϕ : Formula V) (ω : BiState V) :
    RFormula.sat (.proj Side.R ϕ) ω ↔ Formula.sat ϕ ω.2 := Iff.rfl

/-- Validity of a rel formula: holds in every bi-state. -/
def rvalid (ϕ : RFormula V) : Prop := ∀ ω : BiState V, sat ϕ ω

end RFormula

end DLRel
