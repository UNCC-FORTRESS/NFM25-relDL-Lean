/-
Copyright (c) 2026 dL-rel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dL-rel contributors
-/
import DLRel.Semantics
import DLCalTiming.Renaming

/-!
# Encoding of dL_REL into dL (NFM'25, Def 1: the `π` translation, + renaming ξ)

The paper's encoding of a rel formula into an *equivalent host dL formula* is
`π ∘ ξ` (Def 1 + Thm 2):

* **ξ (renaming)** renames the variables of the **right** execution to a fresh,
  disjoint block, so that after stripping projections the two executions no
  longer collide. We reuse dL-caltiming's total-bijection renaming
  `DL.Program.rename` / `DL.Formula.rename` / `DL.Term.rename` (`ρ : V ≃ V`,
  CSF'25 Def 8, tag `v0.1.0-CSF25`) as the paper's ξ, applied **only to the
  right-side host constructs** of a rel expression (`renameR` below).

* **π (translation, Def 1)** strips the projections and turns the biprogram into
  a **sequential composition** (self-composition):
  ```
  π(⌊θ⌋_B)      = θ            π((α,β))     = α ; β
  π(⌊ϕ⌋_B)      = ϕ            π([|αr|]ϕr)  = [π(αr)] π(ϕr)
  π(θr ∼ δr)    = π(θr) ∼ π(δr)  π(?ϕr)       = ?π(ϕr)
  π(¬),π(∧),π(;),π(∪),π(*) homomorphic
  ```
  `π` alone is **unsound** (it drops the side `B` of `⌊·⌋_B`); it is only ever
  applied *after* `ξ`, which has already pushed the right side to fresh names.
  The composite `encode ρ ϕr = π(ξ(ϕr))` is the paper's encoding, and
  `Theorem 2` (file `Bridge.lean`) proves it agrees with the bi-state semantics.
-/

namespace DLRel

open DL

/-! ## ξ — renaming the right execution (reuses dL-caltiming `·.rename ρ`) -/

/-- ξ on rel terms: rename the host term inside a **right** projection `⌊θ⌋_R`;
leave `⌊θ⌋_L` untouched; recurse through arithmetic. -/
def RTerm.renameR {V : Type*} (ρ : V ≃ V) : RTerm V → RTerm V
  | .proj .L θ => .proj .L θ
  | .proj .R θ => .proj .R (θ.rename ρ)
  | .binop op a b => .binop op (a.renameR ρ) (b.renameR ρ)

mutual

/-- ξ on rel programs: rename the **right** host program of a biprogram; recurse
elsewhere. The left program is untouched. -/
def RProgram.renameR {V : Type*} (ρ : V ≃ V) : RProgram V → RProgram V
  | .biprog α β => .biprog α (β.rename ρ)
  | .test ϕ => .test (ϕ.renameR ρ)
  | .seq α β => .seq (α.renameR ρ) (β.renameR ρ)
  | .choice α β => .choice (α.renameR ρ) (β.renameR ρ)
  | .star α => .star (α.renameR ρ)

/-- ξ on rel formulas: rename the host formula inside a **right** projection
`⌊ϕ⌋_R`, and the host terms inside right projections of comparisons; leave the
left side untouched. -/
def RFormula.renameR {V : Type*} (ρ : V ≃ V) : RFormula V → RFormula V
  | .cmp op a b => .cmp op (a.renameR ρ) (b.renameR ρ)
  | .neg ϕ => .neg (ϕ.renameR ρ)
  | .and ϕ ψ => .and (ϕ.renameR ρ) (ψ.renameR ρ)
  | .rbox α ϕ => .rbox (α.renameR ρ) (ϕ.renameR ρ)
  | .proj .L ϕ => .proj .L ϕ
  | .proj .R ϕ => .proj .R (ϕ.rename ρ)

end

/-! ## π — the Def-1 translation `dL_REL → dL` -/

/-- `π` on rel terms: strip the projection (drop the side `B`), keep arithmetic.
Sound only when applied after `ξ` (see module doc). -/
def RTerm.enc {V : Type*} : RTerm V → Term V
  | .proj _ θ => θ
  | .binop op a b => .binop op a.enc b.enc

mutual

/-- `π` on rel programs. The biprogram becomes a **sequential composition**
`α ; β` (self-composition); everything else is homomorphic. -/
def RProgram.enc {V : Type*} : RProgram V → Program V
  | .biprog α β => .seq α β
  | .test ϕ => .test ϕ.enc
  | .seq α β => .seq α.enc β.enc
  | .choice α β => .choice α.enc β.enc
  | .star α => .star α.enc

/-- `π` on rel formulas. `[|αr|]ϕr ↦ [π(αr)]π(ϕr)`; the projection formula
`⌊ϕ⌋_B` is stripped to the host `ϕ`. -/
def RFormula.enc {V : Type*} : RFormula V → Formula V
  | .cmp op a b => .cmp op a.enc b.enc
  | .neg ϕ => .neg ϕ.enc
  | .and ϕ ψ => .and ϕ.enc ψ.enc
  | .rbox α ϕ => .box α.enc ϕ.enc
  | .proj _ ϕ => ϕ

end

/-- The paper's encoding: `encode ρ ϕr = π(ξ(ϕr))`, a host dL formula over the
disjoint variable blocks `VARl(ϕr) ⊎ ρ(VARr(ϕr))`. -/
def encode {V : Type*} (ρ : V ≃ V) (ϕ : RFormula V) : Formula V :=
  (ϕ.renameR ρ).enc

end DLRel
