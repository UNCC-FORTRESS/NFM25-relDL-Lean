/-
Copyright (c) 2026 dL-rel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dL-rel contributors
-/
import DLRel.Encoding
import DLRel.Footprint

/-!
# Theorem 2 — soundness & completeness of the encoding (NFM'25)

The bridge between the **bi-state** semantics `⊨rl` and the **renamed
single-state** host semantics `⊨` of the encoding `π ∘ ξ`.

Paper (Thm 2):
`(ωL,ωR) ⊨rl ϕr  iff  ((ωL⇓VARl(ϕr)) ⊗ ξ(ωR⇓VARr(ϕr))) ⊨ π(ξ(ϕr))`.

dL-lean states are **total** `V → ℝ`, so we do not glue partial states with `⊗`.
Instead we quantify over any single state `σ` that realizes the join, i.e. any
`σ` that **agrees with `ωL` on the left variables** and whose `ρ`-pullback
**agrees with `ωR` on the right variables** (`Bridges` below). Coincidence
(dL-lean `Formula.coincidence`) makes the choice of `σ` off those blocks
irrelevant, so this total-state form is equivalent to the paper's partial-state
`⊗`/`⇓` statement.

The **freshness / disjointness** side condition `VARl ∩ ρ''VARr = ∅` (Def 8,
`V ∩ VAR(P) = ∅`) is load-bearing: it is what lets `π` strip the projections
without the two executions colliding.
-/

namespace DLRel

open DL Set

variable {V : Type*}

/-- Host-program footprint `VAR(P) = FV(P) ∪ BV(P)` (read ∪ written). -/
def pvars (P : Program V) : Set V := P.fv ∪ P.bv

/-! ## Left / right accessible variables of a rel expression -/

/-- Left variables read/written by a rel term (`⌊θ⌋_L` contributes `FV θ`). -/
def RTerm.varsL : RTerm V → Set V
  | .proj .L θ => θ.fv
  | .proj .R _ => ∅
  | .binop _ a b => a.varsL ∪ b.varsL

/-- Right variables read/written by a rel term (`⌊θ⌋_R` contributes `FV θ`). -/
def RTerm.varsR : RTerm V → Set V
  | .proj .L _ => ∅
  | .proj .R θ => θ.fv
  | .binop _ a b => a.varsR ∪ b.varsR

mutual
/-- Left variables of a rel program (left host program of a biprogram). -/
def RProgram.varsL : RProgram V → Set V
  | .biprog α _ => pvars α
  | .test ϕ => ϕ.varsL
  | .seq α β => α.varsL ∪ β.varsL
  | .choice α β => α.varsL ∪ β.varsL
  | .star α => α.varsL
/-- Left variables of a rel formula. -/
def RFormula.varsL : RFormula V → Set V
  | .cmp _ a b => a.varsL ∪ b.varsL
  | .neg ϕ => ϕ.varsL
  | .and ϕ ψ => ϕ.varsL ∪ ψ.varsL
  | .rbox α ϕ => α.varsL ∪ ϕ.varsL
  | .proj .L ϕ => ϕ.fv
  | .proj .R _ => ∅
end

mutual
/-- Right variables of a rel program (right host program of a biprogram). -/
def RProgram.varsR : RProgram V → Set V
  | .biprog _ β => pvars β
  | .test ϕ => ϕ.varsR
  | .seq α β => α.varsR ∪ β.varsR
  | .choice α β => α.varsR ∪ β.varsR
  | .star α => α.varsR
/-- Right variables of a rel formula. -/
def RFormula.varsR : RFormula V → Set V
  | .cmp _ a b => a.varsR ∪ b.varsR
  | .neg ϕ => ϕ.varsR
  | .and ϕ ψ => ϕ.varsR ∪ ψ.varsR
  | .rbox α ϕ => α.varsR ∪ ϕ.varsR
  | .proj .L _ => ∅
  | .proj .R ϕ => ϕ.fv
end

/-! ## The bridge relation between a bi-state and a single state -/

/-- `Bridges ρ L R (ωL,ωR) σ`: the single host state `σ` realizes the join
`ωL ⊗ ξ(ωR)` on the given left/right variable sets — `σ = ωL` on `L`, and the
`ρ`-pullback `σ ∘ ρ = ωR` on `R`. -/
structure Bridges (ρ : V ≃ V) (L R : Set V) (bs : BiState V) (σ : State V) : Prop where
  left  : EqOn σ bs.1 L
  right : EqOn (σ ∘ ρ) bs.2 R

/-- Shrinking the variable sets preserves bridging. -/
theorem Bridges.mono {ρ : V ≃ V} {L R L' R' : Set V} {bs : BiState V} {σ : State V}
    (hb : Bridges ρ L R bs σ) (hL : L' ⊆ L) (hR : R' ⊆ R) :
    Bridges ρ L' R' bs σ :=
  ⟨hb.left.mono hL, hb.right.mono hR⟩

/-! ## Term-level bridge -/

/-- Encoding a `ξ`-renamed rel term and evaluating at `σ` reproduces the bi-state
term value, provided `σ` bridges the bi-state on the term's variables. -/
theorem RTerm.bridge (ρ : V ≃ V) (t : RTerm V) (bs : BiState V) (σ : State V)
    (hb : Bridges ρ t.varsL t.varsR bs σ) :
    (t.renameR ρ).enc.eval σ = t.eval bs := by
  induction t with
  | proj B θ =>
      cases B with
      | L =>
          -- `⌊θ⌋_L`: `enc(renameR ⌊θ⌋_L) = θ`, evaluated at σ = ωL on FV θ.
          simp only [RTerm.renameR, RTerm.enc, RTerm.eval]
          exact Term.coincidence θ (hb.left.mono (by intro x hx; exact hx))
      | R =>
          -- `⌊θ⌋_R`: `enc(renameR ⌊θ⌋_R) = ρ(θ)`; `ρ(θ).eval σ = θ.eval (σ∘ρ) = θ.eval ωR`.
          simp only [RTerm.renameR, RTerm.enc, RTerm.eval, Term.eval_rename]
          exact Term.coincidence θ (hb.right.mono (by intro x hx; exact hx))
  | binop op a b iha ihb =>
      simp only [RTerm.renameR, RTerm.enc, RTerm.eval, Term.eval]
      have hba : Bridges ρ a.varsL a.varsR bs σ :=
        ⟨hb.left.mono (by intro x hx; exact Or.inl hx),
         hb.right.mono (by intro x hx; exact Or.inl hx)⟩
      have hbb : Bridges ρ b.varsL b.varsR bs σ :=
        ⟨hb.left.mono (by intro x hx; exact Or.inr hx),
         hb.right.mono (by intro x hx; exact Or.inr hx)⟩
      rw [iha hba, ihb hbb]

/-! ## Program / formula bridge (mutual) — the heart of Theorem 2

Three mutually recursive facts, generalized over any left/right variable sets
`L ⊇ VARl`, `R ⊇ VARr` (the generalization is what lets the `[|αr|]ϕr` case run
the program and then evaluate a postcondition whose variables extend past the
program's footprint):

* `RProgram.bridge_fwd` — a bi-state transition of `αr` lifts to a host
  transition of `π(ξ αr)` that still bridges.
* `RProgram.bridge_bwd` — and conversely.
* `RFormula.bridge` — `⊨rl` and the encoded `⊨` agree.

The biprogram case `(α,β) ↦ α ; ρβ` is the crux: `α` touches only `L`, `ρβ`
only `ρ''R`, and `Disjoint L (ρ''R)` keeps them from interfering — proved with
dL-lean's `Program.coincidence` / `Program.bound_effect` and dL-caltiming's
`Program.sem_rename`. -/

mutual

/-- **Forward** (soundness of reachability): a bi-state run of `αr` gives a
bridging host run of the encoding. -/
theorem RProgram.bridge_fwd (ρ : V ≃ V) (α : RProgram V) (L R : Set V)
    (hL : α.varsL ⊆ L) (hR : α.varsR ⊆ R) (hd : Disjoint L (ρ '' R))
    (bs bs' : BiState V) (σ : State V)
    (hrun : RProgram.sem α bs bs') (hb : Bridges ρ L R bs σ) :
    ∃ σ', Program.sem (α.renameR ρ).enc σ σ' ∧ Bridges ρ L R bs' σ' := by
  cases α with
  | biprog a b =>
      obtain ⟨ωL, ωR⟩ := bs; obtain ⟨νL, νR⟩ := bs'
      simp only [RProgram.sem] at hrun
      obtain ⟨ha, hb'⟩ := hrun
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      -- footprints
      have hafv : a.fv ⊆ L := (subset_union_left.trans hL)
      have habv : a.bv ⊆ L := (subset_union_right.trans hL)
      have hbfv : b.fv ⊆ R := (subset_union_left.trans hR)
      have hbbv : b.bv ⊆ R := (subset_union_right.trans hR)
      -- Step 1: run `a` from σ
      obtain ⟨μ, haμ, hμeq⟩ := Program.coincidence a hafv hb.left.symm ha
      -- μ agrees with σ off a.bv
      have hμσ : ∀ y, y ∉ a.bv → σ y = μ y := Program.bound_effect a haμ
      -- μ∘ρ agrees with ωR on R
      have hμρ : EqOn (μ ∘ ρ) ωR R := by
        intro x hx
        have hρxR : ρ x ∈ ρ '' R := mem_image_of_mem ρ hx
        have hρxL : ρ x ∉ L := disjoint_right.mp hd hρxR
        have : σ (ρ x) = μ (ρ x) := hμσ (ρ x) (fun hbv => hρxL (habv hbv))
        simp only [Function.comp_apply]
        rw [← this]; exact hb.right hx
      -- Step 2: transport the `b` run to `b.rename ρ` from μ
      have hbr : Program.sem (b.rename ρ) (ωR ∘ ρ.symm) (νR ∘ ρ.symm) := by
        rw [Program.sem_rename]
        have e1 : (ωR ∘ ρ.symm) ∘ ρ = ωR := by funext z; simp [Function.comp_apply]
        have e2 : (νR ∘ ρ.symm) ∘ ρ = νR := by funext z; simp [Function.comp_apply]
        rw [e1, e2]; exact hb'
      have hsubbr : (b.rename ρ).fv ⊆ ρ '' R := by
        rw [Program.fv_rename]; exact Set.image_mono hbfv
      have hagbr : EqOn (ωR ∘ ρ.symm) μ (ρ '' R) := by
        rintro y ⟨x, hx, rfl⟩
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        have := hμρ hx
        simp only [Function.comp_apply] at this
        rw [← this]
      obtain ⟨σ', hbrσ', hσ'eq⟩ := Program.coincidence (b.rename ρ) hsubbr hagbr hbr
      -- assemble
      refine ⟨σ', ?_, ?_⟩
      · -- the seq run
        simp only [RProgram.renameR, RProgram.enc]
        exact ⟨μ, haμ, hbrσ'⟩
      · constructor
        · -- left: σ' = νL on L
          intro x hx
          have hxnb : x ∉ (b.rename ρ).bv := by
            rw [Program.bv_rename]
            exact fun hmem => (disjoint_left.mp hd hx) (Set.image_mono hbbv hmem)
          have h1 : μ x = σ' x := Program.bound_effect (b.rename ρ) hbrσ' x hxnb
          have h2 : νL x = μ x := hμeq (Or.inl hx)
          rw [← h1, ← h2]
        · -- right: σ'∘ρ = νR on R
          intro x hx
          have hρx : ρ x ∈ ρ '' R := mem_image_of_mem ρ hx
          have := hσ'eq (Or.inl hρx)
          simp only [Function.comp_apply, Equiv.symm_apply_apply] at this ⊢
          rw [← this]
  | test ϕ =>
      obtain ⟨heq, hsat⟩ := hrun
      subst heq
      refine ⟨σ, ?_, hb⟩
      simp only [RProgram.renameR, RProgram.enc, Program.sem]
      refine ⟨trivial, ?_⟩
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      exact (RFormula.bridge ρ ϕ L R hL hR hd bs σ hb).mp hsat
  | seq a b =>
      simp only [RProgram.sem] at hrun
      obtain ⟨mid, hamid, hmidb⟩ := hrun
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      obtain ⟨σmid, haσ, hbmid⟩ :=
        RProgram.bridge_fwd ρ a L R (subset_union_left.trans hL) (subset_union_left.trans hR) hd
          bs mid σ hamid hb
      obtain ⟨σ', hbσ', hb'⟩ :=
        RProgram.bridge_fwd ρ b L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd
          mid bs' σmid hmidb hbmid
      refine ⟨σ', ?_, hb'⟩
      simp only [RProgram.renameR, RProgram.enc, Program.sem]
      exact ⟨σmid, haσ, hbσ'⟩
  | choice a b =>
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      simp only [RProgram.sem] at hrun
      rcases hrun with h | h
      · obtain ⟨σ', hσ', hb'⟩ :=
          RProgram.bridge_fwd ρ a L R (subset_union_left.trans hL) (subset_union_left.trans hR) hd
            bs bs' σ h hb
        refine ⟨σ', ?_, hb'⟩
        simp only [RProgram.renameR, RProgram.enc, Program.sem]; exact Or.inl hσ'
      · obtain ⟨σ', hσ', hb'⟩ :=
          RProgram.bridge_fwd ρ b L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd
            bs bs' σ h hb
        refine ⟨σ', ?_, hb'⟩
        simp only [RProgram.renameR, RProgram.enc, Program.sem]; exact Or.inr hσ'
  | star a =>
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      simp only [RProgram.sem] at hrun
      -- generalized over intermediate states
      have key : ∀ b1 b2, Relation.ReflTransGen (RProgram.sem a) b1 b2 →
          ∀ s, Bridges ρ L R b1 s →
            ∃ s', Relation.ReflTransGen (Program.sem (a.renameR ρ).enc) s s' ∧
              Bridges ρ L R b2 s' := by
        intro b1 b2 h
        induction h with
        | refl => intro s hs; exact ⟨s, Relation.ReflTransGen.refl, hs⟩
        | tail _ hlast ih =>
            intro s hs
            obtain ⟨smid, hpath, hbmid⟩ := ih s hs
            obtain ⟨s', hstep, hb'⟩ :=
              RProgram.bridge_fwd ρ a L R hL hR hd _ _ smid hlast hbmid
            exact ⟨s', hpath.tail hstep, hb'⟩
      obtain ⟨σ', hpath, hb'⟩ := key bs bs' hrun σ hb
      refine ⟨σ', ?_, hb'⟩
      simp only [RProgram.renameR, RProgram.enc, Program.sem]
      exact hpath

/-- **Backward** (completeness of reachability): a host run of the encoding
comes from a bridging bi-state run of `αr`. -/
theorem RProgram.bridge_bwd (ρ : V ≃ V) (α : RProgram V) (L R : Set V)
    (hL : α.varsL ⊆ L) (hR : α.varsR ⊆ R) (hd : Disjoint L (ρ '' R))
    (bs : BiState V) (σ σ' : State V)
    (hrun : Program.sem (α.renameR ρ).enc σ σ') (hb : Bridges ρ L R bs σ) :
    ∃ bs', RProgram.sem α bs bs' ∧ Bridges ρ L R bs' σ' := by
  cases α with
  | biprog a b =>
      obtain ⟨ωL, ωR⟩ := bs
      simp only [RProgram.renameR, RProgram.enc, Program.sem] at hrun
      obtain ⟨μ, haμ, hbμ⟩ := hrun
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      have hafv : a.fv ⊆ L := (subset_union_left.trans hL)
      have habv : a.bv ⊆ L := (subset_union_right.trans hL)
      have hbfv : b.fv ⊆ R := (subset_union_left.trans hR)
      have hbbv : b.bv ⊆ R := (subset_union_right.trans hR)
      -- Step 1: run `a` from ωL matching σ→μ
      obtain ⟨νL, haν, hνeq⟩ := Program.coincidence a hafv hb.left haμ
      have hμσ : ∀ y, y ∉ a.bv → σ y = μ y := Program.bound_effect a haμ
      -- μ∘ρ agrees with ωR on R
      have hμρ : EqOn (μ ∘ ρ) ωR R := by
        intro x hx
        have hρxR : ρ x ∈ ρ '' R := mem_image_of_mem ρ hx
        have hρxL : ρ x ∉ L := disjoint_right.mp hd hρxR
        have : σ (ρ x) = μ (ρ x) := hμσ (ρ x) (fun hbv => hρxL (habv hbv))
        simp only [Function.comp_apply]
        rw [← this]; exact hb.right hx
      -- Step 2: `b.rename ρ` run μ→σ' pulls back to a `b` run
      have hbpull : Program.sem b (μ ∘ ρ) (σ' ∘ ρ) := (Program.sem_rename b ρ μ σ').mp hbμ
      obtain ⟨νR, hbν, hνReq⟩ := Program.coincidence b hbfv hμρ hbpull
      refine ⟨(νL, νR), ?_, ?_⟩
      · simp only [RProgram.sem]; exact ⟨haν, hbν⟩
      · constructor
        · -- left: σ' = νL on L
          intro x hx
          have hxnb : x ∉ (b.rename ρ).bv := by
            rw [Program.bv_rename]
            exact fun hmem => (disjoint_left.mp hd hx) (Set.image_mono hbbv hmem)
          have h1 : μ x = σ' x := Program.bound_effect (b.rename ρ) hbμ x hxnb
          have h2 : μ x = νL x := hνeq (Or.inl hx)
          rw [← h1, h2]
        · -- right: σ'∘ρ = νR on R
          intro x hx
          have := hνReq (Or.inl hx)
          simp only [Function.comp_apply] at this ⊢
          exact this
  | test ϕ =>
      simp only [RProgram.renameR, RProgram.enc, Program.sem] at hrun
      obtain ⟨heq, hsat⟩ := hrun
      subst heq
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      refine ⟨bs, ?_, hb⟩
      simp only [RProgram.sem]
      exact ⟨trivial, (RFormula.bridge ρ ϕ L R hL hR hd bs σ hb).mpr hsat⟩
  | seq a b =>
      simp only [RProgram.renameR, RProgram.enc, Program.sem] at hrun
      obtain ⟨σmid, haσ, hbσ⟩ := hrun
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      obtain ⟨mid, hamid, hbmid⟩ :=
        RProgram.bridge_bwd ρ a L R (subset_union_left.trans hL) (subset_union_left.trans hR) hd
          bs σ σmid haσ hb
      obtain ⟨bs', hmidb, hb'⟩ :=
        RProgram.bridge_bwd ρ b L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd
          mid σmid σ' hbσ hbmid
      refine ⟨bs', ?_, hb'⟩
      simp only [RProgram.sem]; exact ⟨mid, hamid, hmidb⟩
  | choice a b =>
      simp only [RProgram.renameR, RProgram.enc, Program.sem] at hrun
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      rcases hrun with h | h
      · obtain ⟨bs', hbs', hb'⟩ :=
          RProgram.bridge_bwd ρ a L R (subset_union_left.trans hL) (subset_union_left.trans hR) hd
            bs σ σ' h hb
        exact ⟨bs', Or.inl hbs', hb'⟩
      · obtain ⟨bs', hbs', hb'⟩ :=
          RProgram.bridge_bwd ρ b L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd
            bs σ σ' h hb
        exact ⟨bs', Or.inr hbs', hb'⟩
  | star a =>
      simp only [RProgram.renameR, RProgram.enc, Program.sem] at hrun
      simp only [RProgram.varsL] at hL
      simp only [RProgram.varsR] at hR
      have key : ∀ s1 s2, Relation.ReflTransGen (Program.sem (a.renameR ρ).enc) s1 s2 →
          ∀ b1, Bridges ρ L R b1 s1 →
            ∃ b2, Relation.ReflTransGen (RProgram.sem a) b1 b2 ∧ Bridges ρ L R b2 s2 := by
        intro s1 s2 h
        induction h with
        | refl => intro b1 hb1; exact ⟨b1, Relation.ReflTransGen.refl, hb1⟩
        | tail _ hlast ih =>
            intro b1 hb1
            obtain ⟨bmid, hpath, hbmid⟩ := ih b1 hb1
            obtain ⟨b2, hstep, hb2⟩ :=
              RProgram.bridge_bwd ρ a L R hL hR hd bmid _ _ hlast hbmid
            exact ⟨b2, hpath.tail hstep, hb2⟩
      obtain ⟨bs', hpath, hb'⟩ := key σ σ' hrun bs hb
      refine ⟨bs', ?_, hb'⟩
      simp only [RProgram.sem]; exact hpath

/-- **Formula bridge**: `⊨rl` agrees with the encoded host `⊨`. -/
theorem RFormula.bridge (ρ : V ≃ V) (ϕ : RFormula V) (L R : Set V)
    (hL : ϕ.varsL ⊆ L) (hR : ϕ.varsR ⊆ R) (hd : Disjoint L (ρ '' R))
    (bs : BiState V) (σ : State V) (hb : Bridges ρ L R bs σ) :
    RFormula.sat ϕ bs ↔ Formula.sat (ϕ.renameR ρ).enc σ := by
  cases ϕ with
  | cmp op a b =>
      simp only [RFormula.varsL] at hL
      simp only [RFormula.varsR] at hR
      simp only [RFormula.sat, RFormula.renameR, RFormula.enc, Formula.sat]
      have hba : Bridges ρ a.varsL a.varsR bs σ :=
        hb.mono (subset_union_left.trans hL) (subset_union_left.trans hR)
      have hbb : Bridges ρ b.varsL b.varsR bs σ :=
        hb.mono (subset_union_right.trans hL) (subset_union_right.trans hR)
      rw [RTerm.bridge ρ a bs σ hba, RTerm.bridge ρ b bs σ hbb]
  | neg ϕ =>
      simp only [RFormula.varsL] at hL
      simp only [RFormula.varsR] at hR
      simp only [RFormula.sat, RFormula.renameR, RFormula.enc, Formula.sat]
      rw [RFormula.bridge ρ ϕ L R hL hR hd bs σ hb]
  | and ϕ ψ =>
      simp only [RFormula.varsL] at hL
      simp only [RFormula.varsR] at hR
      simp only [RFormula.sat, RFormula.renameR, RFormula.enc, Formula.sat]
      rw [RFormula.bridge ρ ϕ L R (subset_union_left.trans hL) (subset_union_left.trans hR) hd bs σ hb,
          RFormula.bridge ρ ψ L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd bs σ hb]
  | rbox α ϕ =>
      simp only [RFormula.varsL] at hL
      simp only [RFormula.varsR] at hR
      simp only [RFormula.sat, RFormula.renameR, RFormula.enc, Formula.sat]
      constructor
      · -- forward
        intro h σ' hσ'
        obtain ⟨bs', hbs', hbb'⟩ :=
          RProgram.bridge_bwd ρ α L R (subset_union_left.trans hL)
            (subset_union_left.trans hR) hd bs σ σ' hσ' hb
        exact (RFormula.bridge ρ ϕ L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd
          bs' σ' hbb').mp (h bs' hbs')
      · -- backward
        intro h bs' hbs'
        obtain ⟨σ', hσ', hbb'⟩ :=
          RProgram.bridge_fwd ρ α L R (subset_union_left.trans hL)
            (subset_union_left.trans hR) hd bs bs' σ hbs' hb
        exact (RFormula.bridge ρ ϕ L R (subset_union_right.trans hL) (subset_union_right.trans hR) hd
          bs' σ' hbb').mpr (h σ' hσ')
  | proj B ϕ =>
      cases B with
      | L =>
          simp only [RFormula.varsL] at hL
          simp only [RFormula.sat, RFormula.renameR, RFormula.enc]
          exact (Formula.coincidence ϕ (hb.left.mono hL)).symm
      | R =>
          simp only [RFormula.varsR] at hR
          simp only [RFormula.sat, RFormula.renameR, RFormula.enc]
          rw [Formula.sat_rename]
          exact (Formula.coincidence ϕ (hb.right.mono hR)).symm

end

/-! ## Theorem 2 (NFM'25) — the headline statements -/

/-- **Theorem 2 (soundness & completeness of the encoding).** Instantiating the
bridge at the formula's own left/right variable sets `VARl(ϕ)`, `VARr(ϕ)`:
under the freshness side condition `VARl(ϕ) ∩ ρ''VARr(ϕ) = ∅`, the bi-state
truth of `ϕ` coincides with the host truth of its encoding `π(ξ ϕ)` at any
state `σ` realizing the join `ωL ⊗ ξ(ωR)`. -/
theorem RFormula.encoding_correct (ρ : V ≃ V) (ϕ : RFormula V)
    (hd : Disjoint ϕ.varsL (ρ '' ϕ.varsR)) (bs : BiState V) (σ : State V)
    (hb : Bridges ρ ϕ.varsL ϕ.varsR bs σ) :
    RFormula.sat ϕ bs ↔ Formula.sat (encode ρ ϕ) σ :=
  RFormula.bridge ρ ϕ ϕ.varsL ϕ.varsR (le_refl _) (le_refl _) hd bs σ hb

/-- The join state `ωL ⊗ ξ(ωR)` **exists** whenever left and renamed-right
variables are disjoint — so Theorem 2 is never vacuous. (Classical: the join is
defined by case-splitting on membership in the fresh right block.) -/
theorem exists_bridge (ρ : V ≃ V) (L R : Set V) (hd : Disjoint L (ρ '' R))
    (bs : BiState V) : ∃ σ, Bridges ρ L R bs σ := by
  classical
  refine ⟨fun x => if x ∈ ρ '' R then bs.2 (ρ.symm x) else bs.1 x, ⟨?_, ?_⟩⟩
  · intro x hx
    have hxR : x ∉ ρ '' R := disjoint_left.mp hd hx
    simp only [if_neg hxR]
  · intro x hx
    have hmem : ρ x ∈ ρ '' R := mem_image_of_mem ρ hx
    simp only [Function.comp_apply, if_pos hmem, Equiv.symm_apply_apply]

/-- **Theorem 2, existential form.** Bi-state truth of `ϕ` is equivalent to host
truth of the encoding at *some* (equivalently, the canonical) join state. -/
theorem RFormula.encoding_correct_exists (ρ : V ≃ V) (ϕ : RFormula V)
    (hd : Disjoint ϕ.varsL (ρ '' ϕ.varsR)) (bs : BiState V) :
    RFormula.sat ϕ bs ↔ ∃ σ, Bridges ρ ϕ.varsL ϕ.varsR bs σ ∧ Formula.sat (encode ρ ϕ) σ := by
  obtain ⟨σ, hσ⟩ := exists_bridge ρ ϕ.varsL ϕ.varsR hd bs
  constructor
  · intro h; exact ⟨σ, hσ, (RFormula.encoding_correct ρ ϕ hd bs σ hσ).mp h⟩
  · rintro ⟨σ', hσ', hsat⟩; exact (RFormula.encoding_correct ρ ϕ hd bs σ' hσ').mpr hsat

end DLRel
