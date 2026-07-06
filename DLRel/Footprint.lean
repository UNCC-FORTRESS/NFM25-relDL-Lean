/-
Copyright (c) 2026 dL-rel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dL-rel contributors
-/
import DLRel.Encoding

/-!
# Footprint of renamed host constructs

The renaming `ρ : V ≃ V` transports the static footprint of a host term /
program / formula by its set-image `ρ '' ·`:

* `Term.fv_rename`, `Formula.fv_rename`, `Program.fv_rename`
* `Program.bv_rename`, `Program.mbv_rename`
* `ODESystem.boundSet_rename`, `ODESystem.readVars_rename`

These are the bookkeeping lemmas that make the freshness/disjointness side
condition `Disjoint L (ρ '' R)` transport through the encoding
(`enc (renameR ρ (α,β)) = α ; ρβ`, whose right footprint is `ρ '' VAR(β)`).
All are mechanical (`ρ` bijective ⟹ `ρ '' ·` commutes with `∪`, `∩`, `\`).
-/

namespace DL

open Set

variable {V : Type*}

@[simp] theorem Term.fv_rename (ρ : V ≃ V) (t : Term V) :
    (t.rename ρ).fv = ρ '' t.fv := by
  induction t with
  | var x => simp [Term.rename, Term.fv]
  | const c => simp [Term.rename, Term.fv]
  | binop op a b iha ihb => simp [Term.rename, Term.fv, iha, ihb, image_union]

theorem ODESystem.boundSet_rename (ρ : V ≃ V) (sys : ODESystem V) :
    (sys.rename ρ).boundSet = ρ '' sys.boundSet := by
  ext x
  simp only [ODESystem.boundSet, mem_setOf_eq, mem_image]
  rw [show (sys.rename ρ).bound = sys.bound.map ρ from ODESystem.bound_rename ρ sys]
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact List.mem_map.mpr ⟨a, ha, rfl⟩

theorem ODESystem.readVars_rename (ρ : V ≃ V) (sys : ODESystem V) :
    (sys.rename ρ).readVars = ρ '' sys.readVars := by
  ext x
  simp only [ODESystem.readVars, ODESystem.rename, mem_setOf_eq, mem_image,
    List.mem_map]
  constructor
  · rintro ⟨p, ⟨q, hq, rfl⟩, hx⟩
    rw [Term.fv_rename] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨q, hq, hy⟩, rfl⟩
  · rintro ⟨y, ⟨q, hq, hy⟩, rfl⟩
    refine ⟨(ρ q.1, q.2.rename ρ), ⟨q, hq, rfl⟩, ?_⟩
    rw [Term.fv_rename]; exact ⟨y, hy, rfl⟩

@[simp] theorem Program.bv_rename (ρ : V ≃ V) (α : Program V) :
    (α.rename ρ).bv = ρ '' α.bv := by
  cases α with
  | assign x θ => simp [Program.rename, Program.bv]
  | assignAny x => simp [Program.rename, Program.bv]
  | ode sys ψ => simp [Program.rename, Program.bv, ODESystem.boundSet_rename]
  | test ϕ => simp [Program.rename, Program.bv]
  | seq a b =>
      simp [Program.rename, Program.bv, Program.bv_rename ρ a,
        Program.bv_rename ρ b, image_union]
  | choice a b =>
      simp [Program.rename, Program.bv, Program.bv_rename ρ a,
        Program.bv_rename ρ b, image_union]
  | star a => simp [Program.rename, Program.bv, Program.bv_rename ρ a]

@[simp] theorem Program.mbv_rename (ρ : V ≃ V) (α : Program V) :
    (α.rename ρ).mbv = ρ '' α.mbv := by
  cases α with
  | assign x θ => simp [Program.rename, Program.mbv]
  | assignAny x => simp [Program.rename, Program.mbv]
  | ode sys ψ => simp [Program.rename, Program.mbv, ODESystem.boundSet_rename]
  | test ϕ => simp [Program.rename, Program.mbv]
  | seq a b =>
      simp [Program.rename, Program.mbv, Program.mbv_rename ρ a,
        Program.mbv_rename ρ b, image_union]
  | choice a b =>
      simp [Program.rename, Program.mbv, Program.mbv_rename ρ a,
        Program.mbv_rename ρ b, image_inter ρ.injective]
  | star a => simp [Program.rename, Program.mbv]

mutual
theorem Program.fv_rename (ρ : V ≃ V) (α : Program V) :
    (α.rename ρ).fv = ρ '' α.fv := by
  cases α with
  | assign x θ => simp [Program.rename, Program.fv, Term.fv_rename]
  | assignAny x => simp [Program.rename, Program.fv]
  | ode sys ψ =>
      simp only [Program.rename, Program.fv, ODESystem.boundSet_rename,
        ODESystem.readVars_rename, Formula.fv_rename ρ ψ, image_union]
  | test ϕ => simp [Program.rename, Program.fv, Formula.fv_rename ρ ϕ]
  | seq a b =>
      simp only [Program.rename, Program.fv, Program.fv_rename ρ a,
        Program.fv_rename ρ b, Program.mbv_rename, image_union,
        image_sdiff ρ.injective]
  | choice a b =>
      simp only [Program.rename, Program.fv, Program.fv_rename ρ a,
        Program.fv_rename ρ b, image_union]
  | star a => simp only [Program.rename, Program.fv, Program.fv_rename ρ a]

theorem Formula.fv_rename (ρ : V ≃ V) (φ : Formula V) :
    (φ.rename ρ).fv = ρ '' φ.fv := by
  cases φ with
  | tt => simp [Formula.rename, Formula.fv]
  | cmp op a b => simp [Formula.rename, Formula.fv, Term.fv_rename, image_union]
  | neg ψ => simp [Formula.rename, Formula.fv, Formula.fv_rename ρ ψ]
  | and ψ χ =>
      simp only [Formula.rename, Formula.fv, Formula.fv_rename ρ ψ,
        Formula.fv_rename ρ χ, image_union]
  | all x ψ =>
      simp only [Formula.rename, Formula.fv, Formula.fv_rename ρ ψ]
      rw [show ({ρ x} : Set V) = ρ '' {x} from (image_singleton).symm,
        image_sdiff ρ.injective]
  | box α ψ =>
      simp only [Formula.rename, Formula.fv, Program.fv_rename ρ α,
        Formula.fv_rename ρ ψ, Program.mbv_rename, image_union,
        image_sdiff ρ.injective]
end

/-- Footprint `VAR = FV ∪ BV` of a renamed program is the image of the footprint. -/
theorem Program.vars_rename (ρ : V ≃ V) (α : Program V) :
    (α.rename ρ).fv ∪ (α.rename ρ).bv = ρ '' (α.fv ∪ α.bv) := by
  rw [Program.fv_rename, Program.bv_rename, image_union]

end DL
