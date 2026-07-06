/-
Copyright (c) 2026 dL-rel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dL-rel contributors
-/
import DLRel.Bridge
import DLCalTiming.Modality

/-!
# The ∀∃-modality as an encoded rel formula (reuse of dL-caltiming `faModal`)

The paper (Fig 3) encodes a mixed `∀∃` quantification over two executions as the
rel formula `[|(α,?⊤)|]⟨⟨(?⊤,β)⟩⟩ϕr` — a `[|·|]` over the left program paired
with `?⊤`, then a `⟨⟨·⟩⟩` over `?⊤` paired with the right program. Under the
encoding `π ∘ ξ` this becomes exactly dL-caltiming's ∀∃-modality
`faModal ρ α β φ = [α]⟨ρβ⟩φ` (CSF'25), up to the `?⊤` skips that `π` leaves in
place. We make that reuse precise: the encoded ∀∃-rel-formula is semantically
equivalent to `faModal` on the encoded postcondition.

This is the "reuse the ∀∃-modality for the ∀∃ fragment" deliverable; the general
biprogram encoding (self-composition `π((α,β)) = α;β`, Theorem 2 in `Bridge.lean`)
subsumes it.
-/

namespace DLRel

open DL DLCalTiming

variable {V : Type*}

/-- The mixed `∀∃` rel formula `[|(α,?⊤)|]⟨⟨(?⊤,β)⟩⟩ϕr` (Fig 3). The biprogram
skips are the host `?⊤`. -/
def faShape (α β : Program V) (ψ : RFormula V) : RFormula V :=
  .rbox (.biprog α (Program.test Formula.tt))
    (.rdiamond (.biprog (Program.test Formula.tt) β) ψ)

/-- `?⊤` on the right of a sequential composition is a skip. -/
theorem sem_seq_test_tt (γ : Program V) (s s' : State V) :
    Program.sem (Program.seq γ (Program.test Formula.tt)) s s' ↔ Program.sem γ s s' := by
  simp only [Program.sem, Formula.sat]
  constructor
  · rintro ⟨μ, hμ, rfl, _⟩; exact hμ
  · intro h; exact ⟨s', h, rfl, trivial⟩

/-- `?⊤` on the left of a sequential composition is a skip. -/
theorem sem_test_tt_seq (γ : Program V) (s s' : State V) :
    Program.sem (Program.seq (Program.test Formula.tt) γ) s s' ↔ Program.sem γ s s' := by
  simp only [Program.sem, Formula.sat]
  constructor
  · rintro ⟨μ, ⟨rfl, _⟩, h⟩; exact h
  · intro h; exact ⟨s, ⟨rfl, trivial⟩, h⟩

/-- **∀∃-modality reuse.** The encoding of the mixed `∀∃` rel formula
`[|(α,?⊤)|]⟨⟨(?⊤,β)⟩⟩ϕr` is semantically equivalent to dL-caltiming's
∀∃-modality `faModal ρ α β = [α]⟨ρβ⟩` applied to the encoded postcondition. -/
theorem sat_encode_faShape (ρ : V ≃ V) (α β : Program V) (ψ : RFormula V) (σ : State V) :
    Formula.sat (encode ρ (faShape α β ψ)) σ
      ↔ Formula.sat (faModal ρ α β (encode ρ ψ)) σ := by
  -- unfold the encoding of `faShape` to `[α;?⊤]⟨?⊤;ρβ⟩(encode ρ ψ)`
  simp only [encode, faShape, RFormula.renameR, RProgram.renameR, RFormula.enc,
    RProgram.enc, RFormula.rdiamond, Formula.rename, faModal, Formula.diamond,
    Formula.sat]
  constructor
  · intro h ν hν
    have hν' : Program.sem (Program.seq α (Program.test Formula.tt)) σ ν :=
      (sem_seq_test_tt α σ ν).mpr hν
    have := h ν hν'
    intro hcon
    apply this
    intro μ hμ
    exact hcon μ ((sem_test_tt_seq (β.rename ρ) ν μ).mp hμ)
  · intro h ν hν
    have hν' : Program.sem α σ ν := (sem_seq_test_tt α σ ν).mp hν
    have := h ν hν'
    intro hcon
    apply this
    intro μ hμ
    exact hcon μ ((sem_test_tt_seq (β.rename ρ) ν μ).mpr hμ)

end DLRel
