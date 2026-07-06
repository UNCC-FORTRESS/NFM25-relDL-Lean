/-
Copyright (c) 2026 dL-rel contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dL-rel contributors
-/
import DLLean

/-!
# relDDL syntax — the REL extension of dL (NFM'25, Fig 2 + Fig 6)

Syntax of the REL extension "dL_REL" of differential dynamic logic, from
Xiang & Chong, *Extending Dynamic Logics with First-Class Relational Reasoning*
(NFM'25). We formalize the **dL instantiation** (Fig 6), not the abstract PDL
version (Fig 2); the host logic is dL-lean (`DL.Program`, `DL.Formula`,
`DL.Term`), pinned to tag `v0.1.0-DI`.

## Fig 2 grammar (abstract, over a host logic)
```
rel program:  αr, βr ::= Pr | ?ϕr | αr;βr | αr∪βr | αr* | (α,β)
rel formula:  ϕr, ψr ::= Ar | ¬ϕr | ϕr∧ψr | [|αr|]ϕr | ⌊ϕ⌋_B   (B ∈ {L,R})
```

## Design: biprogram is the primitive; Fig-6 atomics are derived

In the dL instantiation the abstract atomic rel program `Pr` is *replaced* by
dL-specific relational programs (Fig 6: relational `x:=θ`, `x:=*` forced-equal,
same-duration ODE). Fig 6 defines each as a biprogram (+ guard):
`⟦x:=θ⟧rl = ⟦(x:=θ, x:=θ)⟧rl`, etc. So we take the **biprogram `(α,β)` as the
sole atomic program constructor** and recover the Fig-6 relational programs as
*smart constructors* (see `RProgram.rassign` etc. below). This keeps the core
inductive small and makes the encoding `π` (Def 1) clean: `π((α,β)) = α;β`.

## Design: rel terms and two kinds of projection

A `⌊θ⌋_B` (projection *term*) and a `⌊ϕ⌋_B` (projection *formula*) are both in
the language and both primitive:

* `RTerm` carries `⌊θ⌋_B` so that **mixed-side** comparisons like
  `⌊x⌋_L < ⌊x⌋_R` are expressible (Fig 6 atomic rel formula `θr ∼ δr`).
* `RFormula.proj B ϕ` = `⌊ϕ⌋_B` lifts an *arbitrary* host formula `ϕ`
  (quantifiers, boxes, …) read on one side (Fig 2 projection formula).

Neither derives from the other: mixed-side compare needs `RTerm`; a one-sided
host box `⌊[α]ψ⌋_L` needs the projection formula.

`NOTE:` marks a fidelity decision flagged for review.
-/

namespace DLRel

open DL

/-- The two executions of a bi-state: `L` (left) and `R` (right). The `B` of the
paper's `⌊·⌋_B`. -/
inductive Side where
  | L
  | R
  deriving DecidableEq, Repr

/-- REL terms `θr, δr ::= ⌊θ⌋_B | θr ⊕ δr` (Fig 6).
A projection term `⌊θ⌋_B` refers to a host dL term `θ` evaluated in the `B`
execution; `⊕` is host arithmetic (`DL.AOp`). -/
inductive RTerm (V : Type*) where
  /-- projection term `⌊θ⌋_B` -/
  | proj : Side → Term V → RTerm V
  /-- arithmetic `θr ⊕ δr` -/
  | binop : AOp → RTerm V → RTerm V → RTerm V

universe u

mutual

/-- REL programs `αr, βr ::= (α,β) | ?ϕr | αr;βr | αr∪βr | αr*`.

The abstract atomic `Pr` of Fig 2 is subsumed by the biprogram `(α,β)` in the
dL instantiation (see module doc); Fig-6 relational atomics are smart
constructors below. -/
inductive RProgram (V : Type u) where
  /-- biprogram `(α,β)`: run host program `α` on the left, `β` on the right,
  independently. This is the atomic rel-program mechanism. -/
  | biprog : Program V → Program V → RProgram V
  /-- relational test `?ϕr` -/
  | test : RFormula V → RProgram V
  /-- sequential composition `αr;βr` -/
  | seq : RProgram V → RProgram V → RProgram V
  /-- nondeterministic choice `αr∪βr` -/
  | choice : RProgram V → RProgram V → RProgram V
  /-- repetition `αr*` (lock-step: `αr^0 = (?⊤,?⊤)`) -/
  | star : RProgram V → RProgram V

/-- REL formulas `ϕr, ψr ::= (θr ∼ δr) | ¬ϕr | ϕr∧ψr | [|αr|]ϕr | ⌊ϕ⌋_B`.

`cmp` is the Fig-6 atomic rel formula `θr ∼ δr` (comparison of rel terms);
`proj` is the Fig-2 projection formula `⌊ϕ⌋_B`. -/
inductive RFormula (V : Type u) where
  /-- atomic comparison `θr ∼ δr` (`Ar` of Fig 6) -/
  | cmp : CompOp → RTerm V → RTerm V → RFormula V
  /-- negation `¬ϕr` -/
  | neg : RFormula V → RFormula V
  /-- conjunction `ϕr ∧ ψr` -/
  | and : RFormula V → RFormula V → RFormula V
  /-- rel necessity `[|αr|]ϕr` -/
  | rbox : RProgram V → RFormula V → RFormula V
  /-- projection formula `⌊ϕ⌋_B`: host formula `ϕ` read in the `B` execution -/
  | proj : Side → Formula V → RFormula V

end

namespace RFormula

variable {V : Type*}

/-- `⊤r := ⌊⊤⌋_L` (any side; a projection of host `⊤` is unconditionally true). -/
def tt : RFormula V := proj Side.L Formula.tt
/-- `⊥r := ¬⊤r`. -/
def fls : RFormula V := neg tt
/-- `ϕr ∨ ψr := ¬(¬ϕr ∧ ¬ψr)`. -/
def or (ϕ ψ : RFormula V) : RFormula V := neg (and (neg ϕ) (neg ψ))
/-- `ϕr → ψr := ¬ϕr ∨ ψr`. -/
def imp (ϕ ψ : RFormula V) : RFormula V := or (neg ϕ) ψ
/-- rel diamond `⟨⟨αr⟩⟩ϕr := ¬[|αr|]¬ϕr`. -/
def rdiamond (α : RProgram V) (ϕ : RFormula V) : RFormula V := neg (rbox α (neg ϕ))

end RFormula

namespace RProgram

variable {V : Type*}

/-- `skip = (?⊤, ?⊤)`, the biprogram identity; `αr^0` of the star semantics. -/
def skip : RProgram V := biprog (Program.test Formula.tt) (Program.test Formula.tt)

/-- Fig-6 relational deterministic assignment: `⟦x:=θ⟧rl = ⟦(x:=θ, x:=θ)⟧rl`.
Both executions run the same assignment. -/
def rassign (x : V) (θ : Term V) : RProgram V :=
  biprog (Program.assign x θ) (Program.assign x θ)

end RProgram

end DLRel
