/-
Copyright (c) 2026 Annie Yao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Annie Yao, Marco David, Zhan Shi
-/
module

public import AInfinity.Stasheff

/-! # A∞-categories

An A∞-category is a graded `R`-linear quiver together with higher compositions
mₙ : Hom(X₀, X₁) ⊗ ⋯ ⊗ Hom(Xₙ₋₁, Xₙ) → Hom(X₀, Xₙ) of degree 2 - n, one for each n ≥ 1,
satisfying the Stasheff identities.

## Main definitions

* `AInfinityTheory.AInfinityCategory β R Obj`: a graded `R`-linear quiver with higher
  compositions `m` satisfying the Stasheff identities.

## Implementation notes

The higher compositions are a functor-shaped map `m` with `s = 2` over the identity. The
Stasheff sum of `m` is the value of the marked composite m ∘ (𝟙 | m), so the Stasheff identities
state that m ∘ (𝟙 | m) = 0 (`FunctorShaped.compMarked_id_self_eq_zero_iff`).

## References

* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2008.
-/

@[expose] public section

namespace AInfinityTheory

universe u v w

section

variable (β : Type v)
variable (R : Type u) [Semiring R]
variable (Obj : Type w)
variable [AddCommGroup β] [Grading β]

/-- An A∞-category: a graded `R`-linear quiver together with, for each `n ≥ 1` and each
composable string of objects `X`, a higher composition mₙ of degree 2 - n from the composable
hom spaces to the hom space from `X 0` to `X (Fin.last n)`, satisfying the Stasheff identities
in every arity. -/
class AInfinityCategory extends GradedLinearQuiver β R Obj where
  /-- The higher compositions mₙ, of degree 2 - n, as a functor-shaped map with `s = 2` over
  the identity. -/
  m : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2
  /-- The higher compositions satisfy the Stasheff identities: in every arity `n ≥ 1`, the
  Stasheff sum of any composable string of morphisms vanishes. -/
  stasheffSum_eq_zero {n : ℕ} [NeZero n] {X : Fin (n + 1) → Obj} {deg : Fin n → β}
    (a : ∀ i : Fin n, GradedLinearQuiver.ComposableHom β R X i (deg i)) {d : β}
    (hd : targetDeg 3 deg = d) :
    stasheffSum m a d hd = 0

end

end AInfinityTheory
