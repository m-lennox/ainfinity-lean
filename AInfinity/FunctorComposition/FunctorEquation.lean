/-
Copyright (c) 2026 Marco David. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco David
-/
module

public import AInfinity.AInfinityFunctor
public import AInfinity.FunctorComposition.Assoc

/-! # The two sides of the A∞-functor equation as composites

Let `F` be A∞-functor data, with components the functor-shaped map `F.homMap` with
`s = 1`. This file identifies the two sides of the A∞-functor equation of `F` with composites of
functor-shaped maps:

* the right-hand side is the value of m' ∘ F, for the operations m' of the target;
* the left-hand side, a signed sum over the index triples (r, s, t) of the Stasheff identities,
  is the value of F ∘ (𝟙 | m), for the identity 𝟙 and the operations m of the source.

So the A∞-functor equation reads F ∘ (𝟙 | m) = m' ∘ F.

## Main results

* `AInfinityTheory.AInfinityFunctorData.compMapSum_eq_comp_map_v`: the right-hand side of the
  functor equation is the value of m' ∘ F.
* `AInfinityTheory.AInfinityFunctorData.mapCompSum_eq_compMarked_map_v`: the left-hand side of
  the functor equation is the value of F ∘ (𝟙 | m).

## Implementation notes

The left-hand side of the functor equation of `F` is the signed sum of the terms
`stasheffTerm F.homMap m`, so the second identification is the case G = `F.homMap`, D = m of
`FunctorShaped.compMarked_id_map_v_apply` in `AInfinity.Stasheff`, where the index triples of the
Stasheff identities are matched with the compositions with a marked block.
-/

@[expose] public section

noncomputable section

namespace AInfinityTheory

open GradedLinearQuiver

variable {n : ℕ}

namespace AInfinityFunctorData

variable {β β' : Type*} [AddCommGroup β] [Grading β] [AddCommGroup β'] [Grading β']
  {R : Type*} [Semiring R] {Obj Obj' : Type*}

section Operations

variable [GradedLinearQuiver β R Obj] [GradedLinearQuiver β' R Obj']
  (F : AInfinityFunctorData β β' R Obj Obj')
  (m : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2)
  (m' : FunctorShaped R (fun X : Obj' ↦ X) (GradingHom.id β') 2)
  {X : Fin (n + 1) → Obj} {deg : Fin n → β} (a : ∀ i : Fin n, ComposableHom β R X i (deg i))

/-! ### The right-hand side of the functor equation -/

section CompMap

variable [NeZero n]

/-- The right-hand side of the functor equation of `F` is the value of the composite m' ∘ F of
the operations of the target with `F`. -/
theorem compMapSum_eq_comp_map_v (d : β) (hd : targetDeg 2 deg = d) :
    F.compMapSum m' a d hd = ((m'.comp F.homMap).map X).v deg d hd a :=
  (FunctorShaped.comp_map_v_apply _ _ a hd).symm

end CompMap

/-! ### The left-hand side of the functor equation -/

section MapComp

variable [NeZero n]

/-- The left-hand side of the functor equation of `F` is the value of the composite F ∘ (𝟙 | m)
of `F` with the identity, with one input replaced by the operations of the source. -/
theorem mapCompSum_eq_compMarked_map_v (d : β) (hd : targetDeg 2 deg = d) :
    F.mapCompSum m a d hd =
      ((F.homMap.compMarked (FunctorShaped.id β R Obj) m one_add_one_eq_two).map X).v deg d hd a :=
  (FunctorShaped.compMarked_id_map_v_apply F.homMap m a one_add_one_eq_two hd).symm

end MapComp

end Operations

end AInfinityFunctorData

end AInfinityTheory
