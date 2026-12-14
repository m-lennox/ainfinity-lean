/-
Copyright (c) 2026 Annie Yao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Annie Yao, Marco David, Zhan Shi
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import AInfinity.Grading
public import AInfinity.GradedLinearAlgebra
public import AInfinity.GradedLinearQuiver
public import AInfinity.MultilinearMap
public import AInfinity.StasheffIndex
public import AInfinity.FunctorShaped

/-! # A∞ operations

The higher compositions of an A∞-category on a graded `R`-linear quiver are operations
mₙ : Hom(X₀, X₁) ⊗ ⋯ ⊗ Hom(Xₙ₋₁, Xₙ) → Hom(X₀, Xₙ) of degree 2 - n, one for each n ≥ 1.
This file defines these operations, and constructors for operations, such as those of DG
categories and of linear categories, that vanish above arity two.

## Main definitions

* `AInfinityTheory.AInfinityOperation β R X`: the n-ary operations of degree 2 - n on a
  composable string of objects `X`.
* `AInfinityTheory.AInfinityOperation.ofGradedLinearMap`: a unary operation from a graded
  linear map of degree `1`.
* `AInfinityTheory.AInfinityOperation.ofBilinear`: a binary operation from a family of bilinear
  maps of degree `0`.
* `AInfinityTheory.FunctorShaped.ofArityLeTwo`: the family of operations with given unary
  and binary operations that vanish in arity at least three.

## Implementation notes

A family of higher compositions, not yet subject to any relations, is a functor-shaped map
`m : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2` over the identity, whose component
`m.map X` on a composable string `X` is an `AInfinityOperation β R X`. Constructions that depend
on such a family, such as the Stasheff sums, take it as an argument. It is bundled with the
Stasheff identities in `AInfinityCategory`. `AInfinityOperation` is the type of the operations
of a single arity, which `ofGradedLinearMap`, `ofBilinear` and `ofArityLeTwo` build.

`ofGradedLinearMap` and `ofBilinear` take their inputs in terms of the hom spaces
`(X →ᵍ[R] Y) p`, and hide both `ComposableHom` and the degree arithmetic
`(∑ k, deg k) + (2 - n : ℤ) • degOne = j` from the user.

The ring of scalars `R` is a semiring, except for `AInfinityOperation.ofGradedLinearMap`
and `AInfinityOperation.ofBilinear`, which need a commutative semiring. It is an ordinary
class parameter, so an object type may carry several rings of scalars. It is passed explicitly
wherever it cannot be inferred from later arguments: to the hom spaces `(X →ᵍ[R] Y) i`,
`ComposableHom`, `AInfinityOperation` and `homCongr`. The type of degrees `β` is passed
explicitly to `ComposableHom` and `AInfinityOperation` as well.
-/
@[expose] public section

namespace AInfinityTheory

universe u v w

open GradedLinearQuiver

variable {β : Type v} [AddCommGroup β] [Grading β]

section Semiring

variable {R : Type u} [Semiring R] {Obj : Type w}

section

variable [GradedLinearQuiver β R Obj]

variable (β R) in
/-- The n-ary A∞ operations on a composable string of objects `X`: graded multilinear
maps of degree 2 - n from the composable hom spaces to the hom space from `X 0` to
`X (Fin.last n)`. -/
abbrev AInfinityOperation {n : ℕ} (X : Fin (n + 1) → Obj) :=
  GradedMultilinearMap R (ComposableHom β R X) (X 0 →ᵍ[R] X (Fin.last n))
    ((2 - n : ℤ) • degOne)

end

/-! ### Operations vanishing above arity two -/

namespace FunctorShaped

variable [GradedLinearQuiver β R Obj]
variable (m₁ : ∀ X : Fin (1 + 1) → Obj, AInfinityOperation β R X)
  (m₂ : ∀ X : Fin (2 + 1) → Obj, AInfinityOperation β R X)

/-- The family of operations with unary operations `m₁` and binary operations `m₂`, and
vanishing operations in every arity `n ≥ 3`, as a functor-shaped map with `s = 2` over the
identity. -/
def ofArityLeTwo : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2 where
  map {n} [NeZero n] (X : Fin (n + 1) → Obj) := match n with
    | 1 => m₁ X
    | 2 => m₂ X
    | _ => 0

@[simp]
theorem ofArityLeTwo_one (X : Fin (1 + 1) → Obj) : (ofArityLeTwo m₁ m₂).map X = m₁ X :=
  rfl

@[simp]
theorem ofArityLeTwo_two (X : Fin (2 + 1) → Obj) : (ofArityLeTwo m₁ m₂).map X = m₂ X :=
  rfl

theorem ofArityLeTwo_eq_zero {n : ℕ} [NeZero n] (h₁ : n ≠ 1) (h₂ : n ≠ 2)
    (X : Fin (n + 1) → Obj) : (ofArityLeTwo m₁ m₂).map X = 0 := by
  rcases n with _ | _ | _ | n
  · exact absurd rfl (NeZero.ne 0)
  · contradiction
  · contradiction
  · rfl

end FunctorShaped

end Semiring

section CommSemiring

/-! ### Unary and binary operations from linear and bilinear maps

These constructors build multilinear maps with Mathlib's currying API, which needs a
commutative semiring of scalars. -/

variable {R : Type u} [CommSemiring R] {Obj : Type w} [GradedLinearQuiver β R Obj]

namespace AInfinityOperation

/-- The unary operation given by a graded linear map `f` of degree `1` on the morphisms from
`X 0` to `X 1`, such as the differential of a DG category. -/
def ofGradedLinearMap {X : Fin (1 + 1) → Obj}
    (f : GradedLinearMap R (X 0 →ᵍ[R, β] X 1) (X 0 →ᵍ[R] X 1) degOne) :
    AInfinityOperation β R X :=
  .mk fun deg j h ↦ MultilinearMap.ofSubsingletonₗ' 0 (f.v (deg 0) j (by simpa using h))

@[simp]
theorem ofGradedLinearMap_v_apply {X : Fin (1 + 1) → Obj}
    (f : GradedLinearMap R (X 0 →ᵍ[R, β] X 1) (X 0 →ᵍ[R] X 1) degOne) (deg : Fin 1 → β)
    (j : β) (h : targetDeg 2 deg = j)
    (a : ∀ k, ComposableHom β R X k (deg k)) :
    (ofGradedLinearMap f).v deg j h a =
      f.v (deg 0) j (by simpa [targetDeg] using h) (a 0) :=
  rfl

/-- The binary operation given by a family of bilinear maps `f p q j`, sending morphisms of
degrees `p` and `q` to a morphism of degree `j = p + q`, such as the composition of a DG
category. -/
def ofBilinear {X : Fin (2 + 1) → Obj}
    (f : ∀ p q j : β, p + q = j →
      (X 0 →ᵍ[R] X 1) p →ₗ[R] (X 1 →ᵍ[R] X 2) q →ₗ[R] (X 0 →ᵍ[R] X 2) j) :
    AInfinityOperation β R X :=
  .mk fun deg j h ↦
    LinearMap.uncurryFinTwo (f (deg 0) (deg 1) j (by simpa [Fin.sum_univ_two] using h))

@[simp]
theorem ofBilinear_v_apply {X : Fin (2 + 1) → Obj}
    (f : ∀ p q j : β, p + q = j →
      (X 0 →ᵍ[R] X 1) p →ₗ[R] (X 1 →ᵍ[R] X 2) q →ₗ[R] (X 0 →ᵍ[R] X 2) j)
    (deg : Fin 2 → β) (j : β) (h : targetDeg 2 deg = j)
    (a : ∀ k, ComposableHom β R X k (deg k)) :
    (ofBilinear f).v deg j h a =
      f (deg 0) (deg 1) j (by simpa [targetDeg, Fin.sum_univ_two] using h) (a 0) (a 1) :=
  rfl

end AInfinityOperation

end CommSemiring

end AInfinityTheory
