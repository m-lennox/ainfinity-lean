/-
Copyright (c) 2026 Annie Yao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Annie Yao, Marco David, Zhan Shi
-/
module

public import AInfinity.FunctorShaped
public import AInfinity.FunctorComposition.Signs

/-! # Marked composites and the Stasheff identities

Let Φ be a functor-shaped map over `g` and `ψ`, and let `F`, with `s = 1`, and `D`, with
`s = 2`, be functor-shaped maps over the same `f` and `φ`. The marked composite Φ ∘ (F | D)
(`FunctorShaped.compMarked`), over `g ∘ f` and `ψ ∘ φ`, is given by the sum defining Φ ∘ F
(`FunctorShaped.comp`), with one of the k inputs F_{i_j}(…) of Φₖ replaced by D_{i_j}(…), summed
over j, with the Koszul sign of the inputs after the j-th block. It is the derivative of
`F ↦ Φ ∘ F` at `F` in the direction `D`, and is linear in Φ and in `D`.

For the identity 𝟙, only the compositions all of whose unmarked blocks have size one contribute
to G ∘ (𝟙 | D). They are indexed by the triples (r, s, t) with r + s + t = n and s ≥ 1, and
$$(G \circ (1 \mid D))_n(a_1, \dots, a_n) = \sum_{r + s + t = n,\ s \ge 1}
  (-1)^{\|a_{r+s+1}\| + \dots + \|a_n\|}
  G_{r+1+t}(a_1, \dots, a_r, D_s(a_{r+1}, \dots, a_{r+s}), a_{r+s+1}, \dots, a_n),$$
where ‖a‖ = |a| - 1 is the reduced degree.

For a family `m` of higher compositions mₙ of degree 2 - n, i.e. a functor-shaped map with
`s = 2` over the identity, the Stasheff sum is the value of m ∘ (𝟙 | m), and the Stasheff
identities state that it vanishes. For an A∞-functor `F` and the operations `m` of its source,
F ∘ (𝟙 | m) is the left-hand side of the A∞-functor equation of `F`.

## Main definitions

* `AInfinityTheory.FunctorShaped.pick`: the choice between an unmarked map `F` and a marked
  map `D`.
* `AInfinityTheory.FunctorShaped.compMarked`: the composite Φ ∘ (F | D).
* `AInfinityTheory.stasheffInputsIn`, `AInfinityTheory.stasheffInputsOut`: the inputs of the
  inner and of the outer map of the (r, s, t) term of G ∘ (𝟙 | D).
* `AInfinityTheory.stasheffInner`, `AInfinityTheory.stasheffOuter`: the inner output and the
  outer value of the (r, s, t) term.
* `AInfinityTheory.stasheffTerm`: the (r, s, t) term of G ∘ (𝟙 | D), without its Koszul sign.
* `AInfinityTheory.stasheffSum`: the Stasheff sum of `m` in arity n, the value of m ∘ (𝟙 | m).

## Main results

* `AInfinityTheory.FunctorShaped.compMarked_map_v_apply`: the value of Φ ∘ (F | D), as a signed
  sum over the compositions with a marked block.
* `AInfinityTheory.FunctorShaped.compMarked_id_map_v_apply`: the value of G ∘ (𝟙 | D), as a
  signed sum of the terms `stasheffTerm` over the index triples.
* `AInfinityTheory.stasheffSum_eq_signedStasheffSum`: the Stasheff sum, term by term.
* `AInfinityTheory.FunctorShaped.compMarked_id_self_eq_zero_iff`: m ∘ (𝟙 | m) = 0 if and only
  if all Stasheff sums of `m` vanish.
* `AInfinityTheory.stasheffTerm_eq_zero_of_arity_notMem`: if `m` vanishes in every arity
  outside `S`, a Stasheff term vanishes unless both its inner and its outer arity lie in `S`.
* `AInfinityTheory.stasheffSum_eq_zero_of_arity_notMem`: the corresponding vanishing of the
  Stasheff sum, when every index triple has an arity outside `S`.
* `AInfinityTheory.stasheffSum_arity_one`, `AInfinityTheory.stasheffSum_arity_two`,
  `AInfinityTheory.stasheffSum_arity_three`: the Stasheff sums in arities 1, 2 and 3,
  written out term by term.

## Implementation notes

A term of Φ ∘ (F | D) with marked block `m` is the term `FunctorShaped.compTerm` for the choice
`fun l ↦ pick F D (decide (l = m))`: the choice between `F` and `D` is made by a Boolean, so that
statements about it are proved by cases on the Boolean and no cast between the degrees of `F` and
`D` is needed. The degree `u` of Φ ∘ (F | D) is an argument, with a proof of `s + 1 = u`, so that
a composite G ∘ (F | D), of degree `1 + 1`, is again a marked map.

The compositions with a marked block all of whose other blocks have size one are the outer
compositions `StasheffIndex.outerMark` of the index triples: (r, s, t) gives r blocks of size one,
the marked block of size s, and t blocks of size one. The index triples, the object strings
`stasheffObjIn`/`stasheffObjOut`, the input degrees `stasheffDegIn`/`stasheffDegOut` and the
Koszul signs are in `AInfinity.StasheffIndex`.

The inputs of the outer map are transported to its hom spaces with `homCongr`. They are described
in the type of all morphisms `GradedLinearQuiver.Total`, where these transports are invisible
(`total_stasheffInputsOut_left`, `total_stasheffInputsOut_middle`,
`total_stasheffInputsOut_right`).

## References

* P. Seidel, *Fukaya categories and Picard–Lefschetz theory*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2008.
-/

@[expose] public section

noncomputable section

namespace AInfinityTheory

open GradedLinearQuiver

variable {n : ℕ}

/-! ### The marked composite Φ ∘ (F | D) -/

namespace FunctorShaped

variable {β β' β'' : Type*} [AddCommGroup β] [Grading β] [AddCommGroup β'] [Grading β']
  [AddCommGroup β''] [Grading β''] {R : Type*} [Semiring R] {Obj Obj' Obj'' : Type*}
  [GradedLinearQuiver β R Obj] [GradedLinearQuiver β' R Obj'] [GradedLinearQuiver β'' R Obj'']
  {f : Obj → Obj'} {φ : β →+ᵍ β'} {g : Obj' → Obj''} {ψ : β' →+ᵍ β''} {s u : ℤ}

/-! #### Marked choices -/

/-- The choice between an unmarked functor-shaped map `F` with `s = 1` and a marked one
`D` with `s = 2`, together with its degree. -/
def pick (F : FunctorShaped R f φ 1) (D : FunctorShaped R f φ 2)
    (b : Bool) : Σ u : ℤ, FunctorShaped R f φ u :=
  bif b then ⟨2, D⟩ else ⟨1, F⟩

@[simp]
lemma pick_false (F : FunctorShaped R f φ 1) (D : FunctorShaped R f φ 2) :
    pick F D false = ⟨1, F⟩ :=
  rfl

@[simp]
lemma pick_true (F : FunctorShaped R f φ 1) (D : FunctorShaped R f φ 2) :
    pick F D true = ⟨2, D⟩ :=
  rfl

lemma pick_fst_sub_one (F : FunctorShaped R f φ 1)
    (D : FunctorShaped R f φ 2) (b : Bool) :
    (pick F D b).1 - 1 = bif b then 1 else 0 := by
  cases b <;> rfl

section PickBlock

variable {X : Fin (n + 1) → Obj} {deg : Fin n → β}
  (a : ∀ i : Fin n, ComposableHom β R X i (deg i)) (c : Composition n) (l : Fin c.length)

/-- The value of an unmarked choice on a block is the value of the unmarked map. -/
lemma total_pick_blockMap_of_false (A : FunctorShaped R f φ 1)
    (D : FunctorShaped R f φ 2) {b : Bool} (hb : b = false) :
    Total.of ((pick A D b).2.blockMap a c l) = Total.of (A.blockMap a c l) := by
  subst hb
  rfl

/-- The value of a marked choice on a block is the value of the marked map. -/
lemma total_pick_blockMap_of_true (A : FunctorShaped R f φ 1)
    (D : FunctorShaped R f φ 2) {b : Bool} (hb : b = true) :
    Total.of ((pick A D b).2.blockMap a c l) = Total.of (D.blockMap a c l) := by
  subst hb
  rfl

/-- The value of an unmarked identity on a block of size other than one vanishes. -/
lemma pick_id_blockMap_eq_zero
    (D : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2) {b : Bool}
    (hb : b = false) (hl : c.blocksFun l ≠ 1) :
    (pick (FunctorShaped.id β R Obj) D b).2.blockMap a c l = 0 := by
  subst hb
  exact id_blockMap_eq_zero a c l hl

end PickBlock

/-! #### The composite Φ ∘ (F | D) -/

section CompMarked

variable (Φ : FunctorShaped R g ψ s) (F : FunctorShaped R f φ 1)
  (D : FunctorShaped R f φ 2)

lemma sum_pick_fst_sub_one {k : ℕ} (m : Fin k) :
    ∑ l : Fin k, ((pick F D (decide (l = m))).1 - 1) = 1 := by
  simp [pick_fst_sub_one]

/-- A term of Φ ∘ (F | D) has the degree of a map of degree one more than Φ. -/
lemma compMarked_deg (deg : Fin n → β) (c : Composition n) (m : Fin c.length) (hu : s + 1 = u)
    {j : β} (hj : targetDeg u deg = j) :
    ψ (targetDeg s fun l ↦
      φ (targetDeg (pick F D (decide (l = m))).1 fun i ↦ deg (c.embedding l i))) = (ψ.comp φ) j :=
  degMap_targetDeg_degMap_targetDeg_embedding φ ψ deg c _
    (by rw [sum_pick_fst_sub_one, hu]) hj

/-- The composite Φ ∘ (F | D) of a functor-shaped map Φ with a functor-shaped
map `F` with `s = 1`, with one input replaced by `D` with `s = 2`. Its component of arity n is
the sum, over all compositions i₁ + ⋯ + iₖ = n and all blocks `m`, of Φₖ applied to the values of
`F` on the blocks other than `m` and to the value of `D` on the block `m`, with the Koszul sign
of the inputs after the block `m`. It is the derivative of `F ↦ Φ ∘ F` at `F` in the direction
`D`, and is linear in Φ and in `D`. Its degree `u` is one more than the degree `s` of Φ. -/
def compMarked (hu : s + 1 = u) : FunctorShaped R (fun X ↦ g (f X)) (ψ.comp φ) u where
  map X := .mk fun deg j hj ↦ ∑ c : Composition _, ∑ m : Fin c.length,
    tailSign deg (c.sizeUpTo (m + 1)) •
      Φ.compTermMultilinearMap X deg c (fun l ↦ pick F D (decide (l = m))) ((ψ.comp φ) j)
        (compMarked_deg F D deg c m hu hj)

variable {X : Fin (n + 1) → Obj} {deg : Fin n → β} (a : ∀ i : Fin n, ComposableHom β R X i (deg i))
  [NeZero n] {j : β}

/-- The value of the component of arity n of Φ ∘ (F | D): the signed sum, over all compositions
`c` of `n` and all blocks `m` of `c`, of Φ applied to the values of `F` on the blocks of `c`
other than `m` and the value of `D` on the block `m`. -/
lemma compMarked_map_v_apply (hu : s + 1 = u) (hj : targetDeg u deg = j) :
    ((Φ.compMarked F D hu).map X).v deg j hj a =
      ∑ c : Composition n, ∑ m : Fin c.length, tailSign deg (c.sizeUpTo (m + 1)) •
        Φ.compTerm a c (fun l ↦ pick F D (decide (l = m))) ((ψ.comp φ) j)
          (compMarked_deg F D deg c m hu hj) :=
  (sum_apply Finset.univ (fun c : Composition n ↦ ∑ m : Fin c.length,
    tailSign deg (c.sizeUpTo (m + 1)) • Φ.compTermMultilinearMap X deg c
      (fun l ↦ pick F D (decide (l = m))) ((ψ.comp φ) j) (compMarked_deg F D deg c m hu hj))
    a).trans (Finset.sum_congr rfl fun c _ ↦ sum_apply Finset.univ (fun m : Fin c.length ↦
      tailSign deg (c.sizeUpTo (m + 1)) • Φ.compTermMultilinearMap X deg c
        (fun l ↦ pick F D (decide (l = m))) ((ψ.comp φ) j) (compMarked_deg F D deg c m hu hj)) a)

end CompMarked

end FunctorShaped

/-! ### The terms of G ∘ (𝟙 | D)

Throughout, `G` is a functor-shaped map of any degree `s` over `g` and `ψ`, and `D` is a
functor-shaped map with `s = 2` over the identity. -/

section Terms

variable {β β' : Type*} [AddCommGroup β] [Grading β] [AddCommGroup β'] [Grading β']
  {R : Type*} [Semiring R] {Obj Obj' : Type*} [GradedLinearQuiver β R Obj]
  [GradedLinearQuiver β' R Obj'] {g : Obj → Obj'} {ψ : β →+ᵍ β'} {s u : ℤ}
  (G : FunctorShaped R g ψ s) (D : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2)
  {X : Fin (n + 1) → Obj} {deg : Fin n → β}
  (a : ∀ i : Fin n, ComposableHom β R X i (deg i)) (p : StasheffIndex n)

/-- The inputs of the inner map Dₛ of the (r, s, t) term: the s inputs after the first r, as
morphisms between the objects of the inner map. -/
def stasheffInputsIn :
    ∀ j : Fin p.s, ComposableHom β R (stasheffObjIn X p) j (stasheffDegIn deg p j) :=
  fun j ↦ a (p.innerIndex j)

omit [AddCommGroup β] [Grading β] in
@[simp]
lemma stasheffInputsIn_apply (j : Fin p.s) : stasheffInputsIn a p j = a (p.innerIndex j) :=
  rfl

/-- The inner output of the (r, s, t) term, Dₛ applied to the s inputs after the first r, in any
degree `d` equal to its degree `stasheffInnerDeg deg p`. -/
def stasheffInner (d : β) (hd : stasheffInnerDeg deg p = d) :
    (stasheffObjIn X p 0 →ᵍ[R] stasheffObjIn X p (Fin.last p.s)) d :=
  (D.map (stasheffObjIn X p)).v (stasheffDegIn deg p) d hd (stasheffInputsIn a p)

/-- The inputs of the outer map of the (r, s, t) term: the first r inputs, then the inner output,
then the last t inputs, each transported to the hom space between the corresponding objects of
the outer map. -/
def stasheffInputsOut :
    ∀ i : Fin (p.r + 1 + p.t), ComposableHom β R (stasheffObjOut X p) i (stasheffDegOut deg p i) :=
  Fin.addCases
    (Fin.snoc (fun j ↦ homCongr R (by simp) (by simp) (by simp) (a (p.leftIndex j)))
      (homCongr R (by simp) (by simp) (by simp) (stasheffInner D a p _ rfl)))
    fun k ↦ homCongr R (by simp) (by simp) (by simp) (a (p.rightIndex k))

/-- Before the inner output, the inputs of the outer map are the original inputs. -/
@[simp]
lemma total_stasheffInputsOut_left (j : Fin p.r) :
    Total.of (stasheffInputsOut D a p (j.castSucc.castAdd p.t)) = Total.of (a (p.leftIndex j)) := by
  simp [stasheffInputsOut]

/-- After the inner output, the inputs of the outer map are the original inputs. -/
@[simp]
lemma total_stasheffInputsOut_right (k : Fin p.t) :
    Total.of (stasheffInputsOut D a p (k.natAdd (p.r + 1))) = Total.of (a (p.rightIndex k)) := by
  simp [stasheffInputsOut]

/-- The middle input of the outer map is the inner output. -/
lemma total_stasheffInputsOut_middle (d : β) (hd : stasheffInnerDeg deg p = d) :
    Total.of (stasheffInputsOut D a p p.middleIndex) = Total.of (stasheffInner D a p d hd) := by
  subst hd
  simp [stasheffInputsOut]

lemma stasheffInputsOut_middle_eq_zero_of_inner_eq_zero
    (hinner : ∀ d hd, stasheffInner D a p d hd = 0) :
    stasheffInputsOut D a p p.middleIndex = 0 := by
  simp [stasheffInputsOut, hinner]

/-- The outer value of the (r, s, t) term: the component of arity r + 1 + t of `G` applied to
`stasheffInputsOut D a p`, in degree `ψ d` for any `d` equal to its degree. -/
def stasheffOuter (d : β) (hd : targetDeg s (stasheffDegOut deg p) = d) :
    (g (stasheffObjOut X p 0) →ᵍ[R] g (stasheffObjOut X p (Fin.last (p.r + 1 + p.t)))) (ψ d) :=
  (G.map (stasheffObjOut X p)).v (stasheffDegOut deg p) d hd (stasheffInputsOut D a p)

/-- The (r, s, t) term of G ∘ (𝟙 | D), without its Koszul sign: the outer value `stasheffOuter`,
transported to the hom space from `g (X 0)` to `g (X (Fin.last n))`, in degree `ψ d` for any `d`
equal to the degree of a map of degree `u = s + 1` applied to the inputs. -/
def stasheffTerm (hu : s + 1 = u) (d : β) (hd : targetDeg u deg = d) :
    (g (X 0) →ᵍ[R] g (X (Fin.last n))) (ψ d) :=
  homCongr R (by simp) (by simp) rfl
    (stasheffOuter G D a p d ((targetDeg_stasheffDegOut_of_add_eq deg p hu).trans hd))

lemma stasheffInner_eq_zero_of_map_eq_zero
    (hD : ∀ d hd, (D.map (stasheffObjIn X p)).v (stasheffDegIn deg p) d hd = 0)
    (d : β) (hd : stasheffInnerDeg deg p = d) :
    stasheffInner D a p d hd = 0 := by
  rw [stasheffInner, hD d hd]
  rfl

lemma stasheffOuter_eq_zero_of_map_eq_zero
    (hG : ∀ d hd, (G.map (stasheffObjOut X p)).v (stasheffDegOut deg p) d hd = 0)
    (d : β) (hd : targetDeg s (stasheffDegOut deg p) = d) :
    stasheffOuter G D a p d hd = 0 := by
  rw [stasheffOuter, hG, zero_apply]

lemma stasheffOuter_eq_zero_of_inner_eq_zero
    (hinner : ∀ d hd, stasheffInner D a p d hd = 0)
    (d : β) (hd : targetDeg s (stasheffDegOut deg p) = d) :
    stasheffOuter G D a p d hd = 0 :=
  MultilinearMap.map_coord_zero ((G.map (stasheffObjOut X p)).v (stasheffDegOut deg p) d hd)
    p.middleIndex (stasheffInputsOut_middle_eq_zero_of_inner_eq_zero D a p hinner)

lemma stasheffTerm_eq_zero_iff_outer_eq_zero (hu : s + 1 = u) (d : β)
    (hd : targetDeg u deg = d) :
    stasheffTerm G D a p hu d hd = 0 ↔
      stasheffOuter G D a p d ((targetDeg_stasheffDegOut_of_add_eq deg p hu).trans hd) = 0 :=
  (homCongr R _ _ rfl).map_eq_zero_iff

lemma stasheffTerm_eq_zero_of_outer_map_eq_zero
    (hG : ∀ d hd, (G.map (stasheffObjOut X p)).v (stasheffDegOut deg p) d hd = 0)
    (hu : s + 1 = u) (d : β) (hd : targetDeg u deg = d) :
    stasheffTerm G D a p hu d hd = 0 :=
  (stasheffTerm_eq_zero_iff_outer_eq_zero G D a p hu d hd).2
    (stasheffOuter_eq_zero_of_map_eq_zero G D a p hG _ _)

lemma stasheffTerm_eq_zero_of_inner_map_eq_zero
    (hD : ∀ d hd, (D.map (stasheffObjIn X p)).v (stasheffDegIn deg p) d hd = 0)
    (hu : s + 1 = u) (d : β) (hd : targetDeg u deg = d) :
    stasheffTerm G D a p hu d hd = 0 :=
  (stasheffTerm_eq_zero_iff_outer_eq_zero G D a p hu d hd).2
    (stasheffOuter_eq_zero_of_inner_eq_zero G D a p
      (stasheffInner_eq_zero_of_map_eq_zero D a p hD) _ _)

/-- The Koszul sign of an index triple is the sign of the term of its outer composition with its
marked block. -/
lemma stasheffSign_eq_tailSign_outerComposition :
    stasheffSign deg p = tailSign deg (p.outerComposition.sizeUpTo (p.outerMiddle + 1)) := by
  refine (stasheffSign_eq_tailSign deg p).trans (congrArg _ ?_)
  have := p.sum_eq
  have := p.one_le_s
  change p.r + p.s = p.outerComposition.sizeUpTo (p.r + 1)
  rw [p.sizeUpTo_outerComposition]
  split_ifs <;> omega

end Terms

/-! ### The value of G ∘ (𝟙 | D) as a sum over the index triples -/

namespace FunctorShaped

section CompMarkedId

variable {β β' : Type*} [AddCommGroup β] [Grading β] [AddCommGroup β'] [Grading β']
  {R : Type*} [Semiring R] {Obj Obj' : Type*} [GradedLinearQuiver β R Obj]
  [GradedLinearQuiver β' R Obj'] {g : Obj → Obj'} {ψ : β →+ᵍ β'} {s u : ℤ}
  (G : FunctorShaped R g ψ s) (D : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2)
  {X : Fin (n + 1) → Obj} {deg : Fin n → β}
  (a : ∀ i : Fin n, ComposableHom β R X i (deg i)) (p : StasheffIndex n)

local notation "𝟙" => FunctorShaped.id β R Obj

/-- The value of the identity on a block of size one of the outer composition of an index triple
is the input of that block. -/
lemma total_pick_blockMap_outerComposition_of_ne (x : Fin p.outerComposition.length)
    (hx : (x : ℕ) ≠ p.r) (i : Fin n)
    (hi : (i : ℕ) = if (x : ℕ) ≤ p.r then (x : ℕ) else x + p.s - 1) :
    Total.of ((pick 𝟙 D (decide (x = p.outerMiddle))).2.blockMap a p.outerComposition x) =
      Total.of (a i) := by
  refine (total_pick_blockMap_of_false a _ x 𝟙 D
    (decide_eq_false fun hm ↦ hx (congrArg Fin.val hm))).trans ?_
  refine (total_id_blockMap a _ x (p.blocksFun_outerComposition_of_ne x hx)).trans ?_
  refine congrArg (fun i ↦ Total.of (a i)) (Fin.ext ?_)
  rw [p.val_embedding_outerComposition, hi]
  exact add_zero _

/-- The value of `D` on the marked block of the outer composition of an index triple is the
inner output of the corresponding term. -/
lemma total_pick_blockMap_outerComposition_middle (d : β) (hd : stasheffInnerDeg deg p = d) :
    Total.of ((pick 𝟙 D (decide (p.outerMiddle = p.outerMiddle))).2.blockMap a
      p.outerComposition p.outerMiddle) = Total.of (stasheffInner D a p d hd) := by
  refine (total_pick_blockMap_of_true a _ _ 𝟙 D (decide_eq_true rfl)).trans ?_
  simp only [blockMap, stasheffInner, Total.of_homCongr]
  refine D.total_map_congr p.blocksFun_outerComposition_middle _ _ fun i ↦ ?_
  refine congrArg (fun i ↦ Total.of (a i)) (Fin.ext ?_)
  rw [p.val_embedding_outerComposition]
  change (if p.r ≤ p.r then p.r else p.r + p.s - 1) + (i : ℕ) = p.r + (i : ℕ)
  simp only [le_refl, ↓reduceIte]

variable [NeZero n]

/-- The (r, s, t) term of G ∘ (𝟙 | D) is the term of the composite indexed by the outer
composition of (r, s, t), with its marked block. -/
lemma total_stasheffTerm (hu : s + 1 = u) (d : β) (hd : targetDeg u deg = d) (d' : β')
    (hd' : _) :
    Total.of (stasheffTerm G D a p hu d hd) =
      Total.of (G.compTerm a p.outerComposition
        (fun l ↦ pick 𝟙 D (decide (l = p.outerMiddle))) d' hd') := by
  simp only [stasheffTerm, stasheffOuter, compTerm, applyBlocks, Total.of_homCongr]
  refine G.total_map_congr p.length_outerComposition.symm _ _ fun i ↦ ?_
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last =>
      exact (total_stasheffInputsOut_middle D a p _ rfl).trans
        (total_pick_blockMap_outerComposition_middle D a p _ rfl).symm
    | cast j =>
      rw [total_stasheffInputsOut_left]
      refine (total_pick_blockMap_outerComposition_of_ne D a p _ (Nat.ne_of_lt j.2) _ ?_).symm
      have := j.2
      change (j : ℕ) = if (j : ℕ) ≤ p.r then (j : ℕ) else j + p.s - 1
      split_ifs <;> omega
  | right k =>
    rw [total_stasheffInputsOut_right]
    refine (total_pick_blockMap_outerComposition_of_ne D a p _
      (by change p.r + 1 + (k : ℕ) ≠ p.r; omega) _ ?_).symm
    change p.r + p.s + (k : ℕ) =
      if p.r + 1 + (k : ℕ) ≤ p.r then p.r + 1 + (k : ℕ) else p.r + 1 + k + p.s - 1
    split_ifs <;> omega

/-- A term of G ∘ (𝟙 | D) vanishes unless its composition with its marked block is the outer
composition of an index triple. -/
lemma compTerm_pick_id_eq_zero (x : Σ c : Composition n, Fin c.length)
    (hx : x ∉ Set.range (StasheffIndex.outerMark (n := n))) (d' : β') (hd' : _) :
    G.compTerm a x.1 (fun l ↦ pick 𝟙 D (decide (l = x.2))) d' hd' = 0 := by
  obtain ⟨l, hl, hl'⟩ : ∃ l, l ≠ x.2 ∧ x.1.blocksFun l ≠ 1 := by
    by_contra hall
    exact hx (StasheffIndex.mem_range_outerMark x fun l hl ↦ by_contra fun hl' ↦ hall ⟨l, hl, hl'⟩)
  simp only [compTerm, applyBlocks]
  refine (congrArg _ (MultilinearMap.map_coord_zero _ l ?_)).trans (map_zero _)
  exact pick_id_blockMap_eq_zero a x.1 l D (decide_eq_false hl) hl'

/-- The value of G ∘ (𝟙 | D) is the signed sum, over the index triples (r, s, t), of
`G_{r+1+t}(a₁, …, a_r, D_s(a_{r+1}, …, a_{r+s}), a_{r+s+1}, …, aₙ)`. -/
theorem compMarked_id_map_v_apply (hu : s + 1 = u) {d : β} (hd : targetDeg u deg = d) :
    ((G.compMarked 𝟙 D hu).map X).v deg d hd a =
      signedStasheffSum deg fun p ↦ stasheffTerm G D a p hu d hd := by
  rw [compMarked_map_v_apply, Finset.sum_sigma', Finset.univ_sigma_univ]
  refine (Fintype.sum_of_injective StasheffIndex.outerMark StasheffIndex.outerMark_injective _ _
    (fun x hx ↦ ?_) fun p ↦ ?_).symm
  · rw [compTerm_pick_id_eq_zero G D a x hx, smul_zero]
  · exact congrArg₂ (· • ·) (stasheffSign_eq_tailSign_outerComposition p)
      (Total.of_inj.1 (total_stasheffTerm G D a p hu d hd _ _))

end CompMarkedId

end FunctorShaped

/-! ### The Stasheff identities

Throughout, `m` is a family of higher compositions mₙ of degree 2 - n, as a functor-shaped map
with `s = 2` over the identity. -/

section Stasheff

variable {β : Type*} [AddCommGroup β] [Grading β] {R : Type*} [Semiring R] {Obj : Type*}
  [GradedLinearQuiver β R Obj] (m : FunctorShaped R (fun X : Obj ↦ X) (GradingHom.id β) 2)
  {X : Fin (n + 1) → Obj} {deg : Fin n → β} (a : ∀ i : Fin n, ComposableHom β R X i (deg i))

/-- The Stasheff sum of the operations `m` in arity n, in any degree `d` equal to the Stasheff
target degree: the value of the composite m ∘ (𝟙 | m) on `a`. By
`stasheffSum_eq_signedStasheffSum`, it is the signed sum, over the index triples (r, s, t), of
m_{r+1+t}(a₁, …, a_r, mₛ(a_{r+1}, …, a_{r+s}), a_{r+s+1}, …, aₙ). -/
def stasheffSum [NeZero n] (d : β) (hd : targetDeg 3 deg = d) : (X 0 →ᵍ[R] X (Fin.last n)) d :=
  ((m.compMarked (FunctorShaped.id β R Obj) m two_add_one_eq_three).map X).v deg d hd a

/-- The Stasheff sum, term by term: the signed sum, over the index triples (r, s, t), of
m_{r+1+t}(a₁, …, a_r, mₛ(a_{r+1}, …, a_{r+s}), a_{r+s+1}, …, aₙ). -/
theorem stasheffSum_eq_signedStasheffSum [NeZero n] (d : β) (hd : targetDeg 3 deg = d) :
    stasheffSum m a d hd =
      signedStasheffSum deg fun p ↦ stasheffTerm m m a p two_add_one_eq_three d hd :=
  FunctorShaped.compMarked_id_map_v_apply m m a two_add_one_eq_three hd

/-- The composite m ∘ (𝟙 | m) vanishes if and only if the Stasheff sums of `m` vanish in every
arity. -/
theorem FunctorShaped.compMarked_id_self_eq_zero_iff :
    m.compMarked (FunctorShaped.id β R Obj) m two_add_one_eq_three = 0 ↔
      ∀ {n : ℕ} [NeZero n] {X : Fin (n + 1) → Obj} {deg : Fin n → β}
        (a : ∀ i : Fin n, ComposableHom β R X i (deg i)) {d : β} (hd : targetDeg 3 deg = d),
        stasheffSum m a d hd = 0 := by
  refine ⟨fun h n _ X deg a d hd ↦ ?_, fun h ↦ ?_⟩
  · rw [stasheffSum, h]
    rfl
  · ext n _ X deg a d hd
    exact h a hd

/-- If `m` vanishes in every arity outside `S`, a Stasheff term vanishes unless both its
inner and its outer arity lie in `S`. -/
lemma stasheffTerm_eq_zero_of_arity_notMem (S : Set ℕ)
    (hm : ∀ (k : ℕ) [NeZero k], k ∉ S → ∀ X : Fin (k + 1) → Obj, m.map X = 0)
    {n : ℕ} {X : Fin (n + 1) → Obj} {deg : Fin n → β}
    (a : ∀ i : Fin n, ComposableHom β R X i (deg i)) (p : StasheffIndex n)
    (hS : p.s ∉ S ∨ p.r + 1 + p.t ∉ S) (d : β) (hd : targetDeg 3 deg = d) :
    stasheffTerm m m a p two_add_one_eq_three d hd = 0 := by
  rcases hS with hS | hS
  · exact stasheffTerm_eq_zero_of_inner_map_eq_zero m m a p
      (fun d hd ↦ by simp only [hm p.s hS]; rfl) _ d hd
  · exact stasheffTerm_eq_zero_of_outer_map_eq_zero m m a p
      (fun d hd ↦ by simp only [hm _ hS]; rfl) _ d hd

/-- If `m` vanishes in every arity outside `S`, the arity-n Stasheff sum vanishes as soon as
every index triple has its inner or its outer arity outside `S`. -/
lemma stasheffSum_eq_zero_of_arity_notMem (S : Set ℕ)
    (hm : ∀ (k : ℕ) [NeZero k], k ∉ S → ∀ X : Fin (k + 1) → Obj, m.map X = 0)
    {n : ℕ} [NeZero n] {X : Fin (n + 1) → Obj} {deg : Fin n → β}
    (hS : ∀ p : StasheffIndex n, p.s ∉ S ∨ p.r + 1 + p.t ∉ S)
    (a : ∀ i : Fin n, ComposableHom β R X i (deg i)) (d : β) (hd : targetDeg 3 deg = d) :
    stasheffSum m a d hd = 0 := by
  rw [stasheffSum_eq_signedStasheffSum]
  exact signedStasheffSum_eq_zero fun p ↦
    stasheffTerm_eq_zero_of_arity_notMem m S hm a p (hS p) d hd

/-- In arity 1, the Stasheff sum is the single term m₁(m₁(a₁)). -/
lemma stasheffSum_arity_one {X : Fin (1 + 1) → Obj} {deg : Fin 1 → β}
    (a : ∀ i : Fin 1, ComposableHom β R X i (deg i)) (d : β) (hd : targetDeg 3 deg = d) :
    stasheffSum m a d hd =
      stasheffTerm m m a ⟨0, 1, 0, rfl, le_rfl⟩ two_add_one_eq_three d hd := by
  rw [stasheffSum_eq_signedStasheffSum, signedStasheffSum, StasheffIndex.univ_one,
    Finset.sum_singleton]
  exact one_smul _ _

/-- In arity 2, the Stasheff sum has the three terms m₂(m₁(a₁), a₂),
m₂(a₁, m₁(a₂)) and m₁(m₂(a₁, a₂)), with the Koszul sign (-1)^‖a₂‖ on the
first. -/
lemma stasheffSum_arity_two {X : Fin (2 + 1) → Obj} {deg : Fin 2 → β}
    (a : ∀ i : Fin 2, ComposableHom β R X i (deg i)) (d : β) (hd : targetDeg 3 deg = d) :
    stasheffSum m a d hd =
      (sign (deg 1 - degOne)).toMul •
          stasheffTerm m m a ⟨0, 1, 1, rfl, le_rfl⟩ two_add_one_eq_three d hd +
        stasheffTerm m m a ⟨1, 1, 0, rfl, le_rfl⟩ two_add_one_eq_three d hd +
        stasheffTerm m m a ⟨0, 2, 0, rfl, one_le_two⟩ two_add_one_eq_three d hd := by
  rw [stasheffSum_eq_signedStasheffSum, signedStasheffSum, StasheffIndex.univ_two,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [stasheffSign, Fin.prod_univ_one, Fin.prod_univ_zero, one_smul, add_assoc]
  rfl

/-- In arity 3, the Stasheff sum has six terms, one for each index triple (r, s, t), with
the Koszul signs given by `stasheffSign`. -/
lemma stasheffSum_arity_three {X : Fin (3 + 1) → Obj} {deg : Fin 3 → β}
    (a : ∀ i : Fin 3, ComposableHom β R X i (deg i)) (d : β) (hd : targetDeg 3 deg = d) :
    stasheffSum m a d hd =
      ((sign (deg 1 - degOne)).toMul * (sign (deg 2 - degOne)).toMul) •
          stasheffTerm m m a ⟨0, 1, 2, rfl, le_rfl⟩ two_add_one_eq_three d hd +
        (sign (deg 2 - degOne)).toMul •
          stasheffTerm m m a ⟨1, 1, 1, rfl, le_rfl⟩ two_add_one_eq_three d hd +
        stasheffTerm m m a ⟨2, 1, 0, rfl, le_rfl⟩ two_add_one_eq_three d hd +
        (sign (deg 2 - degOne)).toMul •
          stasheffTerm m m a ⟨0, 2, 1, rfl, one_le_two⟩ two_add_one_eq_three d hd +
        stasheffTerm m m a ⟨1, 2, 0, rfl, one_le_two⟩ two_add_one_eq_three d hd +
        stasheffTerm m m a ⟨0, 3, 0, rfl, by decide⟩ two_add_one_eq_three d hd := by
  rw [stasheffSum_eq_signedStasheffSum, signedStasheffSum, StasheffIndex.univ_three]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [stasheffSign, Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_zero,
    one_smul, add_assoc]
  rfl

end Stasheff

end AInfinityTheory
