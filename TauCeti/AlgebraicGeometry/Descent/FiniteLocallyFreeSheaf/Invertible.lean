/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# Descent of invertible modules from descent of finite locally free modules

Let `f i : X i ⟶ Y` be a family of morphisms of schemes along which morphisms of finite locally
free modules on `Y` are determined by their pullbacks. A finite locally free module on `Y` is then
invertible if and only if its pullbacks to the `X i` are invertible. No flatness, finiteness or
surjectivity of the family is needed. Consequently invertible modules and their morphisms have
effective descent along every presieve along which finite locally free modules have effective
descent.

The proof uses that a finite locally free module is invertible if and only if its rank is one at
every point, and that the rank is locally constant and compatible with pullback. The locus where
the rank is a given number is open and closed, and every nonempty open and closed subset `Z` of `Y`
meets the image of some `f i`: otherwise the direct image of `𝒪_Z`, which is a nonzero finite
locally free module on `Y`, would have zero pullback to every `X i`.

For quasi-coherent modules that are not known to be finite locally free, invertibility can be
checked on fpqc coverings: see `TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.exists_mem_of_faithful_toDescentData_vectPseudofunctor`: the
  images of the `X i` meet every nonempty open and closed subset of `Y`.
* `TauCeti.AlgebraicGeometry.Descent.isInvertible_iff_forall_pullback_of_faithful_toDescentData`:
  a finite locally free module on `Y` is invertible if and only if its pullbacks to the `X i` are.
* `TauCeti.AlgebraicGeometry.Descent.isStackFor_invertiblePseudofunctor_of_vectPseudofunctor`:
  effective descent of finite locally free modules along a presieve implies effective descent of
  invertible modules.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent

universe u v

section

variable {ι : Type v} {Y : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y)
  [(vectPseudofunctor.toDescentData f).Faithful]

/-- If morphisms of finite locally free modules on `Y` are determined by their pullbacks along a
family `f i : X i ⟶ Y`, and the pullbacks of a finite locally free module `E` are zero, then `E`
is zero. -/
private theorem isZero_of_faithful_toDescentData_vectPseudofunctor (E : FiniteLocallyFreeSheaf Y)
    (hE : ∀ i, IsZero ((Scheme.Modules.pullback (f i)).obj E.obj)) : IsZero E.obj := by
  let M := (vectPseudofunctorEquiv Y).inverse.obj E
  let z : M ⟶ M := ObjectProperty.homMk (ObjectProperty.homMk (0 : E.obj ⟶ E.obj))
  have hz : 𝟙 M = z := by
    apply (vectPseudofunctor.toDescentData f).map_injective
    ext i
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact (hE i).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).2 congr($(hz).hom.hom)

/-- If morphisms of finite locally free modules on `Y` are determined by their pullbacks along a
family `f i : X i ⟶ Y`, then the images of the `f i` meet every nonempty open and closed subset
of `Y`. -/
theorem exists_mem_of_faithful_toDescentData_vectPseudofunctor (Z : TopologicalSpace.Clopens Y)
    (hZ : (Z : Set Y).Nonempty) : ∃ (i : ι) (x : X i), f i x ∈ Z := by
  by_contra! h
  let U : Y.Opens := Z.toOpens
  have : IsClosedImmersion U.ι := U.isClosedImmersion_ι_iff.2 Z.isClosed
  let E := (FiniteLocallyFreeSheaf.pushforward U.ι).obj (𝟙_ _)
  have hE (y : Y) : E.rank y = 0 ↔ y ∉ Z := by
    rw [FiniteLocallyFreeSheaf.rank_pushforward_unit_apply,
      Scheme.Hom.finrank_eq_zero_iff_notMem_range, U.range_ι]
    rfl
  obtain ⟨y, hy⟩ := hZ
  refine (hE y).1 (E.isZero_obj_iff_forall_rank_eq_zero.1
    (isZero_of_faithful_toDescentData_vectPseudofunctor f E fun i ↦ ?_) y) hy
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj,
    FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero]
  intro x
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hE]
  exact h i x

/-- If morphisms of finite locally free modules on `Y` are determined by their pullbacks along a
family `f i : X i ⟶ Y`, then a finite locally free module on `Y` is invertible if and only if its
pullbacks to the `X i` are invertible. -/
theorem isInvertible_iff_forall_pullback_of_faithful_toDescentData
    (E : FiniteLocallyFreeSheaf Y) :
    SheafOfModules.isInvertible Y E.obj ↔
      ∀ i, SheafOfModules.isInvertible (X i) ((Scheme.Modules.pullback (f i)).obj E.obj) := by
  refine ⟨fun _ i ↦ SheafOfModules.isInvertible_pullback (f i) E.obj, fun h ↦ ?_⟩
  refine E.isInvertible_iff_forall_rank_eq_one.2 fun y ↦ ?_
  obtain ⟨i, x, hx⟩ := exists_mem_of_faithful_toDescentData_vectPseudofunctor f
    (E.rankLocus (E.rank y)) ⟨y, FiniteLocallyFreeSheaf.mem_rankLocus.2 rfl⟩
  rw [← FiniteLocallyFreeSheaf.mem_rankLocus.1 hx, ← FiniteLocallyFreeSheaf.rank_pullback_apply]
  refine ((FiniteLocallyFreeSheaf.pullback (f i)).obj E).isInvertible_iff_forall_rank_eq_one.1 ?_ x
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact h i

end

/-- If finite locally free modules have effective descent relative to a presieve, then so do
invertible modules. -/
theorem isStackFor_invertiblePseudofunctor_of_vectPseudofunctor {Y : Scheme.{u}} {R : Presieve Y}
    (h : vectPseudofunctor.IsStackFor R) : invertiblePseudofunctor.IsStackFor R := by
  rw [Pseudofunctor.isStackFor_iff] at h ⊢
  have hle (T) : isInvertible.{u}.prop T ≤ isFiniteLocallyFree.prop T := fun M hM ↦
    ((InvertibleSheaf.toFiniteLocallyFree T.as.unop).obj ⟨M.obj, hM⟩).property
  -- Instance search does not unfold `vectPseudofunctor`.
  have : (isFiniteLocallyFree.fullsubcategory.toDescentData
      fun f : R.category ↦ f.obj.hom).IsEquivalence := h
  refine (Pseudofunctor.ObjectProperty.ιOfLE hle).isEquivalence_toDescentData_of_essImage _
    (fun U ↦ ObjectProperty.fullyFaithfulιOfLE (hle (.mk (op U)))) fun M hM ↦
      ⟨⟨M.obj, (isInvertible_prop_iff _ _).2 ?_⟩, ⟨Iso.refl _⟩⟩
  refine (isInvertible_iff_forall_pullback_of_faithful_toDescentData
    (fun f : R.category ↦ f.obj.hom)
    ⟨M.obj.obj, (isFiniteLocallyFree_prop_iff _ _).1 M.property⟩).2 fun f ↦ ?_
  obtain ⟨N, ⟨e⟩⟩ := hM f
  have hp := qcohPseudofunctor_map_toFunctor_obj_obj f.obj.hom.op.toLoc M.obj
  refine (congrArg (SheafOfModules.isInvertible f.obj.left) hp).mp
    ((isInvertible_prop_iff _ _).1 ?_)
  exact (isInvertible.prop _).prop_of_iso
    ((isFiniteLocallyFree.prop (.mk (op f.obj.left))).ι.mapIso e) N.property

end TauCeti.AlgebraicGeometry.Descent
