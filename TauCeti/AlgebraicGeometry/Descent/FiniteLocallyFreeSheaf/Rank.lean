/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.FixedRank
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# The rank along descent of finite locally free modules

Let `f i : X i ⟶ Y` be a family of morphisms of schemes along which morphisms of finite locally
free modules on `Y` are determined by their pullbacks. No flatness, finiteness or surjectivity of
the family is assumed. The images of the `f i` then meet every nonempty open and closed subset `Z`
of `Y`: otherwise the direct image of `𝒪_Z`, which is a nonzero finite locally free module on `Y`,
would have zero pullback to every `X i`. As the rank is locally constant, a finite locally free
module on `Y` has constant rank `r` if and only if its pullbacks to the `X i` do. Consequently,
the vector bundles of rank `r`, that is, the objects of
`TauCeti.AlgebraicGeometry.Descent.vectorBundlePseudofunctor r`, have effective descent along every
presieve along which all finite locally free modules have.

If the family `f` is v-surjective, then it is jointly surjective on points, so the whole rank
function of a finite locally free module on `Y` is determined by those of its pullbacks. That its
rank is constant of value `r` can be checked on the pullbacks to any jointly surjective family, by
`FiniteLocallyFreeSheaf.forall_rank_eq_iff_forall_pullback_of_jointlySurjective`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.exists_mem_of_faithful_toDescentData_vectPseudofunctor`: the
  images of the `X i` meet every nonempty open and closed subset of `Y`.
* `TauCeti.AlgebraicGeometry.Descent.isConstantRank_iff_forall_pullback_of_faithful_toDescentData`:
  a finite locally free module on `Y` has constant rank `r` if and only if its pullbacks to the
  `X i` do.
* `TauCeti.AlgebraicGeometry.Descent.rank_apply_eq_of_toDescentData_iso`: a finite locally free
  module obtained by descent has at `f i x` the rank at `x` of the given module on `X i`.
* `TauCeti.AlgebraicGeometry.Descent.isStackFor_vectorBundlePseudofunctor_of_vectPseudofunctor`:
  effective descent of finite locally free modules along a presieve implies effective descent of
  those of rank `r`.
* `AlgebraicGeometry.IsVSurjective.rank_eq_iff_forall_pullback`: equality of the rank functions of
  two finite locally free modules can be checked on a v-surjective family.

## References

* The Stacks Project, Tag 01C9, for the rank of a finite locally free module, and Sections 8.3 and
  8.4 for effective descent.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent

universe u v

/-- Under the fibre equivalences of `vectPseudofunctor`, the rank of the pullback of `M` along `f`
at `x` is the rank of `M` at `f x`. -/
@[simp]
theorem rank_vectPseudofunctor_map_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : vectPseudofunctor.obj (.mk (op Y))) (x : X) :
    ((vectPseudofunctorEquiv X).functor.obj
        ((vectPseudofunctor.map f.op.toLoc).toFunctor.obj M)).rank x =
      ((vectPseudofunctorEquiv Y).functor.obj M).rank (f x) := by
  rw [← FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact congr($(FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
      ((vectPseudofunctorEquivPullbackIso f).app M))) x)

section

variable {ι : Type v} {Y : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ Y)

variable {f} in
/-- **Descent of finite locally free modules is compatible with the rank.** If a finite locally free
module `M` on `Y` is obtained from a descent datum `D` relative to a family `f i : X i ⟶ Y`, then
its rank at `f i x` is the rank at `x` of the module `D.obj i` on `X i`. -/
theorem rank_apply_eq_of_toDescentData_iso {M : vectPseudofunctor.obj (.mk (op Y))}
    {D : vectPseudofunctor.DescentData f} (e : (vectPseudofunctor.toDescentData f).obj M ≅ D)
    (i : ι) (x : X i) :
    ((vectPseudofunctorEquiv Y).functor.obj M).rank (f i x) =
      ((vectPseudofunctorEquiv (X i)).functor.obj (D.obj i)).rank x := by
  rw [← rank_vectPseudofunctor_map_apply]
  exact congr($(FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((Scheme.Modules.isFiniteLocallyFree (X i)).ι.mapIso
      ((vectPseudofunctorEquiv (X i)).functor.mapIso
        (Pseudofunctor.DescentData.isoApp e i)))) x)

/-- If morphisms of finite locally free modules on `Y` are determined by their pullbacks along a
family `f i : X i ⟶ Y`, and the pullbacks of a finite locally free module `E` are zero, then `E`
is zero. -/
private theorem isZero_of_faithful_toDescentData_vectPseudofunctor
    [(vectPseudofunctor.toDescentData f).Faithful] (E : FiniteLocallyFreeSheaf Y)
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
theorem exists_mem_of_faithful_toDescentData_vectPseudofunctor
    [(vectPseudofunctor.toDescentData f).Faithful] (Z : TopologicalSpace.Clopens Y)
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
family `f i : X i ⟶ Y`, then a finite locally free module on `Y` has constant rank `r` if and only
if its pullbacks to the `X i` have constant rank `r`. -/
theorem isConstantRank_iff_forall_pullback_of_faithful_toDescentData
    [(vectPseudofunctor.toDescentData f).Faithful] (E : FiniteLocallyFreeSheaf Y) (r : ℕ) :
    FiniteLocallyFreeSheaf.isConstantRank Y r E ↔
      ∀ i, FiniteLocallyFreeSheaf.isConstantRank (X i) r
        ((FiniteLocallyFreeSheaf.pullback (f i)).obj E) := by
  simp only [FiniteLocallyFreeSheaf.isConstantRank_iff, FiniteLocallyFreeSheaf.rank_pullback_apply]
  refine ⟨fun h i x ↦ h _, fun h y ↦ ?_⟩
  -- The locus where the rank is the rank at `y` is open and closed.
  obtain ⟨i, x, hx⟩ := exists_mem_of_faithful_toDescentData_vectPseudofunctor f
    (E.rankLocus (E.rank y)) ⟨y, FiniteLocallyFreeSheaf.mem_rankLocus.2 rfl⟩
  rw [← FiniteLocallyFreeSheaf.mem_rankLocus.1 hx, h]

end

/-- If finite locally free modules have effective descent relative to a presieve, then so do vector
bundles of rank `r`. -/
theorem isStackFor_vectorBundlePseudofunctor_of_vectPseudofunctor (r : ℕ) {Y : Scheme.{u}}
    {R : Presieve Y} (h : vectPseudofunctor.IsStackFor R) :
    (vectorBundlePseudofunctor r).IsStackFor R := by
  rw [Pseudofunctor.isStackFor_iff] at h ⊢
  have hle (T) : (isVectorBundleOfRank.{u} r).prop T ≤ isFiniteLocallyFree.prop T := fun M hM ↦
    (Scheme.Modules.isVectorBundleOfRank_iff.1 ((isVectorBundleOfRank_prop_iff r _ _).1 hM)).1
  -- Instance search does not unfold `vectPseudofunctor`.
  have : (isFiniteLocallyFree.fullsubcategory.toDescentData
      fun f : R.category ↦ f.obj.hom).IsEquivalence := h
  refine (Pseudofunctor.ObjectProperty.ιOfLE hle).isEquivalence_toDescentData_of_essImage _
    (fun U ↦ ObjectProperty.fullyFaithfulιOfLE (hle (.mk (op U)))) fun M hM ↦
      ⟨⟨M.obj, (isVectorBundleOfRank_prop_iff r _ _).2 ?_⟩, ⟨Iso.refl _⟩⟩
  have hfree := (isFiniteLocallyFree_prop_iff _ _).1 M.property
  refine Scheme.Modules.isVectorBundleOfRank_iff.2 ⟨hfree,
    (isConstantRank_iff_forall_pullback_of_faithful_toDescentData
      (fun f : R.category ↦ f.obj.hom) ⟨M.obj.obj, hfree⟩ r).2 fun f ↦ ?_⟩
  obtain ⟨N, ⟨e⟩⟩ := hM f
  have hN := (isVectorBundleOfRank_prop_iff r _ _).1 <|
    ((isVectorBundleOfRank r).prop _).prop_of_iso
      ((isFiniteLocallyFree.prop (.mk (op f.obj.left))).ι.mapIso e) N.property
  have hp := (FiniteLocallyFreeSheaf.pullback_obj_obj f.obj.hom ⟨M.obj.obj, hfree⟩).trans
    (qcohPseudofunctor_map_toFunctor_obj_obj f.obj.hom.op.toLoc M.obj).symm
  exact (Scheme.Modules.isVectorBundleOfRank_iff.1
    ((congrArg (Scheme.Modules.isVectorBundleOfRank f.obj.left r) hp).mpr hN)).2

end TauCeti.AlgebraicGeometry.Descent

/-! ### The rank along a v-surjective family -/

namespace AlgebraicGeometry.IsVSurjective

universe w u

open TauCeti.AlgebraicGeometry

variable {ι : Type w} {Y : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y}

/-- Let `f i : X i ⟶ Y` be a v-surjective family of schemes. Two finite locally free modules on `Y`
have the same rank function if and only if their pullbacks to every `X i` do. -/
theorem rank_eq_iff_forall_pullback (hf : IsVSurjective f) (E F : FiniteLocallyFreeSheaf Y) :
    E.rank = F.rank ↔ ∀ i, ((FiniteLocallyFreeSheaf.pullback (f i)).obj E).rank =
      ((FiniteLocallyFreeSheaf.pullback (f i)).obj F).rank := by
  simp only [LocallyConstant.ext_iff, FiniteLocallyFreeSheaf.rank_pullback_apply]
  refine ⟨fun h i x ↦ h _, fun h y ↦ ?_⟩
  obtain ⟨i, x, rfl⟩ := hf.exists_mem_range y
  exact h i x

end AlgebraicGeometry.IsVSurjective
