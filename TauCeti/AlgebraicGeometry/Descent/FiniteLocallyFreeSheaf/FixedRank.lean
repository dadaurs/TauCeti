/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty

/-!
# Descent of finite locally free modules of fixed rank

The rank of a finite locally free module is compatible with pullback. Hence the finite locally free
modules of constant rank `r` form a full subpseudofunctor of the pseudofunctor `X ↦ Vect(X)` of
finite locally free modules.

Let `f i : X i ⟶ Y` be a family of morphisms of schemes along which morphisms of finite locally
free modules on `Y` are determined by their pullbacks. No flatness, finiteness or surjectivity of
the family is assumed. The images of the `f i` then meet every nonempty open and closed subset `Z`
of `Y`: otherwise the direct image of `𝒪_Z`, which is a nonzero finite locally free module on `Y`,
would have zero pullback to every `X i`. As the rank is locally constant, a finite locally free
module on `Y` has constant rank `r` if and only if its pullbacks to the `X i` do. Consequently,
finite locally free modules of rank `r` have effective descent along every presieve along which all
finite locally free modules have.

If the family `f` is v-surjective, then it is jointly surjective on points, so the whole rank
function of a finite locally free module on `Y` is determined by those of its pullbacks.

## Main definitions

* `TauCeti.AlgebraicGeometry.Descent.fixedRankPseudofunctor`: the pseudofunctor of finite locally
  free modules of rank `r`.
* `TauCeti.AlgebraicGeometry.Descent.fixedRankPseudofunctorEquiv`: its fibre over `X` is equivalent
  to `FiniteLocallyFreeSheaf.FixedRank X r`, compatibly with pullback by
  `TauCeti.AlgebraicGeometry.Descent.fixedRankPseudofunctorEquivPullbackIso`.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.exists_mem_of_faithful_toDescentData_vectPseudofunctor`: the
  images of the `X i` meet every nonempty open and closed subset of `Y`.
* `TauCeti.AlgebraicGeometry.Descent.isConstantRank_iff_forall_pullback_of_faithful_toDescentData`:
  a finite locally free module on `Y` has constant rank `r` if and only if its pullbacks to the
  `X i` do.
* `TauCeti.AlgebraicGeometry.Descent.rank_apply_eq_of_toDescentData_iso`: a finite locally free
  module obtained by descent has at `f i x` the rank at `x` of the given module on `X i`.
* `TauCeti.AlgebraicGeometry.Descent.isStackFor_fixedRankPseudofunctor_of_vectPseudofunctor`:
  effective descent of finite locally free modules along a presieve implies effective descent of
  those of rank `r`.
* `AlgebraicGeometry.IsVSurjective.rank_eq_iff_forall_pullback` and
  `AlgebraicGeometry.IsVSurjective.isConstantRank_iff_forall_pullback`: the rank function of a
  finite locally free module, and whether it is constant of value `r`, can be checked on a
  v-surjective family.

## References

* The Stacks Project, Tag 01C9, for the rank of a finite locally free module, and Sections 8.3 and
  8.4 for effective descent.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Descent

universe u v

/-! ### The pseudofunctor of finite locally free modules of rank `r` -/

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

/-- Constant rank `r` as a pullback-stable property of finite locally free modules. -/
@[expose]
noncomputable def isConstantRank (r : ℕ) : vectPseudofunctor.{u}.ObjectProperty where
  prop T := (FiniteLocallyFreeSheaf.isConstantRank T.as.unop r).inverseImage
    (vectPseudofunctorEquiv T.as.unop).functor

/-- The fibrewise property is that the rank is `r` at every point. -/
@[simp]
theorem isConstantRank_prop_iff (r : ℕ) (X : Scheme.{u})
    (M : vectPseudofunctor.obj (.mk (op X))) :
    (isConstantRank r).prop (.mk (op X)) M ↔
      ∀ x, ((vectPseudofunctorEquiv X).functor.obj M).rank x = r :=
  FiniteLocallyFreeSheaf.isConstantRank_iff _ r

instance (r : ℕ) : (isConstantRank.{u} r).IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    ObjectProperty.instIsClosedUnderIsomorphismsInverseImage
      (P := FiniteLocallyFreeSheaf.isConstantRank T.as.unop r) _

instance (r : ℕ) : (isConstantRank.{u} r).IsClosedUnderMapObj where
  map_obj hM f := (isConstantRank_prop_iff r _ _).2 fun x ↦
    (rank_vectPseudofunctor_map_apply f.as.unop _ x).trans ((isConstantRank_prop_iff r _ _).1 hM _)

/-- The pseudofunctor of finite locally free modules of rank `r` and all their morphisms. The fibre
over `X` is the full subcategory of the finite locally free modules on `X` whose rank is `r` at
every point. -/
@[expose]
noncomputable def fixedRankPseudofunctor (r : ℕ) : SchPseudofunctor.{u} :=
  (isConstantRank r).fullsubcategory

/-- The underlying finite locally free module of a pullback of modules of rank `r` is the pullback
of finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_map_toFunctor_obj_obj (r : ℕ) {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).map f).toFunctor.obj M).obj =
      (vectPseudofunctor.map f).toFunctor.obj M.obj := (rfl)

/-- The underlying morphism of a pullback of a morphism of modules of rank `r` is its pullback as a
morphism of finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_map_toFunctor_map_hom (r : ℕ) {T T' : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : T ⟶ T') {M N : (fixedRankPseudofunctor r).obj T} (φ : M ⟶ N) :
    (((fixedRankPseudofunctor r).map f).toFunctor.map φ).hom =
      (vectPseudofunctor.map f).toFunctor.map φ.hom := (rfl)

/-- The unit of `fixedRankPseudofunctor r` is that of `vectPseudofunctor` on underlying finite
locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_mapId_hom_toNatTrans_app_hom (r : ℕ)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).mapId T).hom.toNatTrans.app M).hom =
      (vectPseudofunctor.mapId T).hom.toNatTrans.app M.obj := (rfl)

/-- The inverse unit of `fixedRankPseudofunctor r` is that of `vectPseudofunctor` on underlying
finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_mapId_inv_toNatTrans_app_hom (r : ℕ)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).mapId T).inv.toNatTrans.app M).hom =
      (vectPseudofunctor.mapId T).inv.toNatTrans.app M.obj := (rfl)

/-- The composition comparison of `fixedRankPseudofunctor r` is that of `vectPseudofunctor` on
underlying finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_mapComp_hom_toNatTrans_app_hom (r : ℕ)
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).mapComp f g).hom.toNatTrans.app M).hom =
      (vectPseudofunctor.mapComp f g).hom.toNatTrans.app M.obj := (rfl)

/-- The inverse composition comparison of `fixedRankPseudofunctor r` is that of `vectPseudofunctor`
on underlying finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_mapComp_inv_toNatTrans_app_hom (r : ℕ)
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).mapComp f g).inv.toNatTrans.app M).hom =
      (vectPseudofunctor.mapComp f g).inv.toNatTrans.app M.obj := (rfl)

/-- The composition comparison of `fixedRankPseudofunctor r`, for a given composite `k = f ≫ g`, is
that of `vectPseudofunctor` on underlying finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_mapComp'_hom_toNatTrans_app_hom (r : ℕ)
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (k : T ⟶ T'')
    (h : f ≫ g = k) (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).mapComp' f g k h).hom.toNatTrans.app M).hom =
      (vectPseudofunctor.mapComp' f g k h).hom.toNatTrans.app M.obj := by
  subst h
  simp only [Pseudofunctor.mapComp'_eq_mapComp]
  exact fixedRankPseudofunctor_mapComp_hom_toNatTrans_app_hom r f g M

/-- The inverse composition comparison of `fixedRankPseudofunctor r`, for a given composite
`k = f ≫ g`, is that of `vectPseudofunctor` on underlying finite locally free modules. -/
@[simp]
theorem fixedRankPseudofunctor_mapComp'_inv_toNatTrans_app_hom (r : ℕ)
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (k : T ⟶ T'')
    (h : f ≫ g = k) (M : (fixedRankPseudofunctor r).obj T) :
    (((fixedRankPseudofunctor r).mapComp' f g k h).inv.toNatTrans.app M).hom =
      (vectPseudofunctor.mapComp' f g k h).inv.toNatTrans.app M.obj := by
  subst h
  simp only [Pseudofunctor.mapComp'_eq_mapComp]
  exact fixedRankPseudofunctor_mapComp_inv_toNatTrans_app_hom r f g M

/-- The fibre of `fixedRankPseudofunctor r` over `X` is the category of finite locally free sheaves
of rank `r` on `X`. The equivalence is the restriction of `vectPseudofunctorEquiv X`. -/
-- The pullback comparison below uses the functor's object map in its type.
@[expose]
noncomputable def fixedRankPseudofunctorEquiv (r : ℕ) (X : Scheme.{u}) :
    (fixedRankPseudofunctor r).obj (.mk (op X)) ≌ FiniteLocallyFreeSheaf.FixedRank X r :=
  (vectPseudofunctorEquiv X).congrFullSubcategory rfl

/-- The fibre comparison is `vectPseudofunctorEquiv` on underlying objects. -/
@[simp]
theorem fixedRankPseudofunctorEquiv_functor_obj_obj (r : ℕ) (X : Scheme.{u})
    (M : (fixedRankPseudofunctor r).obj (.mk (op X))) :
    ((fixedRankPseudofunctorEquiv r X).functor.obj M).obj =
      (vectPseudofunctorEquiv X).functor.obj M.obj := (rfl)

/-- The inverse fibre comparison is the inverse of `vectPseudofunctorEquiv` on underlying
objects. -/
@[simp]
theorem fixedRankPseudofunctorEquiv_inverse_obj_obj (r : ℕ) (X : Scheme.{u})
    (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    ((fixedRankPseudofunctorEquiv r X).inverse.obj E).obj =
      (vectPseudofunctorEquiv X).inverse.obj E.obj := (rfl)

/-- The fibre comparison is `vectPseudofunctorEquiv` on underlying morphisms. -/
@[simp]
theorem fixedRankPseudofunctorEquiv_functor_map_hom (r : ℕ) (X : Scheme.{u})
    {M N : (fixedRankPseudofunctor r).obj (.mk (op X))} (φ : M ⟶ N) :
    ((fixedRankPseudofunctorEquiv r X).functor.map φ).hom =
      (vectPseudofunctorEquiv X).functor.map φ.hom := (rfl)

/-- The inverse fibre comparison is the inverse of `vectPseudofunctorEquiv` on underlying
morphisms. -/
@[simp]
theorem fixedRankPseudofunctorEquiv_inverse_map_hom (r : ℕ) (X : Scheme.{u})
    {E F : FiniteLocallyFreeSheaf.FixedRank X r} (φ : E ⟶ F) :
    ((fixedRankPseudofunctorEquiv r X).inverse.map φ).hom =
      (vectPseudofunctorEquiv X).inverse.map φ.hom := (rfl)

/-- Pullback of a morphism of finite locally free sheaves of rank `r`, computed after forgetting the
rank, is its pullback as a morphism of sheaves of rank `r`. -/
private theorem pullback_map_comp_eqToHom {r : ℕ} {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E F : FiniteLocallyFreeSheaf.FixedRank Y r} (φ : E ⟶ F) :
    (FiniteLocallyFreeSheaf.pullback f).map φ.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f F).symm =
      eqToHom (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f E).symm ≫
        ((FiniteLocallyFreeSheaf.FixedRank.pullback f).map φ).hom := by
  simp

/-- Restricting `fixedRankPseudofunctor r` along `f` agrees with pullback of finite locally free
sheaves of rank `r` under the fibre equivalences. -/
noncomputable def fixedRankPseudofunctorEquivPullbackIso (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ((fixedRankPseudofunctor r).map f.op.toLoc).toFunctor ⋙
        (fixedRankPseudofunctorEquiv r X).functor ≅
      (fixedRankPseudofunctorEquiv r Y).functor ⋙ FiniteLocallyFreeSheaf.FixedRank.pullback f :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ ((vectPseudofunctorEquivPullbackIso f).app M.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f
        ((fixedRankPseudofunctorEquiv r Y).functor.obj M)).symm))
    fun φ ↦ ObjectProperty.hom_ext _
      (((vectPseudofunctorEquivPullbackIso f).hom.naturality_assoc φ.hom _).trans
        ((congrArg (_ ≫ ·) (pullback_map_comp_eqToHom f
          ((fixedRankPseudofunctorEquiv r Y).functor.map φ))).trans (Category.assoc _ _ _).symm))

/-- On underlying finite locally free sheaves, the pullback comparison is
`vectPseudofunctorEquivPullbackIso`. -/
@[simp]
theorem fixedRankPseudofunctorEquivPullbackIso_hom_app_hom (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (fixedRankPseudofunctor r).obj (.mk (op Y))) :
    ((fixedRankPseudofunctorEquivPullbackIso r f).hom.app M).hom =
      (vectPseudofunctorEquivPullbackIso f).hom.app M.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f
          ((fixedRankPseudofunctorEquiv r Y).functor.obj M)).symm := (rfl)

/-- On underlying finite locally free sheaves, the inverse pullback comparison is the inverse of
`vectPseudofunctorEquivPullbackIso`. -/
@[simp]
theorem fixedRankPseudofunctorEquivPullbackIso_inv_app_hom (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : (fixedRankPseudofunctor r).obj (.mk (op Y))) :
    ((fixedRankPseudofunctorEquivPullbackIso r f).inv.app M).hom =
      eqToHom (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f
          ((fixedRankPseudofunctorEquiv r Y).functor.obj M)) ≫
        (vectPseudofunctorEquivPullbackIso f).inv.app M.obj := (rfl)

/-! ### Descent -/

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

/-- If finite locally free modules have effective descent relative to a presieve, then so do finite
locally free modules of rank `r`. -/
theorem isStackFor_fixedRankPseudofunctor_of_vectPseudofunctor (r : ℕ) {Y : Scheme.{u}}
    {R : Presieve Y} (h : vectPseudofunctor.IsStackFor R) :
    (fixedRankPseudofunctor r).IsStackFor R := by
  refine (isConstantRank r).isStackFor_fullsubcategory h fun M hM ↦ ?_
  have := (Pseudofunctor.isStackFor_iff _ _).1 h
  refine (isConstantRank_iff_forall_pullback_of_faithful_toDescentData
    (fun f : R.category ↦ f.obj.hom) _ r).2 fun f ↦
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ r).2 fun x ↦ ?_
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply, ← rank_vectPseudofunctor_map_apply]
  exact (isConstantRank_prop_iff r _ _).1 (hM _ f.property) x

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
  exact hf.forall_iff

/-- Let `f i : X i ⟶ Y` be a v-surjective family of schemes. A finite locally free module on `Y` has
constant rank `r` if and only if its pullback to every `X i` has constant rank `r`. -/
theorem isConstantRank_iff_forall_pullback (hf : IsVSurjective f) (E : FiniteLocallyFreeSheaf Y)
    (r : ℕ) :
    FiniteLocallyFreeSheaf.isConstantRank Y r E ↔
      ∀ i, FiniteLocallyFreeSheaf.isConstantRank (X i) r
        ((FiniteLocallyFreeSheaf.pullback (f i)).obj E) := by
  simp only [FiniteLocallyFreeSheaf.isConstantRank_iff, FiniteLocallyFreeSheaf.rank_pullback_apply]
  exact hf.forall_iff

end AlgebraicGeometry.IsVSurjective
