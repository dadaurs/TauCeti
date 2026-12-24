/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Sites.QuasiCompact
import TauCeti.AlgebraicGeometry.Cover.Sigma
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Affine
import TauCeti.AlgebraicGeometry.Sites.BigZariski
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# The pseudofunctor of finite locally free modules

Finite local freeness is stable under pullback. Restricting the quasi-coherent pseudofunctor
to this property gives the pseudofunctor `vectPseudofunctor` whose fibre over a scheme `X` is
the category of finite locally free `𝒪_X`-modules, with pullback as transition functors.

A quasi-coherent module is finite locally free as soon as its pullbacks along an fpqc covering
family are. Together with fpqc descent of quasi-coherent modules, this makes `vectPseudofunctor`
a stack for the fpqc topology, hence for the fppf and Zariski topologies.

Most of this file is adapted from the files
`TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Basic` and
`TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc` by Axel Delaval, Jie Xu and Shitan
Xu, which treat invertible modules. The construction of the pseudofunctor and the proof that finite
local freeness is fpqc local follow theirs for invertibility closely.

## Main declarations

* `TauCeti.AlgebraicGeometry.Descent.isFiniteLocallyFree`: finite local freeness as a
  pullback-stable property of quasi-coherent modules;
* `TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor`: the pseudofunctor of finite locally free
  modules;
* `TauCeti.AlgebraicGeometry.Descent.vectPseudofunctorEquiv`: its fibre over `X` is equivalent to
  `FiniteLocallyFreeSheaf X`, and `vectPseudofunctorEquivPullbackIso` makes the equivalences
  compatible with pullback. In particular restriction identifies two morphisms if and only if
  pullback of sheaves does, by `vectPseudofunctor_map_toFunctor_map_eq_iff`;
* `TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor_toDescentData_obj_hom_comp_iff`:
  compatibility of morphisms with the transitions of a canonical descent datum, in terms of
  pullbacks of the underlying modules;
* `TauCeti.AlgebraicGeometry.isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology`:
  finite local freeness of a quasi-coherent module is fpqc local;
* `TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor_isStack_fpqcTopology`, with its fppf and
  Zariski consequences: finite locally free modules and their morphisms satisfy effective
  descent;
* `exists_finiteLocallyFreeSheaf_nonempty_iso_of_mem_fpqcTopology`, in the same namespace:
  quasi-coherent descent data with finite locally free components descend to a finite locally
  free sheaf.

## References

* The Stacks Project, Proposition 35.5.2 (023T), fpqc descent of quasi-coherent modules.
* The Stacks Project, Lemma 35.7.6 (05B2), descent of finite locally free modules.
-/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u v

/-! ### Finite local freeness is fpqc local -/

section Local

/-- The composite pullback of a module is finite locally free exactly when the iterated
pullback is. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff
    {A B C : Scheme.{u}} (M : A.Modules) (f : B ⟶ A) (g : C ⟶ B) :
    Scheme.Modules.isFiniteLocallyFree C ((Scheme.Modules.pullback (g ≫ f)).obj M) ↔
      Scheme.Modules.isFiniteLocallyFree C
        ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback f).obj M)) :=
  ⟨(Scheme.Modules.isFiniteLocallyFree C).prop_of_iso
      ((Scheme.Modules.pullbackComp g f).app M).symm,
    (Scheme.Modules.isFiniteLocallyFree C).prop_of_iso ((Scheme.Modules.pullbackComp g f).app M)⟩

/-- The composite pullback of a module is finite locally free if the first pullback is. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_pullback_comp
    {A B C : Scheme.{u}} (M : A.Modules) (f : B ⟶ A) (g : C ⟶ B)
    (hM : Scheme.Modules.isFiniteLocallyFree B ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isFiniteLocallyFree C ((Scheme.Modules.pullback (g ≫ f)).obj M) :=
  (Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff M f g).2
    (Scheme.Modules.isFiniteLocallyFree_pullback g hM)

/-- Over an affine base, an fpqc covering sieve with finite locally free pullbacks contains a
finite affine refinement whose disjoint union detects finite local freeness. -/
private theorem isFiniteLocallyFree_spec_of_mem_fpqcTopology {R : CommRingCat.{u}}
    (M : (Spec R).Modules) [M.IsQuasicoherent] (S : Sieve (Spec R))
    (hS : S ∈ Scheme.fpqcTopology (Spec R))
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ Spec R), S f →
      Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isFiniteLocallyFree (Spec R) M := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨Q, hQ, hle⟩ := hS
  obtain ⟨𝒰, hqc, rfl⟩ := (Scheme.mem_propQCPrecoverage_iff_exists_quasiCompactCover.mp hQ)
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : (MorphismProperty.RespectsLeft @Flat.{u} @IsOpenImmersion) :=
    IsZariskiLocalAtSource.respectsLeft_isOpenImmersion
  obtain ⟨𝒱, a, hfin, _⟩ := QuasiCompactCover.exists_hom 𝒰
  have hV (i : 𝒱.cover.I₀) : Scheme.Modules.isFiniteLocallyFree (𝒱.cover.X i)
      ((Scheme.Modules.pullback (𝒱.cover.f i)).obj M) := by
    rw [← a.w₀ i]
    exact Scheme.Modules.isFiniteLocallyFree_pullback_comp M (𝒰.f (a.s₀ i)) (a.h₀ i)
      (h _ (hle _ _ (Presieve.ofArrows.mk (a.s₀ i))))
  have : Finite 𝒱.cover.I₀ := hfin
  let _ : Fintype 𝒱.cover.I₀ := Fintype.ofFinite _
  -- The finite refinement can index a scheme coproduct after reindexing by Fin.
  let k := (Fintype.equivFin 𝒱.cover.I₀).symm
  let 𝒲 := 𝒱.cover.reindex k
  have hWfinite : Finite 𝒲.I₀ := inferInstanceAs (Finite (Fin (Fintype.card 𝒱.cover.I₀)))
  obtain ⟨A, φ, e, hflat, hsurj, hφ⟩ :=
    Scheme.Cover.exists_specMap_sigma 𝒲
      (fun _ ↦ inferInstanceAs (IsAffine (Spec _))) hWfinite
  have hσ : Scheme.Modules.isFiniteLocallyFree (∐ 𝒲.X)
      ((Scheme.Modules.pullback (Sigma.desc 𝒲.f)).obj M) := by
    apply (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback (sigmaOpenCover 𝒲.X) _).2
    intro i
    apply (Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff M (Sigma.desc 𝒲.f)
      (Sigma.ι 𝒲.X i)).1
    exact (Scheme.Modules.isFiniteLocallyFree (𝒲.X i)).prop_of_iso
      ((Scheme.Modules.pullbackCongr (Sigma.ι_comp_desc 𝒲.f i)).app M).symm (hV (k i))
  refine isFiniteLocallyFree_of_pullback_specMap φ
    ((flat_and_surjective_SpecMap_iff φ).mp ⟨hflat, hsurj⟩) M ?_
  rw [hφ]
  exact Scheme.Modules.isFiniteLocallyFree_pullback_comp M _ e.hom hσ

/-- A quasi-coherent module is finite locally free if its pullback along every arrow in an
fpqc covering sieve is finite locally free. -/
theorem isFiniteLocallyFree_of_mem_fpqcTopology {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {S : Sieve X}
    (hS : S ∈ Scheme.fpqcTopology X)
    (h : ∀ ⦃Y : Scheme.{u}⦄ (f : Y ⟶ X), S f →
      Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M)) :
    Scheme.Modules.isFiniteLocallyFree X M := by
  have hAffine {Y : Scheme.{u}} (f : Y ⟶ X) (hY : ∃ R : CommRingCat.{u}, Y = Spec R) :
      Scheme.Modules.isFiniteLocallyFree Y ((Scheme.Modules.pullback f).obj M) := by
    obtain ⟨R, rfl⟩ := hY
    refine isFiniteLocallyFree_spec_of_mem_fpqcTopology _ _
      (Scheme.fpqcTopology.pullback_stable f hS) (fun {_} g hg ↦ ?_)
    exact (Scheme.Modules.isFiniteLocallyFree_pullback_comp_iff M f g).1 (h _ hg)
  exact (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback X.affineCover M).2 fun i ↦
    hAffine (X.affineCover.f i) (X.exists_spec_affineCover_X i)

/-- Finite local freeness of a quasi-coherent module can be checked on any fpqc covering
family. -/
theorem isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (M : X.Modules)
    [M.IsQuasicoherent] :
    Scheme.Modules.isFiniteLocallyFree X M ↔
      ∀ i, Scheme.Modules.isFiniteLocallyFree (Y i) ((Scheme.Modules.pullback (f i)).obj M) := by
  refine ⟨fun h i ↦ Scheme.Modules.isFiniteLocallyFree_pullback (f i) h,
    fun h ↦ isFiniteLocallyFree_of_mem_fpqcTopology M hf ?_⟩
  intro Z g hg
  rw [← Sieve.ofArrows.fac hg]
  exact Scheme.Modules.isFiniteLocallyFree_pullback_comp M _ _ (h (Sieve.ofArrows.i hg))

end Local

namespace Descent

/-! ### The pseudofunctor -/

/-- Finite local freeness as a pullback-stable property of quasi-coherent modules. -/
@[expose]
def isFiniteLocallyFree : qcohPseudofunctor.{u}.ObjectProperty where
  prop T := (Scheme.Modules.isFiniteLocallyFree T.as.unop).inverseImage
    (isQuasicoherent.prop T).ι

/-- The fibrewise property is finite local freeness of the underlying module. -/
@[simp]
theorem isFiniteLocallyFree_prop_iff (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (M : qcohPseudofunctor.obj T) :
    isFiniteLocallyFree.prop T M ↔ Scheme.Modules.isFiniteLocallyFree T.as.unop M.obj := Iff.rfl

instance : isFiniteLocallyFree.{u}.IsClosedUnderIsomorphisms where
  isClosedUnderIsomorphisms T :=
    ObjectProperty.instIsClosedUnderIsomorphismsInverseImage
      (P := Scheme.Modules.isFiniteLocallyFree T.as.unop) (isQuasicoherent.prop T).ι

instance : isFiniteLocallyFree.{u}.IsClosedUnderMapObj where
  map_obj {_ _} M hM f := by
    apply (isFiniteLocallyFree_prop_iff _ _).mpr
    have hp := qcohPseudofunctor_map_toFunctor_obj_obj f M
    exact (congrArg (Scheme.Modules.isFiniteLocallyFree _) hp).mpr
      (Scheme.Modules.isFiniteLocallyFree_pullback f.as.unop
        ((isFiniteLocallyFree_prop_iff _ _).mp hM))

/-- The category-valued pseudofunctor of finite locally free modules and all their morphisms.
The fibre type is the full subcategory of finite locally free quasi-coherent modules. -/
@[expose]
noncomputable def vectPseudofunctor : SchPseudofunctor.{u} :=
  isFiniteLocallyFree.fullsubcategory

/-- The fibre consists of the finite locally free quasi-coherent modules. -/
@[simp]
theorem vectPseudofunctor_obj (X : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    vectPseudofunctor.obj X = Cat.of (isFiniteLocallyFree.Obj X) := (rfl)

/-- The pullback functor restricts to the full subcategory of finite locally free modules. -/
theorem vectPseudofunctor_map {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) :
    vectPseudofunctor.map f = (isFiniteLocallyFree.map f).toCatHom := (rfl)

/-- The underlying object of a finite locally free pullback is the quasi-coherent pullback. -/
@[simp]
theorem vectPseudofunctor_map_toFunctor_obj_obj
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y) (M : vectPseudofunctor.obj X) :
    ((vectPseudofunctor.map f).toFunctor.obj M).obj =
      (qcohPseudofunctor.map f).toFunctor.obj M.obj := (rfl)

/-- The underlying morphism of a finite locally free pullback is the quasi-coherent pullback. -/
@[simp]
theorem vectPseudofunctor_map_toFunctor_map_hom
    {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    {M N : vectPseudofunctor.obj X} (φ : M ⟶ N) :
    ((vectPseudofunctor.map f).toFunctor.map φ).hom =
      (qcohPseudofunctor.map f).toFunctor.map φ.hom := (rfl)

/-- The unit of `vectPseudofunctor` has the quasi-coherent unit as its underlying morphism. -/
@[simp]
theorem vectPseudofunctor_mapId_hom_toNatTrans_app_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapId T).hom.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapId T).hom.toNatTrans.app M.obj := (rfl)

/-- The inverse unit of `vectPseudofunctor` has the inverse quasi-coherent unit underneath. -/
@[simp]
theorem vectPseudofunctor_mapId_inv_toNatTrans_app_hom
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (M : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapId T).inv.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapId T).inv.toNatTrans.app M.obj := (rfl)

/-- The composition comparison of `vectPseudofunctor` retains the quasi-coherent comparison. -/
@[simp]
theorem vectPseudofunctor_mapComp_hom_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapComp f g).hom.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapComp f g).hom.toNatTrans.app M.obj := (rfl)

/-- The inverse composition comparison of `vectPseudofunctor` retains the inverse underlying
quasi-coherent comparison. -/
@[simp]
theorem vectPseudofunctor_mapComp_inv_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'')
    (M : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapComp f g).inv.toNatTrans.app M).hom =
      (qcohPseudofunctor.mapComp f g).inv.toNatTrans.app M.obj := (rfl)

/-- The composition comparison of `vectPseudofunctor`, for a given composite `k = f ≫ g`, is that of
`qcohPseudofunctor` on underlying quasi-coherent modules. -/
@[simp]
theorem vectPseudofunctor_mapComp'_hom_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (k : T ⟶ T'')
    (h : f ≫ g = k) (P : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapComp' f g k h).hom.toNatTrans.app P).hom =
      (qcohPseudofunctor.mapComp' f g k h).hom.toNatTrans.app P.obj := by
  subst h
  simp only [Pseudofunctor.mapComp'_eq_mapComp]
  exact vectPseudofunctor_mapComp_hom_toNatTrans_app_hom f g P

/-- The inverse composition comparison of `vectPseudofunctor`, for a given composite `k = f ≫ g`, is
that of `qcohPseudofunctor` on underlying quasi-coherent modules. -/
@[simp]
theorem vectPseudofunctor_mapComp'_inv_toNatTrans_app_hom
    {T T' T'' : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : T ⟶ T') (g : T' ⟶ T'') (k : T ⟶ T'')
    (h : f ≫ g = k) (P : vectPseudofunctor.obj T) :
    ((vectPseudofunctor.mapComp' f g k h).inv.toNatTrans.app P).hom =
      (qcohPseudofunctor.mapComp' f g k h).inv.toNatTrans.app P.obj := by
  subst h
  simp only [Pseudofunctor.mapComp'_eq_mapComp]
  exact vectPseudofunctor_mapComp_inv_toNatTrans_app_hom f g P

/-- The transitions of the canonical descent datum of a finite locally free module are those of the
underlying quasi-coherent module. -/
theorem vectPseudofunctor_toDescentData_obj_hom_hom {ι : Type*} {S Y : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j} {q : Y ⟶ S}
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (P : vectPseudofunctor.obj (.mk (op S))) :
    (((vectPseudofunctor.toDescentData f).obj P).hom q a b ha hb).hom =
      ((qcohPseudofunctor.toDescentData f).obj P.obj).hom q a b ha hb :=
  ((congrArg InducedCategory.Hom.hom
    (Pseudofunctor.DescentData.ofObj_hom (F := vectPseudofunctor) (f := f) P Y q i j a b ha
      hb)).trans
      ((InducedCategory.comp_hom _ _).trans (congrArg₂ (· ≫ ·)
        (vectPseudofunctor_mapComp'_inv_toNatTrans_app_hom ..)
        (vectPseudofunctor_mapComp'_hom_toNatTrans_app_hom ..)))).trans
    (Pseudofunctor.DescentData.ofObj_hom (F := qcohPseudofunctor) (f := f) P.obj Y q i j a b ha
      hb).symm

/-- Morphisms of finite locally free modules from the components of the canonical descent datum of
`P` are compatible with its transition over a square precisely when the underlying morphisms of
modules are compatible with the canonical isomorphism of iterated pullbacks. -/
theorem vectPseudofunctor_toDescentData_obj_hom_comp_iff {ι : Type*} {S Y : Scheme.{u}}
    {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S) {i j : ι} {a : Y ⟶ X i} {b : Y ⟶ X j}
    (sq : CommSq a b (f i) (f j)) (P : vectPseudofunctor.obj (.mk (op S)))
    {L : vectPseudofunctor.obj (.mk (op (X i)))} {M : vectPseudofunctor.obj (.mk (op (X j)))}
    (σ : ((vectPseudofunctor.toDescentData f).obj P).obj i ⟶ L)
    (τ : ((vectPseudofunctor.toDescentData f).obj P).obj j ⟶ M)
    (e : (vectPseudofunctor.map a.op.toLoc).toFunctor.obj L ⟶
      (vectPseudofunctor.map b.op.toLoc).toFunctor.obj M) :
    (vectPseudofunctor.map a.op.toLoc).toFunctor.map σ ≫ e =
      ((vectPseudofunctor.toDescentData f).obj P).hom (a ≫ f i) a b rfl sq.w.symm ≫
        (vectPseudofunctor.map b.op.toLoc).toFunctor.map τ ↔
    (Scheme.Modules.pullback a).map σ.hom.hom ≫ e.hom.hom =
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app P.obj.obj ≫
        (Scheme.Modules.pullback b).map τ.hom.hom := by
  have h := congrArg (· ≫ (qcohPseudofunctor.map b.op.toLoc).toFunctor.map τ.hom)
    (vectPseudofunctor_toDescentData_obj_hom_hom f rfl sq.w.symm P)
  exact Iff.trans ⟨fun h' ↦ (congrArg InducedCategory.Hom.hom h').trans h,
      fun h' ↦ ObjectProperty.hom_ext _ (h'.trans h.symm)⟩
    (qcohPseudofunctor_toDescentData_obj_hom_comp_iff f sq P.obj σ.hom τ.hom e.hom)

/-! ### Comparison with `FiniteLocallyFreeSheaf` -/

/-- The category of finite locally free quasi-coherent modules is the category of finite
locally free sheaves. The equivalence forgets the redundant quasi-coherence condition. -/
-- Both directions' morphism equations use the equivalence's object maps in their types.
@[expose]
noncomputable def vectPseudofunctorEquiv (X : Scheme.{u}) :
    vectPseudofunctor.obj (.mk (op X)) ≌ FiniteLocallyFreeSheaf X :=
  (ObjectProperty.iteratedFullSubcategoryEquivalence
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf)
    (Scheme.Modules.isFiniteLocallyFree X)).trans
      (ObjectProperty.fullSubcategoryCongr
        (inf_eq_right.mpr fun E hE ↦
          Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E hE))

/-- The fibre comparison retains the underlying module. -/
@[simp]
theorem vectPseudofunctorEquiv_functor_obj_obj
    (X : Scheme.{u}) (M : vectPseudofunctor.obj (.mk (op X))) :
    ((vectPseudofunctorEquiv X).functor.obj M).obj = M.obj.obj := (rfl)

/-- The inverse fibre comparison views the finite locally free sheaf as a quasi-coherent
module. -/
@[simp]
theorem vectPseudofunctorEquiv_inverse_obj_obj (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((vectPseudofunctorEquiv X).inverse.obj E).obj =
      (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E := (rfl)

/-- The fibre comparison retains the underlying morphism. -/
@[simp]
theorem vectPseudofunctorEquiv_functor_map_hom (X : Scheme.{u})
    {M N : vectPseudofunctor.obj (.mk (op X))} (φ : M ⟶ N) :
    ((vectPseudofunctorEquiv X).functor.map φ).hom = φ.hom.hom := (rfl)

/-- The inverse fibre comparison views a morphism of finite locally free sheaves as
quasi-coherent. -/
@[simp]
theorem vectPseudofunctorEquiv_inverse_map_hom (X : Scheme.{u})
    {E F : FiniteLocallyFreeSheaf X} (φ : E ⟶ F) :
    ((vectPseudofunctorEquiv X).inverse.map φ).hom =
      (FiniteLocallyFreeSheaf.toQuasicoherent X).map φ := (rfl)

/-- Both ways of pulling back a finite locally free quasi-coherent module along `f` have the
same underlying module. -/
theorem vectPseudofunctorEquiv_pullback_obj_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : vectPseudofunctor.obj (.mk (op Y))) :
    ((vectPseudofunctorEquiv X).functor.obj
        ((vectPseudofunctor.map f.op.toLoc).toFunctor.obj M)).obj =
      ((FiniteLocallyFreeSheaf.pullback f).obj ((vectPseudofunctorEquiv Y).functor.obj M)).obj :=
  (FiniteLocallyFreeSheaf.pullback_obj_obj f ((vectPseudofunctorEquiv Y).functor.obj M)).symm

/-- Restricting `vectPseudofunctor` along `f` agrees with pullback of finite locally free
sheaves under the fibre equivalences. -/
noncomputable def vectPseudofunctorEquivPullbackIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (vectPseudofunctor.map f.op.toLoc).toFunctor ⋙ (vectPseudofunctorEquiv X).functor ≅
      (vectPseudofunctorEquiv Y).functor ⋙ FiniteLocallyFreeSheaf.pullback f :=
  NatIso.ofComponents
    (fun M ↦ ObjectProperty.isoMk _ (eqToIso (vectPseudofunctorEquiv_pullback_obj_obj f M)))
    fun {M N} φ ↦ by
      apply ObjectProperty.hom_ext
      simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
        ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, eqToIso.hom,
        FiniteLocallyFreeSheaf.pullback_map_hom, vectPseudofunctorEquiv_functor_map_hom,
        vectPseudofunctor_map_toFunctor_map_hom, eqToHom_trans_assoc]
      -- The first transport on the right is along a definitional equality, and the quasi-coherent
      -- pullback of a morphism has the module pullback as its underlying morphism.
      exact (Category.id_comp _).symm

/-- On underlying modules the pullback comparison is the identification of the two
pullbacks. -/
@[simp]
theorem vectPseudofunctorEquivPullbackIso_hom_app_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : vectPseudofunctor.obj (.mk (op Y))) :
    ((vectPseudofunctorEquivPullbackIso f).hom.app M).hom =
      eqToHom (vectPseudofunctorEquiv_pullback_obj_obj f M) := (rfl)

/-- On underlying modules the inverse pullback comparison is the identification of the two
pullbacks. -/
@[simp]
theorem vectPseudofunctorEquivPullbackIso_inv_app_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : vectPseudofunctor.obj (.mk (op Y))) :
    ((vectPseudofunctorEquivPullbackIso f).inv.app M).hom =
      eqToHom (vectPseudofunctorEquiv_pullback_obj_obj f M).symm := (rfl)

/-- Restriction of `vectPseudofunctor` along `f` identifies two morphisms if and only if pullback of
finite locally free sheaves along `f` identifies the corresponding morphisms of sheaves. -/
theorem vectPseudofunctor_map_toFunctor_map_eq_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M N : vectPseudofunctor.obj (.mk (op Y))} {φ ψ : M ⟶ N} :
    (vectPseudofunctor.map f.op.toLoc).toFunctor.map φ =
        (vectPseudofunctor.map f.op.toLoc).toFunctor.map ψ ↔
      (FiniteLocallyFreeSheaf.pullback f).map ((vectPseudofunctorEquiv Y).functor.map φ) =
        (FiniteLocallyFreeSheaf.pullback f).map ((vectPseudofunctorEquiv Y).functor.map ψ) :=
  (vectPseudofunctorEquiv X).functor.map_injective.eq_iff.symm.trans
    (Functor.map_eq_map_iff_of_iso (vectPseudofunctorEquivPullbackIso f))

/-! ### Descent -/

private noncomputable def finiteLocallyFreeInclusionFullyFaithful (U : Scheme.{u}) :
    ((Pseudofunctor.ObjectProperty.ι isFiniteLocallyFree).app
      (.mk (op U))).toFunctor.FullyFaithful :=
  (isFiniteLocallyFree.prop (.mk (op U))).fullyFaithfulι

/-- The pseudofunctor of finite locally free modules is an fpqc stack. -/
instance vectPseudofunctor_isStack_fpqcTopology :
    vectPseudofunctor.{u}.IsStack Scheme.fpqcTopology :=
  .of_isStackFor fun _ R hR ↦
    isFiniteLocallyFree.isStackFor_fullsubcategory (qcohPseudofunctor.isStackFor' R hR)
      fun M hM ↦ by
        have : M.obj.IsQuasicoherent := M.property
        refine (isFiniteLocallyFree_prop_iff _ _).2
          ((isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology
            (fun f : R.arrows.category ↦ f.obj.hom)
            (by simpa only [Sieve.ofArrows_category', Sieve.generate_sieve] using hR) M.obj).2
              fun f ↦ ?_)
        exact (congrArg (Scheme.Modules.isFiniteLocallyFree f.obj.left)
          (qcohPseudofunctor_map_toFunctor_obj_obj f.obj.hom.op.toLoc M)).mp
            ((isFiniteLocallyFree_prop_iff _ _).1 (hM _ f.property))

/-- The pseudofunctor of finite locally free modules is an fppf stack. -/
instance vectPseudofunctor_isStack_fppfTopology :
    vectPseudofunctor.{u}.IsStack Scheme.fppfTopology :=
  Pseudofunctor.IsStack.of_le Scheme.fppfTopology_le_fpqcTopology

/-- The pseudofunctor of finite locally free modules is a Zariski stack. -/
instance vectPseudofunctor_isStack_zariskiTopology :
    vectPseudofunctor.{u}.IsStack Scheme.zariskiTopology :=
  Pseudofunctor.IsStack.of_le Scheme.zariskiTopology_le_fpqcTopology

/-- Quasi-coherent descent data with finite locally free components over an fpqc covering
family come from a finite locally free sheaf, compatibly with all transition maps. -/
theorem exists_finiteLocallyFreeSheaf_nonempty_iso_of_mem_fpqcTopology {ι : Type v}
    {X : Scheme.{u}} {Y : ι → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : Sieve.ofArrows Y f ∈ Scheme.fpqcTopology X) (D : qcohPseudofunctor.DescentData f)
    (hD : ∀ i, Scheme.Modules.isFiniteLocallyFree (Y i) (D.obj i).obj) :
    ∃ E : FiniteLocallyFreeSheaf X,
      Nonempty ((qcohPseudofunctor.toDescentData f).obj
        ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) ≅ D) := by
  let η := Pseudofunctor.ObjectProperty.ι isFiniteLocallyFree.{u}
  let M (i : ι) : vectPseudofunctor.obj (.mk (op (Y i))) :=
    ⟨D.obj i, (isFiniteLocallyFree_prop_iff _ _).mpr (hD i)⟩
  let e (i : ι) : (η.app (.mk (op (Y i)))).toFunctor.obj (M i) ≅ D.obj i := Iso.refl _
  have : (isFiniteLocallyFree.fullsubcategory.toDescentData f).IsEquivalence :=
    vectPseudofunctor.isEquivalence_toDescentData f hf
  have hImage :
      ((η.app (.mk (op X))).toFunctor ⋙ qcohPseudofunctor.toDescentData f).essImage D := by
    rw [← Functor.essImage_eq_of_natIso (η.toDescentDataCompMapDescentDataIso f),
      Functor.essImage_comp_of_essSurj]
    exact ⟨η.liftDescentData f finiteLocallyFreeInclusionFullyFaithful D e,
      ⟨η.mapDescentDataLiftDescentDataIso f finiteLocallyFreeInclusionFullyFaithful D e⟩⟩
  obtain ⟨E, ⟨eE⟩⟩ := hImage
  refine ⟨⟨E.obj.obj, (isFiniteLocallyFree_prop_iff _ _).mp E.property⟩, ⟨?_⟩⟩
  -- Forgetting the local-freeness proof retains the same quasi-coherent module as the inclusion.
  exact eE

end Descent

end TauCeti.AlgebraicGeometry
