/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.WithTerminal.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Coslice

/-!
# Strict sections of the elements of a simplicial copresheaf

Let `M` be a simplicial copresheaf on `C` and `T : L ⥤ C` an ordinary functor. A compatible family
of vertices of the simplicial sets `M (T l)` defines a map from the nerve of `L` to the elements of
`M` over the simplicial nerve of `C`. For `M = Hom(X, -)`, such a family is a cone on `T` with cone
point `X`, and we obtain strict lifts of strict diagrams along the projection of the elements of
`Hom(X, -)`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.CompatibleVertices.toElements`: the map from the nerve of
  `L` to the elements of `M`.
-/

public section

open CategoryTheory EnrichedCategory Simplicial Opposite Limits MonoidalCategory

universe w v u

namespace CategoryTheory

open SSet SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Precomposition with `f` on the vertices of a mapping simplicial set. -/
lemma eHomEquiv_comp_eHomWhiskerRight {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
    Category.assoc]

lemma nerveMap_comp_nerveToSimplicialNerve {L L' : Type (max u v)} [SmallCategory L]
    [SmallCategory L'] (G : L' ⥤ L) (T : L ⥤ C) :
    nerveMap G ≫ nerveToSimplicialNerve T = nerveToSimplicialNerve (G ⋙ T) :=
  rfl

/-- The ordinary functor underlying a simplicial functor. -/
noncomputable abbrev underlyingFunctor {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) : C ⥤ D :=
  ForgetEnrichment.equivInverse SSet C ⋙ F.forget ⋙ ForgetEnrichment.equivFunctor SSet D

lemma eHomEquiv_underlyingFunctor_map {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) {X Y : C} (f : X ⟶ Y) :
    eHomEquiv SSet ((underlyingFunctor F).map f) = eHomEquiv SSet f ≫ F.map X Y :=
  Equiv.apply_symm_apply _ _

lemma nerveToSimplicialNerve_app_mk₁ {L : Type (max u v)} [SmallCategory L] (T : L ⥤ C) {a b : L}
    (f : a ⟶ b) : (nerveToSimplicialNerve T).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (edgeMk (T.map f)).edge := by
  refine .trans ?_ ((edgeMk_edge _).trans (fromNerve_app_apply _ _ _)).symm
  have h : ComposableArrows.mk₁ f ⋙ T = ComposableArrows.mk₁ (T.map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (fun F ↦ SimplicialThickening.ofFunctor (verticesDown.{v} 1 ⋙ F)) h

lemma nerveToSimplicialNerve_app_vertex {L : Type (max u v)} [SmallCategory L] (T : L ⥤ C)
    (a : L) : (nerveToSimplicialNerve T).app (op ⦋0⦌) (nerveEquiv.symm a) =
      (vertexEquiv C).symm (T.obj a) := by
  rw [Equiv.eq_symm_apply, vertexEquiv_apply]
  rfl

lemma nerveToSimplicialNerve_comp_simplicialNerveMap {D : Type u} [Category.{v} D]
    [SimplicialCategory D] {L : Type (max u v)} [SmallCategory L] (T : L ⥤ C)
    (F : EnrichedFunctor SSet.{v} C D) :
    nerveToSimplicialNerve T ≫ simplicialNerveMap F =
      nerveToSimplicialNerve (T ⋙ underlyingFunctor F) := by
  ext n σ
  exact (simplicialNerveMap_app F n _).trans (SimplicialThickening.ofFunctor_comp _ F)

namespace SimplicialCopresheaf

variable {M N : SimplicialCopresheaf C} {L : Type (max u v)} [SmallCategory L] (T : L ⥤ C)

private lemma coneHom_comp {X Y : C} (x : 𝟙_ SSet.{v} ⟶ M.obj X) (f : X ⟶ Y) :
    coneHom x ≫ (underlyingFunctor M.collageι).map f = coneHom (x ≫ M.toFunctor.map f) := by
  apply (eHomEquiv SSet).injective
  refine (eHomEquiv_comp _ _ _).trans (.trans ?_ (eHomEquiv_coneHom _).symm)
  have h : eHomEquiv SSet ((underlyingFunctor M.collageι).map f) = eHomEquiv SSet f :=
    (Equiv.apply_symm_apply _ _).trans (Category.comp_id _)
  refine (congrArg₂ (fun (a : 𝟙_ SSet.{v} ⟶ M.obj X) (b : 𝟙_ SSet.{v} ⟶ (X ⟶[SSet] Y)) ↦
    (λ_ (𝟙_ SSet.{v})).inv ≫ (a ⊗ₘ b) ≫ M.act X Y) (eHomEquiv_coneHom x) h).trans ?_
  ext n y
  rfl

/-- A compatible family of vertices of the simplicial sets `M (T l)`. -/
@[ext]
structure CompatibleVertices (M : SimplicialCopresheaf C) where
  /-- The vertices. -/
  app (l : L) : 𝟙_ SSet.{v} ⟶ M.obj (T.obj l)
  comp_map {l l' : L} (f : l ⟶ l') : app l ≫ M.toFunctor.map (T.map f) = app l'

namespace CompatibleVertices

variable {T}

/-- The image of a compatible family under a morphism of copresheaves. -/
@[expose, simps]
def postcomp (m : CompatibleVertices T M) (φ : Hom M N) : CompatibleVertices T N where
  app l := m.app l ≫ φ.app (T.obj l)
  comp_map {l l'} f := by
    refine (Category.assoc _ _ _).trans (.trans (congrArg (m.app l ≫ ·) ?_)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.app (T.obj l')) (m.comp_map f))))
    ext n x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _ _) n)
      ((x, (eHomEquiv SSet (T.map f)).app n PUnit.unit) :
        (M.obj (T.obj l) ⊗ (T.obj l ⟶[SSet] T.obj l') : SSet.{v}).obj n)).symm

/-- The restriction of a compatible family along a functor. -/
@[expose, simps]
def restrict (m : CompatibleVertices T M) {L' : Type (max u v)} [SmallCategory L'] (G : L' ⥤ L) :
    CompatibleVertices (G ⋙ T) M where
  app l := m.app (G.obj l)
  comp_map f := m.comp_map (G.map f)

/-- The functor to the collage given by a compatible family. -/
private noncomputable def toCollage (m : CompatibleVertices T M) : WithInitial L ⥤ Collage M :=
  WithInitial.lift (Z := Collage.conePt M) (T ⋙ underlyingFunctor M.collageι)
    (fun l ↦ coneHom (m.app l)) fun _ _ f ↦
      (coneHom_comp _ _).trans (congrArg coneHom (m.comp_map f))

private lemma functor_ext {D : Type*} [Category* D] {A : Type*} [Category* A]
    {F G : WithInitial A ⥤ D} (h : WithInitial.incl ⋙ F = WithInitial.incl ⋙ G)
    (h₀ : F.obj .star = G.obj .star)
    (h' : ∀ a : A, F.map (WithInitial.homTo a) ≫ eqToHom (Functor.congr_obj h a) =
      eqToHom h₀ ≫ G.map (WithInitial.homTo a)) : F = G := by
  refine Functor.ext (fun x ↦ ?_) fun x y f ↦ ?_
  · cases x with
    | of a => exact Functor.congr_obj h a
    | star => exact h₀
  · cases x with
    | of a =>
      cases y with
      | of b => exact Functor.congr_hom h (WithInitial.down f)
      | star => exact (WithInitial.false_of_to_star f).elim
    | star =>
      cases y with
      | of b =>
        obtain rfl : f = WithInitial.homTo b := Subsingleton.elim _ _
        rw [← reassoc_of% h' b]
        simp
      | star =>
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp

section cone

variable (A : Type w) [SmallCategory A]

/-- The functor from `A` to the objects of `WithInitial A` under the initial object. -/
private def toUnder : A ⥤ Under (WithInitial.star : WithInitial A) where
  obj l := Under.mk (WithInitial.homTo l)
  map f := Under.homMk (WithInitial.incl.map f) (Subsingleton.elim _ _)

/-- The initial object of `WithInitial A`, as a vertex of its nerve. -/
private abbrev starVertex : Δ[0] ⟶ nerve (WithInitial A) :=
  const (nerveEquiv.symm WithInitial.star)

/-- The nerve of `A` consists of cones in the nerve of `WithInitial A`. -/
private noncomputable def toCosliceStar : nerve A ⟶ coslice (starVertex A) :=
  nerveMap (toUnder A) ≫ (nerve.cosliceIso _).hom

private lemma toCosliceStar_π :
    toCosliceStar A ≫ coslice.π _ = nerveMap WithInitial.incl := by
  rw [toCosliceStar, Category.assoc, nerve.cosliceIso_hom_comp_π]
  rfl

private instance : Mono (coslice.π (starVertex A)) := by
  have : Mono (nerveMap (Under.forget (WithInitial.star : WithInitial A))) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro F G h
    let F' : ComposableArrows (Under (WithInitial.star : WithInitial A)) n.unop.len := F
    let G' : ComposableArrows (Under (WithInitial.star : WithInitial A)) n.unop.len := G
    have h' : F' ⋙ Under.forget _ = G' ⋙ Under.forget _ := h
    have ho {X Y : Under (WithInitial.star : WithInitial A)} (hXY : X.right = Y.right) :
        X = Y := by
      obtain ⟨⟨⟨⟩⟩, a, f⟩ := X
      obtain ⟨⟨⟨⟩⟩, b, g⟩ := Y
      obtain rfl : a = b := hXY
      exact congrArg Under.mk
        ((inferInstance : Subsingleton (WithInitial.star ⟶ a)).elim f g)
    refine Functor.ext (F := F') (G := G') (fun i ↦ ho (Functor.congr_obj h' i))
      fun i j f ↦ ?_
    have he {X Y : Under (WithInitial.star : WithInitial A)} (hXY : X = Y) :
        (eqToHom hXY).right = eqToHom (congrArg (·.right) hXY) := by
      subst hXY
      rfl
    ext
    refine (Functor.congr_hom h' f).trans ?_
    rw [Under.comp_right, Under.comp_right, he, he]
    rfl
  rw [← nerve.cosliceIso_hom_comp_π] at this
  exact (mono_comp_iff_of_isIso (nerve.cosliceIso _).hom _).1 this

variable {A}

private lemma nerveMap_comp_toCosliceStar {A' : Type w} [SmallCategory A'] (G : A' ⥤ A) :
    nerveMap G ≫ toCosliceStar A = toCosliceStar A' ≫
      coslice.map (𝟙 _) (nerveMap (WithInitial.map G)) (by
        rw [Category.id_comp]
        exact const_comp _ _) := by
  rw [← cancel_mono (coslice.π _), Category.assoc, Category.assoc, coslice.map_π, toCosliceStar_π,
    ← Category.assoc, toCosliceStar_π]
  rfl

end cone

private lemma starVertex_comp (m : CompatibleVertices T M) :
    𝟙 _ ≫ starVertex L ≫ nerveToSimplicialNerve m.toCollage = M.coneMap := by
  rw [Category.id_comp, M.coneMap_eq, SSet.yonedaEquiv_symm_zero]
  exact (const_comp _ _).trans (congrArg const (nerveToSimplicialNerve_app_vertex _ _))

private lemma incl_comp_toCollage (m : CompatibleVertices T M) :
    WithInitial.incl ⋙ m.toCollage = T ⋙ underlyingFunctor M.collageι :=
  rfl

private lemma toCollage_map_homTo (m : CompatibleVertices T M) (a : L) :
    m.toCollage.map (WithInitial.homTo a) = coneHom (m.app a) :=
  rfl

private lemma toCollage_restrict (m : CompatibleVertices T M) {L' : Type (max u v)}
    [SmallCategory L'] (G : L' ⥤ L) :
    (m.restrict G).toCollage = WithInitial.map G ⋙ m.toCollage :=
  functor_ext rfl rfl fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

private lemma coneHom_postcomp {X : C} (x : 𝟙_ SSet.{v} ⟶ M.obj X) (φ : Hom M N) :
    (underlyingFunctor φ.collageMap).map (coneHom x) = coneHom (x ≫ φ.app X) := by
  apply (eHomEquiv SSet).injective
  refine (eHomEquiv_underlyingFunctor_map φ.collageMap _).trans ?_
  exact (congrArg (· ≫ φ.app X) (eHomEquiv_coneHom x)).trans (eHomEquiv_coneHom _).symm

private lemma underlyingFunctor_collageι_map (φ : Hom M N) {X Y : C} (f : X ⟶ Y) :
    (underlyingFunctor φ.collageMap).map ((underlyingFunctor M.collageι).map f) =
      (underlyingFunctor N.collageι).map f := by
  apply (eHomEquiv SSet).injective
  refine (eHomEquiv_underlyingFunctor_map φ.collageMap _).trans (.trans (congrArg
    (· ≫ 𝟙 _) (eHomEquiv_underlyingFunctor_map M.collageι f)) ?_)
  exact (Category.comp_id _).trans (eHomEquiv_underlyingFunctor_map N.collageι f).symm

private lemma toCollage_comp (m : CompatibleVertices T M) (φ : Hom M N) :
    m.toCollage ⋙ underlyingFunctor φ.collageMap = (m.postcomp φ).toCollage := by
  refine functor_ext (Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_) rfl fun a ↦ ?_
  · exact (underlyingFunctor_collageι_map φ (T.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.comp_id _).trans (coneHom_postcomp (m.app a) φ)).trans
      (Category.id_comp _).symm

/-- **The map from the nerve of `L` to the elements of `M`** given by a compatible family of
vertices. -/
noncomputable def toElements (m : CompatibleVertices T M) : nerve L ⟶ M.elements :=
  M.isPullback_elements.lift (toCosliceStar L ≫ coslice.map (𝟙 _)
    (nerveToSimplicialNerve m.toCollage) m.starVertex_comp) (nerveToSimplicialNerve T) (by
      rw [Category.assoc, coslice.map_π, ← Category.assoc, toCosliceStar_π,
        nerveToSimplicialNerve_comp_simplicialNerveMap]
      rfl)

@[reassoc (attr := simp)]
lemma toElements_π (m : CompatibleVertices T M) :
    m.toElements ≫ M.elementsπ = nerveToSimplicialNerve T :=
  M.isPullback_elements.lift_snd _ _ _

private lemma toElements_ι (m : CompatibleVertices T M) :
    m.toElements ≫ M.elementsι = toCosliceStar L ≫ coslice.map (𝟙 _)
      (nerveToSimplicialNerve m.toCollage) m.starVertex_comp :=
  M.isPullback_elements.lift_fst _ _ _

@[reassoc]
lemma nerveMap_comp_toElements (m : CompatibleVertices T M) {L' : Type (max u v)}
    [SmallCategory L'] (G : L' ⥤ L) : nerveMap G ≫ m.toElements = (m.restrict G).toElements := by
  refine M.isPullback_elements.hom_ext ?_ ?_
  · rw [Category.assoc, toElements_ι, toElements_ι, ← Category.assoc, nerveMap_comp_toCosliceStar,
      Category.assoc, coslice.map_comp]
    refine congrArg (toCosliceStar L' ≫ ·) (coslice.map_eq_map (Category.id_comp _)
      ((nerveMap_comp_nerveToSimplicialNerve _ _).trans
        (congrArg nerveToSimplicialNerve (toCollage_restrict m G).symm)) _ _)
  · rw [Category.assoc, toElements_π, toElements_π]
    rfl

@[reassoc]
lemma toElements_comp_elementsMap (m : CompatibleVertices T M) (φ : Hom M N) :
    m.toElements ≫ φ.elementsMap = (m.postcomp φ).toElements := by
  refine N.isPullback_elements.hom_ext ?_ ?_
  · rw [Category.assoc, Hom.elementsMap_ι, ← Category.assoc, toElements_ι, toElements_ι]
    refine coslice.hom_ext ?_
    rw [Hom.homEquiv_comp_cosliceMap, coslice.homEquiv_comp_map_id_coe,
      coslice.homEquiv_comp_map_id_coe, Category.assoc,
      nerveToSimplicialNerve_comp_simplicialNerveMap, toCollage_comp]
  · rw [Category.assoc, Hom.elementsMap_π, toElements_π, toElements_π]

/-- The vertices of `toElements`. -/
lemma toElements_app_vertex (m : CompatibleVertices T M) (l : L) :
    m.toElements.app (op ⦋0⦌) (nerveEquiv.symm l) = elementsVertex (coneHom (m.app l)) := by
  let l' : (nerve L).obj (op ⦋0⦌) := nerveEquiv.symm l
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv_symm_comp l' _).symm.trans (elements_hom_ext ?_ ?_)
  · rw [homEquiv_elementsVertex, Category.assoc, toElements_ι, ← Category.assoc,
      coslice.homEquiv_comp_map_id_coe, coslice.homEquiv_comp_coe]
    have h := (coslice.objEquiv_app_coe (toCosliceStar L) l').symm.trans
      (nerve.objEquiv_cosliceIso_hom_app_nerveEquiv_symm_coe _
        (Under.mk (WithInitial.homTo l)))
    refine (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (_ ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg SSet.yonedaEquiv.symm ((nerveToSimplicialNerve_app_mk₁ _ _).trans
        (congrArg (fun f ↦ (edgeMk f).edge) (toCollage_map_homTo m l)))))
  · rw [Category.assoc, toElements_π]
    refine (SSet.yonedaEquiv_symm_comp l' _).trans (.trans (congrArg SSet.yonedaEquiv.symm ?_)
      (SSet.yonedaEquiv_symm_comp _ _).symm)
    exact (nerveToSimplicialNerve_app_vertex T l).trans (elementsπ_app_elementsVertex _).symm

/-- For an object `X = T a` given by an initial object `a`, the morphisms `X ⟶ T l` form a
compatible family of vertices of `Hom(X, T l)`. -/
@[expose, simps]
noncomputable def ofIsInitial {a : L} (ha : IsInitial a) (T : L ⥤ C) :
    CompatibleVertices T (corepresentable (T.obj a)) where
  app l := eHomEquiv SSet (T.map (ha.to l))
  comp_map {l l'} f := by
    refine .trans ?_ (congrArg (eHomEquiv SSet) ((T.map_comp _ _).symm.trans
      (congrArg T.map (ha.hom_ext (ha.to l ≫ f) (ha.to l')))))
    refine .trans ?_ (eHomEquiv_comp SSet _ _).symm
    ext n y
    rfl

end CompatibleVertices

end SimplicialCopresheaf

end CategoryTheory
