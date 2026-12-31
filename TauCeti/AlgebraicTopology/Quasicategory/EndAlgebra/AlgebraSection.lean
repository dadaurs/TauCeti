/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.CompactConverse.FullInclusion
public import TauCeti.AlgebraicTopology.Quasicategory.SectionCategory

/-!
# Functors to commutative algebras as sections

Let `V` be a strict symmetric monoidal quasicategory `C^⊗`, and let `T` be a category. Functors
`N(T) ⟶ CAlg(C)` are sections over `Fin_* × T` of the unstraightening of the constant family with
value `V` on `T`. We show that this identification is fully faithful on homotopy categories:
homotopy classes of transformations between functors to `CAlg(C)` are the same as morphisms between
the corresponding sections. It is compatible with restriction along functors.

## Main definitions and results

* `SSet.isFullyFaithful_of_exists_lift`: a criterion for a monomorphism to be fully faithful.
* `SSet.commAlgebras.sectionMap`: the comparison map, which is fully faithful.
* `SSet.commAlgebras.toSection`, `SSet.commAlgebras.sectionHom`: the section of a functor to
  `CAlg(C)`, and the morphism of sections of a homotopy.
* `SSet.commAlgebras.sectionHom_eq_iff`, `SSet.commAlgebras.sectionHom_surjective`: morphisms of
  sections are homotopy classes of homotopies.
* `SSet.commAlgebras.arrow_restrict_sectionHom`: compatibility with restriction.

## References

* J. Lurie, *Higher Algebra*, §2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  TauCeti SSet.InfinityOperad Functor.weightedNerve

namespace SSet

open HomotopyCategory

/-- A monomorphism `Θ : A ⟶ B` is fully faithful if a map to `B` factors through `Θ` as soon as all
its vertices do. -/
lemma isFullyFaithful_of_exists_lift {A B : SSet.{u}} (Θ : A ⟶ B) [Mono Θ]
    (h : ∀ {W : SSet.{u}} (g : W ⟶ B), (∀ w : W _⦋0⦌, ∃ a, Θ.app _ a = g.app _ w) →
      ∃ f, f ≫ Θ = g) : IsFullyFaithful Θ := by
  let P : B _⦋0⦌ → Prop := fun b ↦ ∃ a, Θ.app _ a = b
  let Θ' : A ⟶ B.fullEnhancedSubcategory P := Subcomplex.lift Θ
    ((range_le_fullEnhancedSubcategory_iff P Θ).2 fun a ↦ ⟨a, rfl⟩)
  have hΘ' : Θ' ≫ (B.fullEnhancedSubcategory P).ι = Θ := Subcomplex.lift_ι _ _
  obtain ⟨f, hf⟩ := h (B.fullEnhancedSubcategory P).ι
    ((range_le_fullEnhancedSubcategory_iff P _).1 (Subfunctor.range_ι _).le)
  have : IsIso Θ' := ⟨f, (cancel_mono Θ).1 (by rw [Category.assoc, hf, hΘ', Category.id_comp]),
    (cancel_mono (B.fullEnhancedSubcategory P).ι).1
      (by rw [Category.assoc, hΘ', hf, Category.id_comp])⟩
  rw [← hΘ']
  infer_instance

namespace commAlgebras

variable {T : Type u} [SmallCategory T] {V : FinPointed.{u} ⥤ SSet.{u}}

/-- The map `N(Fin_* × T) × W ⟶ C^⊗` which corresponds to a family of functors from `N(T)` to
`CAlg(C)`. -/
private noncomputable def toFamily {W : SSet.{u}}
    (φ : W ⟶ (ihom (nerve T)).obj (commAlgebras (π V))) :
    nerve (FinPointed.{u} × T) ⊗ W ⟶ V.weightedNerve :=
  (nerve.prodIso _ _).hom ▷ W ≫ (α_ _ _ _).hom ≫
    (ihomOver.homEquiv (uncurry φ ≫ (commAlgebras (π V)).ι)).val

private lemma toFamily_π {W : SSet.{u}} (φ : W ⟶ (ihom (nerve T)).obj (commAlgebras (π V))) :
    toFamily φ ≫ π V = fst _ _ ≫ nerveMap (CategoryTheory.Prod.fst _ _) := by
  rw [toFamily, Category.assoc, Category.assoc, (ihomOver.homEquiv _).property, Category.comp_id,
    associator_hom_fst, whiskerRight_fst_assoc, nerve.prodIso_hom_fst]

private lemma whiskerLeft_toFamily {W W' : SSet.{u}} (h : W' ⟶ W)
    (φ : W ⟶ (ihom (nerve T)).obj (commAlgebras (π V))) :
    toFamily (h ≫ φ) = _ ◁ h ≫ toFamily φ := by
  rw [toFamily, toFamily, uncurry_natural_left, Category.assoc, ihomOver.homEquiv_comp_coe,
    whisker_exchange_assoc]
  simp

variable (T V) in
/-- The comparison of functors from `N(T)` to `CAlg(C)` with sections. -/
noncomputable def sectionMap : (ihom (nerve T)).obj (commAlgebras (π V)) ⟶
    ihomOver (π (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V)) (𝟙 _) :=
  ihomOver.homEquiv.symm ⟨(isPullback_baseChange V _).lift (toFamily (𝟙 _)) (fst _ _)
    (toFamily_π _), by rw [IsPullback.lift_snd, Category.comp_id]⟩

private lemma homEquiv_comp_sectionMap {W : SSet.{u}}
    (φ : W ⟶ (ihom (nerve T)).obj (commAlgebras (π V))) :
    (ihomOver.homEquiv (φ ≫ sectionMap T V)).val ≫ baseChange V _ = toFamily φ := by
  rw [ihomOver.homEquiv_comp_coe, sectionMap, Equiv.apply_symm_apply, Category.assoc,
    IsPullback.lift_fst, ← whiskerLeft_toFamily, Category.comp_id]

private lemma toFamily_injective {W : SSet.{u}} :
    Function.Injective (toFamily (T := T) (V := V) (W := W)) := by
  intro φ φ' h
  rw [toFamily, toFamily, cancel_epi, cancel_epi] at h
  exact uncurry_injective ((cancel_mono _).1 (ihomOver.homEquiv.injective (Subtype.ext h)))

instance : Mono (sectionMap T V) where
  right_cancellation φ φ' h := toFamily_injective (by
    rw [← homEquiv_comp_sectionMap, ← homEquiv_comp_sectionMap, h])

/-- **Functors to commutative algebras are sections.** -/
instance isFullyFaithful_sectionMap : IsFullyFaithful (sectionMap T V) := by
  refine isFullyFaithful_of_exists_lift _ fun {W} g hg ↦ ?_
  let G : nerve FinPointed.{u} ⊗ (nerve T ⊗ W) ⟶ V.weightedNerve := (α_ _ _ _).inv ≫
    (nerve.prodIso _ _).inv ▷ W ≫ (ihomOver.homEquiv g).val ≫ baseChange V _
  have hG : G ≫ π V = fst _ _ ≫ 𝟙 _ := by
    simp only [G, Category.assoc, baseChange_π]
    rw [reassoc_of% (ihomOver.homEquiv g).property, whiskerRight_fst_assoc,
      ← nerve.prodIso_hom_fst, Iso.inv_hom_id_assoc, associator_inv_fst_fst, Category.comp_id]
  let F : nerve T ⊗ W ⟶ ihomOver (π V) (𝟙 _) := ihomOver.homEquiv.symm ⟨G, hG⟩
  have hF : Subcomplex.range F ≤ commAlgebras (π V) := by
    rw [commAlgebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
    rintro ⟨t, w⟩
    obtain ⟨a, ha⟩ := hg w
    have h : nerve T ◁ const w ≫ F =
        uncurry (const a : Δ[0] ⟶ _) ≫ (commAlgebras (π V)).ι := by
      have hw : const w ≫ g = (const a : Δ[0] ⟶ _) ≫ sectionMap T V := by
        rw [const_comp, const_comp, ha]
      refine ihomOver.homEquiv.injective (Subtype.ext ?_)
      have h₁ := homEquiv_comp_sectionMap (T := T) (V := V) (const a : Δ[0] ⟶ _)
      rw [← hw, ihomOver.homEquiv_comp_coe, toFamily, Category.assoc] at h₁
      rw [ihomOver.homEquiv_comp_coe, Equiv.apply_symm_apply]
      simp only [G]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, h₁]
      simp
    have h₂ : F.app _ (t, w) = (commAlgebras (π V)).ι.app _
        ((uncurry (const a : Δ[0] ⟶ _)).app _ (t, stdSimplex.obj₀Equiv.symm 0)) := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← h, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
      exact congrArg (F.app _) (congrArg (Prod.mk t) (by simp :
        w = (const w : Δ[0] ⟶ W).app _ (stdSimplex.obj₀Equiv.symm 0)))
    have h₃ := (((uncurry (const a : Δ[0] ⟶ _)).app _ (t, stdSimplex.obj₀Equiv.symm 0) :
      (commAlgebras (π V) : SSet) _⦋0⦌)).property
    rw [h₂]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
      ((congrArg (fun A : (coherentSections (π V) : SSet).Subcomplex ↦ _ ∈ A.obj (op ⦋0⦌))
        (commAlgebras_eq_fullEnhancedSubcategory (π V))).mp h₃)
  refine ⟨curry (Subcomplex.lift F hF),
    ihomOver.hom_ext ((isPullback_baseChange V _).hom_ext ?_ ?_)⟩
  · rw [homEquiv_comp_sectionMap, toFamily, uncurry_curry, Subcomplex.lift_ι,
      Equiv.apply_symm_apply]
    simp [G]
  · rw [(ihomOver.homEquiv _).property, (ihomOver.homEquiv _).property]

section

variable {Φ Φ' : nerve T ⟶ commAlgebras (π V)}

/-- The section of the constant family on `T` with value `C^⊗` that corresponds to a functor from
`N(T)` to `CAlg(C)`. -/
noncomputable def toSection (Φ : nerve T ⟶ commAlgebras (π V)) :
    SectionCategory (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V) :=
  .of ((isPullback_baseChange V _).lift (toDiagram Φ) (𝟙 _)
    (by rw [toDiagram_comp, Category.id_comp])) (IsPullback.lift_snd _ _ _ _)

@[reassoc]
lemma toSection_val_baseChange (Φ : nerve T ⟶ commAlgebras (π V)) :
    (toSection Φ).val ≫ baseChange V _ = toDiagram Φ := IsPullback.lift_fst _ _ _ _

private lemma toFamily_curry {W : SSet.{u}} (H : nerve T ⊗ W ⟶ commAlgebras (π V)) :
    toFamily (curry H) = (nerve.prodIso _ _).hom ▷ W ≫ (α_ _ _ _).hom ≫
      (ihomOver.homEquiv (H ≫ (commAlgebras (π V)).ι)).val := by
  rw [toFamily, uncurry_curry]

private lemma sectionMap_app (Φ : nerve T ⟶ commAlgebras (π V)) :
    (sectionMap T V).app _ ((ihomObj₀Equiv _ _).symm Φ) =
      ihomOver.obj₀Equiv.symm (toSection Φ) := by
  refine ihomOver.obj₀Equiv.injective (Subtype.ext ((isPullback_baseChange V _).hom_ext ?_ ?_))
  · rw [Equiv.apply_symm_apply, toSection_val_baseChange, ihomOver.obj₀Equiv_app_coe,
      ← Category.id_comp (sectionMap T V), Category.assoc, homEquiv_comp_sectionMap]
    have h : CartesianMonoidalCategory.lift (𝟙 _) (const ((ihomObj₀Equiv _ _).symm Φ)) =
        CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
          nerve (FinPointed.{u} × T) ◁ const ((ihomObj₀Equiv _ _).symm Φ) := by
      rw [lift_whiskerLeft, comp_const]
    rw [h, Category.assoc, ← whiskerLeft_toFamily, Category.comp_id, const_ihomObj₀Equiv_symm,
      toFamily_curry, Category.assoc, ihomOver.homEquiv_comp_coe, toDiagram_def]
    simp only [← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  · rw [(ihomOver.obj₀Equiv _).property, (ihomOver.obj₀Equiv _).property]

/-- The homotopy of sections that corresponds to a homotopy of functors to `CAlg(C)`. -/
noncomputable def sectionHomotopy (H : Homotopy Φ Φ') :
    Homotopy (toSection Φ).val (toSection Φ').val :=
  .mk' ((isPullback_baseChange V _).lift (toFamily (curry H.h)) (fst _ _) (toFamily_π _))
    ((isPullback_baseChange V _).hom_ext
      (by
        rw [Category.assoc, IsPullback.lift_fst, toFamily_curry, ι₀_comp_assoc,
          ← whiskerLeft_ι₀_associator_inv_assoc, Iso.inv_hom_id_assoc, ← ihomOver.homEquiv_comp_coe,
          ← Category.assoc ι₀, H.h₀, toSection_val_baseChange, toDiagram_def])
      (by rw [Category.assoc, IsPullback.lift_snd, ι₀_fst, (toSection Φ).property]))
    ((isPullback_baseChange V _).hom_ext
      (by
        rw [Category.assoc, IsPullback.lift_fst, toFamily_curry, ι₁_comp_assoc,
          ← whiskerLeft_ι₁_associator_inv_assoc, Iso.inv_hom_id_assoc, ← ihomOver.homEquiv_comp_coe,
          ← Category.assoc ι₁, H.h₁, toSection_val_baseChange, toDiagram_def])
      (by rw [Category.assoc, IsPullback.lift_snd, ι₁_fst, (toSection Φ').property]))

lemma sectionHomotopy_h_baseChange (H : Homotopy Φ Φ') :
    (sectionHomotopy H).h ≫ baseChange V _ = (nerve.prodIso _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      (ihomOver.homEquiv (H.h ≫ (commAlgebras (π V)).ι)).val :=
  (IsPullback.lift_fst _ _ _ _).trans (toFamily_curry _)

lemma sectionHomotopy_h_π (H : Homotopy Φ Φ') :
    (sectionHomotopy H).h ≫ π _ = fst _ _ ≫ 𝟙 _ :=
  (IsPullback.lift_snd _ _ _ _).trans (Category.comp_id _).symm

/-- The morphism of sections that corresponds to a homotopy of functors to `CAlg(C)`. -/
noncomputable def sectionHom (H : Homotopy Φ Φ') : toSection Φ ⟶ toSection Φ' :=
  LiftCategory.homClass (sectionHomotopy H) (sectionHomotopy_h_π H)

lemma sectionHom_def (H : Homotopy Φ Φ') :
    sectionHom H = LiftCategory.homClass (sectionHomotopy H) (sectionHomotopy_h_π H) := (rfl)

private lemma eqToHom_conj_injective {D : Type*} [Category* D] {a a' b b' : D} (h : a' = a)
    (h' : b = b') {f g : a ⟶ b} (w : eqToHom h ≫ f ≫ eqToHom h' = eqToHom h ≫ g ≫ eqToHom h') :
    f = g := by
  subst h h'
  simpa using w

private lemma isIso_of_isIso_eqToHom_conj {D : Type*} [Category* D] {a a' b b' : D} (h : a' = a)
    (h' : b = b') {f : a ⟶ b} (w : IsIso (eqToHom h ≫ f ≫ eqToHom h')) : IsIso f := by
  subst h h'
  simpa using w

private lemma exists_eqToHom_conj {D : Type*} [Category* D] {a a' b b' : D} (h : a' = a)
    (h' : b = b') (f : a' ⟶ b') : ∃ g : a ⟶ b, f = eqToHom h ≫ g ≫ eqToHom h' := by
  subst h h'
  exact ⟨f, by simp⟩

private lemma homMk_eq_conj {X : SSet.{u}} {x y x' y' : X _⦋0⦌} (hx : x' = x) (hy : y = y')
    {e : Edge x y} {e' : Edge x' y'} (h : e'.edge = e.edge) :
    homMk e' = eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e ≫
      eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  obtain rfl := Edge.ext h
  simp

private lemma sectionHom_hom (H : Homotopy Φ Φ') : (sectionHom H).hom =
    eqToHom (congrArg HomotopyCategory.mk (sectionMap_app Φ).symm) ≫
      (mapHomotopyCategory (sectionMap T V)).map (homMk ((ihomEdgeEquiv _ _).symm H)) ≫
        eqToHom (congrArg HomotopyCategory.mk (sectionMap_app Φ')) := by
  rw [sectionHom_def, LiftCategory.homClass_hom, mapHomotopyCategory_map_homMk]
  refine homMk_eq_conj (sectionMap_app Φ).symm (sectionMap_app Φ') ?_
  rw [LiftCategory.homotopyEdge_edge, Edge.map_edge, ihomEdgeEquiv_symm_apply_edge,
    ← yonedaEquiv_comp]
  refine congrArg yonedaEquiv (ihomOver.hom_ext ((isPullback_baseChange V _).hom_ext ?_ ?_))
  · rw [Equiv.apply_symm_apply, homEquiv_comp_sectionMap, toFamily_curry,
      sectionHomotopy_h_baseChange]
  · rw [(ihomOver.homEquiv _).property, (ihomOver.homEquiv _).property]

variable [∀ n, Quasicategory (V.obj n)]

private lemma faithful_full_sectionMap : (mapHomotopyCategory (sectionMap T V)).Faithful ∧
    (mapHomotopyCategory (sectionMap T V)).Full := by
  have : ∀ l, Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj l) :=
    fun l ↦ inferInstanceAs (Quasicategory (V.obj l.1))
  have : Quasicategory (commAlgebras (π V) : SSet) := inferInstance
  have : Quasicategory ((ihom (nerve T)).obj (commAlgebras (π V) : SSet)) := inferInstance
  have : Quasicategory (ihomOver (π (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V))
    (𝟙 (nerve (FinPointed.{u} × T))) : SSet) := inferInstance
  exact ⟨IsFullyFaithful.faithful_mapHomotopyCategory _, IsFullyFaithful.full_mapHomotopyCategory _⟩

/-- **Homotopy classes of transformations of functors to `CAlg(C)` are morphisms of sections.** -/
theorem sectionHom_eq_iff {H H' : Homotopy Φ Φ'} : sectionHom H = sectionHom H' ↔
    homMk ((ihomEdgeEquiv _ _).symm H) = homMk ((ihomEdgeEquiv _ _).symm H') := by
  have := (faithful_full_sectionMap (T := T) (V := V)).1
  refine ⟨fun h ↦ (mapHomotopyCategory (sectionMap T V)).map_injective ?_, fun h ↦ ?_⟩
  · have h' := congrArg InducedCategory.Hom.hom h
    rw [sectionHom_hom, sectionHom_hom] at h'
    exact eqToHom_conj_injective _ _ h'
  · refine InducedCategory.hom_ext ?_
    rw [sectionHom_hom, sectionHom_hom, h]

/-- A homotopy of functors to `CAlg(C)` is an isomorphism if the corresponding morphism of sections
is one. -/
theorem isIso_homMk_of_isIso_sectionHom (H : Homotopy Φ Φ') [h : IsIso (sectionHom H)] :
    IsIso (homMk ((ihomEdgeEquiv _ _).symm H)) := by
  have := (faithful_full_sectionMap (T := T) (V := V)).1
  have := (faithful_full_sectionMap (T := T) (V := V)).2
  have h' : IsIso (sectionHom H).hom := (inducedFunctor _).map_isIso (sectionHom H)
  rw [sectionHom_hom] at h'
  have h₁ := isIso_of_isIso_eqToHom_conj _ _ h'
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (mapHomotopyCategory (sectionMap T V)) h₁ _

/-- Each morphism between the sections of two functors to `CAlg(C)` comes from a homotopy. -/
theorem sectionHom_surjective : Function.Surjective (sectionHom (Φ := Φ) (Φ' := Φ')) := by
  intro φ
  have := (faithful_full_sectionMap (T := T) (V := V)).2
  obtain ⟨g, hg⟩ := exists_eqToHom_conj
    (congrArg HomotopyCategory.mk (sectionMap_app Φ).symm)
    (congrArg HomotopyCategory.mk (sectionMap_app Φ')) φ.hom
  obtain ⟨g', rfl⟩ := (mapHomotopyCategory (sectionMap T V)).map_surjective
    (X := HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm Φ))
    (Y := HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm Φ')) g
  have : Quasicategory (commAlgebras (π V) : SSet) := inferInstance
  obtain ⟨e, rfl⟩ := homMk_surjective g'
  obtain ⟨H, rfl⟩ := (ihomEdgeEquiv _ _).symm.surjective e
  exact ⟨H, InducedCategory.hom_ext ((sectionHom_hom H).trans hg.symm)⟩

private lemma nerveMap_prodIso {T' : Type u} [SmallCategory T'] (G : T' ⥤ T) :
    nerveMap ((𝟭 FinPointed.{u}).prod G) ≫ (nerve.prodIso _ _).hom =
      (nerve.prodIso _ _).hom ≫ _ ◁ nerveMap G := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, whiskerLeft_fst, nerve.prodIso_hom_fst,
      nerve.prodIso_hom_fst]
    rfl
  · rw [Category.assoc, Category.assoc, whiskerLeft_snd, nerve.prodIso_hom_snd,
      nerve.prodIso_hom_snd_assoc]
    rfl

omit [∀ n, Quasicategory (V.obj n)] in
private lemma toSection_comp_baseChange {T' : Type u} [SmallCategory T'] (G : T' ⥤ T)
    (Φ : nerve T ⟶ commAlgebras (π V)) :
    (toSection (nerveMap G ≫ Φ)).val ≫ baseChange (CategoryTheory.Prod.fst _ _ ⋙ V)
      ((𝟭 FinPointed.{u}).prod G) = nerveMap ((𝟭 _).prod G) ≫ (toSection Φ).val := by
  refine (isPullback_baseChange V _).hom_ext ?_ ?_
  · refine (toSection_val_baseChange (nerveMap G ≫ Φ)).trans ?_
    rw [Category.assoc, toSection_val_baseChange, toDiagram_def, toDiagram_def, Category.assoc,
      ihomOver.homEquiv_comp_coe, reassoc_of% nerveMap_prodIso G]
  · rw [Category.assoc, Category.assoc, baseChange_π, (toSection Φ).property]
    exact (congrArg (· ≫ nerveMap ((𝟭 FinPointed.{u}).prod G))
      (toSection (nerveMap G ≫ Φ)).property).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)

omit [∀ n, Quasicategory (V.obj n)] in
/-- The comparison of homotopies with morphisms of sections is natural in `T`. -/
theorem arrow_restrict_sectionHom {T' : Type u} [SmallCategory T'] (G : T' ⥤ T)
    (H : Homotopy Φ Φ') :
    Arrow.mk ((SectionCategory.restrict ((𝟭 FinPointed.{u}).prod G) _).map (sectionHom H)) =
      Arrow.mk (sectionHom (H.precomp (nerveMap G))) := by
  refine LiftCategory.arrow_baseChange_map_homClass_eq _ _ _ (sectionHomotopy H)
    (sectionHomotopy_h_π H) (sectionHomotopy (H.precomp (nerveMap G)))
    (sectionHomotopy_h_π (H.precomp (nerveMap G))) (toSection_comp_baseChange G Φ)
    (toSection_comp_baseChange G Φ') ((isPullback_baseChange V _).hom_ext ?_ ?_)
  · refine (sectionHomotopy_h_baseChange (H.precomp (nerveMap G))).trans ?_
    rw [Category.assoc, sectionHomotopy_h_baseChange, Homotopy.precomp_h, Category.assoc,
      ihomOver.homEquiv_comp_coe, ← comp_whiskerRight_assoc, nerveMap_prodIso, comp_whiskerRight,
      Category.assoc, associator_naturality_middle_assoc]
  · refine Eq.trans ?_ (congrArg (nerveMap ((𝟭 FinPointed.{u}).prod G) ▷ Δ[1] ≫ ·)
      (sectionHomotopy_h_π H)).symm
    rw [Category.assoc, baseChange_π]
    refine (congrArg (· ≫ nerveMap ((𝟭 FinPointed.{u}).prod G))
      (sectionHomotopy_h_π (H.precomp (nerveMap G)))).trans ?_
    rw [Category.comp_id, Category.comp_id, whiskerRight_fst]

omit [∀ n, Quasicategory (V.obj n)] in
/-- The section given by a constant functor. -/
theorem toSection_const (a : SectionCategory V) (A : (commAlgebras (π V) : SSet) _⦋0⦌)
    (h : (ihomOver.obj₀Equiv A.val).val = a.val) :
    toSection (const A) = (SectionCategory.restrict (CategoryTheory.Prod.fst _ T) V).obj a := by
  refine Subtype.ext ((isPullback_baseChange V _).hom_ext ?_ ?_)
  · rw [toSection_val_baseChange, LiftCategory.baseChange_obj_val_comp, toDiagram_def,
      const_comp, ← h]
    have hA : (const ((commAlgebras (π V)).ι.app _ A) : nerve T ⟶ _) =
        const (ihomOver.obj₀Equiv.symm (ihomOver.obj₀Equiv A.val)) := by
      rw [Equiv.symm_apply_apply]
      rfl
    rw [hA, ihomOver.homEquiv_const_coe, nerve.prodIso_hom_fst_assoc]
  · rw [(toSection _).property]
    exact ((SectionCategory.restrict (CategoryTheory.Prod.fst _ T) V).obj a).property.symm

end

end commAlgebras

end SSet

end
