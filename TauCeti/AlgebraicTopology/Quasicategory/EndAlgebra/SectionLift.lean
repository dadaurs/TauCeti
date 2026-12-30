/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionTranspose
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ExtensionProperty
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionUnit

/-!
# Lifts to coherent sections

Let `X` be a strict family of symmetric monoidal quasicategories `D_t^⊗`, for `t` in a category `T`,
and let `Γ` be the symmetric monoidal quasicategory of its coherent sections. A section of `Γ` over
`N(Fin_*)` gives a section of the unstraightening of `X` over `N(Fin_* × T)`. We show that each
homotopy class of maps from this section to a coCartesian section comes from a map of sections of
`Γ` with coCartesian target. We also identify the functor to coherent sections given by a strict
natural transformation `f` with the transpose of the functor given by `f`.

## Main results

* `SSet.sectionMonoid.transpose_sectionFunctor`.
* `SSet.sectionMonoid.exists_transposeSection_map_eq`.

## References

* J. Lurie, *Higher Algebra*, §§2.1.3 and 3.3.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

open InfinityOperad modulesOver

variable {T : Type u} [SmallCategory T]

instance isIso_sectionBase : IsIso (sectionBase T) := by
  rw [sectionBase_def]
  infer_instance

instance isIso_constantFamily (V : FinPointed.{u} ⥤ SSet.{u}) : IsIso (constantFamily T V) := by
  have h : constantFamily T V = ((isPullback_constant T (weightedNerve.π V)).isoIsPullback _ _
      (weightedNerve.isPullback_baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T))).hom :=
    (weightedNerve.isPullback_baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T)).hom_ext
      (by rw [constantFamily_baseChange, IsPullback.isoIsPullback_hom_fst])
      (by rw [constantFamily_π, IsPullback.isoIsPullback_hom_snd])
  rw [h]
  infer_instance

namespace sectionMonoid

variable {X : FinPointed.{u} × T ⥤ SSet.{u}}

/-- **The transpose of the functor to coherent sections** `c ↦ (t ↦ f_t(c))` is the functor of
unstraightenings given by `f`. -/
theorem transpose_sectionFunctor {V : FinPointed.{u} ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
    [∀ l, Quasicategory (X.obj l)] (f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X) :
    (transpose (weightedNerve.isPullback_baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T))
      (sectionFunctor f)).hom = weightedNerve.map f := by
  rw [← cancel_epi (constantFamily T V), transpose_hom, ← whiskerLeft_sectionFunctor_ev,
    ← whiskerLeft_evaluation, ← Category.assoc]
  refine congrArg (· ≫ evaluation X) ((isPullback_constant T (sectionMonoid.π X)).hom_ext ?_ ?_)
  · rw [Category.assoc, IsPullback.lift_fst, constantFamily_baseChange_assoc, whiskerLeft_snd]
  · rw [Category.assoc, IsPullback.lift_snd, constantFamily_π,
      ← MonoidalCategory.whiskerLeft_comp_assoc, CoCartesianFunctor.hom_comp]

/-- The section of the unstraightening given by a section of `Γ`. -/
@[expose]
noncomputable def transposeSection : LiftCategory (sectionMonoid.π X) (𝟙 _) ⥤
    LiftCategory (weightedNerve.π X) (𝟙 _) :=
  transposeLift X (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)) (r := 𝟙 _) (r' := 𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])

private lemma sectionBase_comp_lift {Z : SSet.{u}} (J : nerve FinPointed.{u} ⊗ Z ⟶ sectionMonoid X)
    (hJ : J ≫ sectionMonoid.π X = fst _ _)
    (l : nerve (FinPointed.{u} × T) ⊗ Z ⟶ nerve T ⊗ sectionMonoid X)
    (h₁ : l ≫ snd _ _ = nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T) ▷ Z ≫ J)
    (h₂ : l ≫ nerve T ◁ sectionMonoid.π X ≫ sectionBase T = fst _ _) :
    (α_ _ _ _).inv ≫ sectionBase T ▷ Z ≫ l = nerve T ◁ J := by
  refine (isPullback_constant T (sectionMonoid.π X)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, h₁, ← comp_whiskerRight_assoc, sectionBase_fst,
      whiskerLeft_snd, ← Category.assoc]
    exact congrArg (· ≫ J) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [Category.assoc, Category.assoc, h₂, ← MonoidalCategory.whiskerLeft_comp_assoc, hJ,
      whiskerRight_fst, ← Category.assoc]
    exact congrArg (· ≫ sectionBase T) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The section of the unstraightening given by a section of `Γ`, with the variable in `T` in
front. -/
lemma sectionBase_transposeSection_obj (a : LiftCategory (sectionMonoid.π X) (𝟙 _)) :
    sectionBase T ≫ (transposeSection.obj a).val = nerve T ◁ a.val ≫ evaluation X := by
  have h : sectionBase T ≫ ((LiftCategory.baseChange (isPullback_constant T (sectionMonoid.π X))
      (nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)) (r := 𝟙 _) (r' := 𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])).obj a).val = nerve T ◁ a.val := by
    refine (isPullback_constant T (sectionMonoid.π X)).hom_ext ?_ ?_
    · rw [Category.assoc, LiftCategory.baseChange_obj_val_comp, sectionBase_fst_assoc,
        whiskerLeft_snd]
    · rw [Category.assoc, ((LiftCategory.baseChange _ _ _).obj a).property, Category.comp_id,
        ← MonoidalCategory.whiskerLeft_comp_assoc, a.property, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evaluation X) h)

/-- A section of `Γ` is determined by the section of the unstraightening. -/
lemma transposeSection_obj_injective {a b : LiftCategory (sectionMonoid.π X) (𝟙 _)}
    (h : (transposeSection.obj a).val = (transposeSection.obj b).val) : a = b := by
  refine Subtype.ext (sectionMonoid.hom_ext (a.property.trans b.property.symm) ?_)
  rw [← whiskerLeft_evaluation, ← whiskerLeft_evaluation, ← sectionBase_transposeSection_obj,
    ← sectionBase_transposeSection_obj, h]

variable [∀ l, Quasicategory (X.obj l)]

/-- The section of the unstraightening given by a section `a` of `Γ` is coCartesian over `(g, h)` if
`a` is coCartesian over `g`. -/
lemma isCoCartesian_map_transposeSection (a : LiftCategory (sectionMonoid.π X) (𝟙 _))
    {m n : FinPointed.{u}} (g : m ⟶ n) {t t' : T} (h : t ⟶ t')
    (hg : ((nerve.edgeMk g).map a.val).IsCoCartesian (sectionMonoid.π X)) :
    ((nerve.edgeMk (g ×ₘ h)).map (transposeSection.obj a).val).IsCoCartesian
      (weightedNerve.π X) :=
  (isCoCartesian_map_evaluation (nerve.edgeMk h) _ hg).of_edge_eq
    ((congrArg (fun F ↦ F.app (op ⦋1⦌) ((nerve.edgeMk h).edge, (nerve.edgeMk g).edge))
      (sectionBase_transposeSection_obj a)).symm.trans
        (congrArg ((transposeSection.obj a).val.app (op ⦋1⦌)) (sectionBase_app_edgeMk h g)))

/-- **Maps to coCartesian sections of the unstraightening come from maps of sections of `Γ`.** -/
theorem exists_transposeSection_map_eq {a : LiftCategory (sectionMonoid.π X) (𝟙 _)}
    {b' : LiftCategory (weightedNerve.π X) (𝟙 _)}
    (hb' : IsCoCartesianLift (weightedNerve.π X) b'.val) (φ : transposeSection.obj a ⟶ b') :
    ∃ (b : LiftCategory (sectionMonoid.π X) (𝟙 _)) (ψ : a ⟶ b),
      IsCoCartesianLift (sectionMonoid.π X) b.val ∧
        Arrow.mk (transposeSection.map ψ) = Arrow.mk φ := by
  obtain ⟨H, hH, rfl⟩ := LiftCategory.exists_homClass_eq φ
  replace hH : H.h ≫ weightedNerve.π X = fst _ _ := hH.trans (Category.comp_id _)
  have hT (z : Δ[1] _⦋0⦌) (n : FinPointed.{u}) {t t' : T} (h : t ⟶ t') :
      (((nerve.edgeMk (𝟙 n ×ₘ h)).tensor (Edge.id z)).map H.h).IsCoCartesian
        (weightedNerve.π X) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    · refine (isCoCartesian_map_transposeSection a (𝟙 n) h ?_).of_edge_eq
        ((congrArg (fun F ↦ F.app (op ⦋1⦌) (nerve.edgeMk (𝟙 n ×ₘ h)).edge) H.h₀).symm.trans
          (congrArg (H.h.app (op ⦋1⦌)) (lift_id_const_app_one _ _)))
      rw [nerve.edgeMk_id]
      have : CoCartesianFibration (sectionMonoid.π X) :=
        inferInstanceAs (CoCartesianFibration (markedFamily.ι _ _ _ ≫ _))
      have := this.toInnerFibration
      exact ((Edge.isEquivalence_id _).map _).isCoCartesian _
    · exact (hb' (nerve.edgeMk (𝟙 n ×ₘ h))).of_edge_eq
        ((congrArg (fun F ↦ F.app (op ⦋1⦌) (nerve.edgeMk (𝟙 n ×ₘ h)).edge) H.h₁).symm.trans
          (congrArg (H.h.app (op ⦋1⦌)) (lift_id_const_app_one _ _)))
  let J := sectionMap H.h hH hT
  have hJ : nerve T ◁ J ≫ evaluation X = reorder H.h :=
    (whiskerLeft_evaluation X J).trans (whiskerLeft_sectionMap_ev H.h hH hT)
  let b : LiftCategory (sectionMonoid.π X) (𝟙 _) := LiftCategory.of
    (CartesianMonoidalCategory.lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ J)
      (by rw [Category.assoc, sectionMap_π, lift_fst])
  have hz (z : Δ[1] _⦋0⦌) : nerve T ◁ (CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ J) ≫
      evaluation X = sectionBase T ≫ CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ H.h := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hJ, whiskerLeft_lift_reorder]
  have h₀ : ι₀ ≫ J = a.val := by
    refine sectionMonoid.hom_ext ?_ ?_
    · rw [Category.assoc, sectionMap_π, ι₀_fst, a.property]
    · rw [← whiskerLeft_evaluation, ← whiskerLeft_evaluation, ← sectionBase_transposeSection_obj]
      exact (hz _).trans (congrArg (sectionBase T ≫ ·) H.h₀)
  have hb : (transposeSection.obj b).val = b'.val := by
    rw [← cancel_epi (sectionBase T), sectionBase_transposeSection_obj]
    exact (hz _).trans (congrArg (sectionBase T ≫ ·) H.h₁)
  let K : Homotopy a.val b.val := .mk' J h₀ rfl
  have hK : K.h ≫ sectionMonoid.π X = fst _ _ ≫ 𝟙 _ :=
    (sectionMap_π H.h hH hT).trans (Category.comp_id _).symm
  refine ⟨b, LiftCategory.homClass K hK, ?_, ?_⟩
  · intro x y e
    obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
    refine markedFamily.isCoCartesian_of_forall_evalAt _ fun t ↦ ?_
    obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
    refine (hb' (nerve.edgeMk (g ×ₘ 𝟙 t))).of_edge_eq
      (Eq.trans ?_ (sectionMap_app_edge H.h hH hT _ t g).symm)
    exact (congrArg (fun F ↦ F.app (op ⦋1⦌) (nerve.edgeMk (g ×ₘ 𝟙 t)).edge) H.h₁).symm.trans
      (congrArg (H.h.app (op ⦋1⦌)) (lift_id_const_app_one _ _))
  · refine (congrArg Arrow.mk (congrArg (LiftCategory.push (evaluation X) (evaluation_π X) _).map
      (LiftCategory.baseChange_map_homClass _ _ _ K hK))).trans ?_
    have hc (l : nerve (FinPointed.{u} × T) ⊗ Δ[1] ⟶ nerve T ⊗ sectionMonoid X) :
        ((α_ _ _ _).inv ≫ sectionBase T ▷ Δ[1]) ≫ l ≫ evaluation X =
          ((α_ _ _ _).inv ≫ sectionBase T ▷ Δ[1] ≫ l) ≫ evaluation X := by
      simp only [Category.assoc]
    rw [LiftCategory.push_map_homClass]
    refine LiftCategory.arrow_homClass_eq rfl hb _ _ ?_
    rw [Homotopy.postcomp_h, ← cancel_epi ((α_ (nerve T) (nerve FinPointed.{u}) Δ[1]).inv ≫
      sectionBase T ▷ Δ[1])]
    refine Eq.trans ?_ (hJ.trans ((reorder_def H.h).trans (Category.assoc _ _ _).symm))
    refine (hc _).trans (congrArg (· ≫ evaluation X)
      (sectionBase_comp_lift J (sectionMap_π H.h hH hT) _
        (LiftCategory.baseChangeHomotopy_h_comp _ _ _ K hK)
          ((LiftCategory.baseChangeHomotopy_h_snd _ _ _ K hK).trans (Category.comp_id _))))

end sectionMonoid

end SSet

end
