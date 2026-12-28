/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.InternalHom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentedFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexRetract
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.RexFunctors.Equivalence

/-!
# The internal hom out of a `κ`-compact `κ`-presentable quasicategory

Let `κ` be an uncountable regular cardinal, let `C` and `D` be `κ`-presentable quasicategories, and
suppose that `C` is a `κ`-compact object of the quasicategory `PrLCardinal κ`. We prove that the
quasicategory `Fun^L(C, D)` of functors that preserve small colimits is `κ`-presentable, that its
`κ`-compact objects are the functors that preserve `κ`-compact objects, and that it is equivalent to
the internal hom `Hom_κ(C, D)`. Without the assumption on `C`, the two may differ.

## Main results

* `SSet.exists_restrict_presentableLeftFunctors`: restriction to `C^κ` is an equivalence from
  `Fun^L(C, D)` to the functors `C^κ ⟶ D` that preserve `κ`-small colimits.
* `SSet.isCardinalAccessible_presentableLeftFunctors`: `Fun^L(C, D)` and its compact objects.
* `SSet.exists_isCategoricalEquivalence_compactPart_presentableLeftFunctors`: restriction is an
  equivalence from the compact part of `Fun^L(C, D)` to the functors `C^κ ⟶ D^κ` that preserve
  `κ`-small colimits.
* `SSet.exists_isEquivalence_prLIhomFunctor_presentableLeftFunctors`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Proposition 3.8.
-/

public section

universe w

open CategoryTheory SimplicialNerve MonoidalCategory MonoidalClosed Bicategory Simplicial

namespace SSet

open QCat HomotopyCategory
open ColimitSketch hiding mk

variable {κ : Cardinal.{w}}

/-- **Extension from `κ`-compact objects.** Let `C` be a `κ`-accessible quasicategory with small
colimits, and let `D` be a locally small quasicategory with small colimits. Restriction to the
`κ`-compact objects is an equivalence from the quasicategory of functors `C ⟶ D` that preserve small
colimits to the quasicategory of functors `C^κ ⟶ D` that preserve `κ`-small colimits. -/
theorem exists_restrict_presentableLeftFunctors (C D : QCat.{w + 1}) [IsCardinalAccessible C.obj κ]
    [HasColimitsOfSize.{w, w + 1} C.obj] [IsLocallySmall.{w} D.obj]
    [HasColimitsOfSize.{w, w + 1} D.obj] :
    ∃ q : (presentableLeftFunctors.{w} C D : SSet) ⟶ rexFunctors κ (compactPart C κ).obj D.obj,
      q ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (pre (compactPartι C κ).hom).app D.obj ∧
        IsCategoricalEquivalence (X := ⟨presentableLeftFunctors.{w} C D, inferInstance⟩)
          (Y := ⟨rexFunctors κ (compactPart C κ).obj D.obj, inferInstance⟩)
          (ObjectProperty.homMk q) := by
  obtain ⟨ι, K, hK⟩ := exists_isCardinalShapeFamily.{w, w + 1} κ
  let A₁ : ((ihom C.obj).obj D.obj).Subcomplex :=
    (ofSSet smallShape.{w, w + 1} C.obj).functors D.obj
  let B₁ : ((ihom (compactPart C κ).obj).obj D.obj).Subcomplex :=
    (ofSSet K (C.obj.compactObjects κ)).functors D.obj
  have : Quasicategory (A₁ : SSet) :=
    inferInstanceAs (Quasicategory ((ofSSet smallShape.{w, w + 1} C.obj).functors D.obj : SSet))
  have : Quasicategory (B₁ : SSet) :=
    inferInstanceAs (Quasicategory ((ofSSet K (C.obj.compactObjects κ)).functors D.obj : SSet))
  have hA : A₁ = presentableLeftFunctors.{w} C D := by
    rw [presentableLeftFunctors, functorsOfProperty_eq]
    refine congrArg _ (funext fun F ↦ propext ((preservesColimitsOfShapes_smallShape_iff _).trans
      (.trans ?_ (preservesSmallColimits_iff.{w, w + 1} _).symm)))
    exact iff_of_eq (congrArg PreservesColimitsOfSize.{w, w + 1} (homEquiv'_symm_hom F).symm)
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} C.obj κ
  have : (compactPart C κ).obj.HasCardinalSmallColimits κ :=
    inferInstanceAs ((C.obj.compactObjects κ : SSet).HasCardinalSmallColimits κ)
  have hB : B₁ = rexFunctors κ (compactPart C κ).obj D.obj :=
    congrArg _ (funext fun F ↦ propext
      (hK.preservesColimitsOfShapes_iff (X := (compactPart C κ).obj) _))
  exact exists_isCategoricalEquivalence_of_eq hA hB ⟨_,
    restrictFunctors_ι (X := .ofSSet K (C.obj.compactObjects κ))
      (Y := .ofSSet smallShape.{w, w + 1} C.obj) _ (isContinuous_ι_comp C.obj κ hK),
    .of_rlp_monomorphisms (rlp_restrictFunctors_ι C.obj κ hK)⟩

/-- **The `κ`-compact functors.** Suppose that the functors `F : S ⟶ D` that preserve `κ`-small
colimits are `κ`-compact exactly when their values are. Then postcomposition with the inclusion of
`D^κ` identifies the functors `S ⟶ D^κ` that preserve `κ`-small colimits with the `κ`-compact
objects. -/
lemma exists_isIso_rexFunctors_compactPart (S : SSet.{w + 1}) (D : QCat.{w + 1})
    [IsCardinalAccessible D.obj κ] [HasColimitsOfSize.{w, w + 1} D.obj]
    (h : ∀ F : (rexFunctors κ S D.obj : SSet) _⦋0⦌,
      IsCardinalCompact F κ ↔ ∀ s, IsCardinalCompact ((evalAt s D.obj).app _ F.val) κ) :
    ∃ f : (⟨rexFunctors κ S (compactPart D κ).obj, inferInstance⟩ : QCat) ⟶
        compactPart ⟨rexFunctors κ S D.obj, inferInstance⟩ κ,
      IsIso f ∧ (f ≫ compactPartι _ κ).hom ≫ (rexFunctors κ S D.obj).ι =
        (rexFunctors κ S (compactPart D κ).obj).ι ≫ (ihom S).map (compactPartι D κ).hom := by
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D.obj κ
  let M : QCat.{w + 1} := ⟨rexFunctors κ S D.obj, inferInstance⟩
  let j := (ihom S).map (compactPartι D κ).hom
  have hP (F : (rexFunctors κ S (compactPart D κ).obj : SSet) _⦋0⦌) (s : S _⦋0⦌) :
      IsCardinalCompact ((evalAt s D.obj).app _
        ((rexFunctors.postcomp S (D.obj.compactObjects κ).ι).app _ F).val) κ := by
    have h' : (evalAt s D.obj).app _
        ((rexFunctors.postcomp S (D.obj.compactObjects κ).ι).app _ F).val =
          ((evalAt s _).app _ F.val).val := by
      refine (congrArg ((evalAt s D.obj).app _) (congrArg (fun g ↦ g.app _ F)
        (rexFunctors.postcomp_ι (κ := κ) (S := S) (D.obj.compactObjects κ).ι))).trans ?_
      exact congrArg (fun g ↦ g.app _ F.val) (ihom_map_evalAt s (D.obj.compactObjects κ).ι)
    rw [h']
    exact (mem_compactObjects_obj_zero_iff _).1 (Subtype.property _)
  let f : (rexFunctors κ S (compactPart D κ).obj : SSet) ⟶ (compactPart M κ).obj :=
    Subcomplex.lift (rexFunctors.postcomp S (D.obj.compactObjects κ).ι)
      (((range_le_fullEnhancedSubcategory_iff _ _).2 fun F ↦ (h _).2 (hP F)).trans
        (compactObjects_eq M.obj κ).ge)
  have hf : (f ≫ (compactPartι M κ).hom) ≫ (rexFunctors κ S D.obj).ι =
      (rexFunctors κ S (compactPart D κ).obj).ι ≫ j :=
    (congrArg (· ≫ (rexFunctors κ S D.obj).ι) (Subcomplex.lift_ι _ _)).trans
      (rexFunctors.postcomp_ι _)
  -- The inverse.
  let g₀ : (compactPart M κ).obj ⟶ (ihom S).obj (compactPart D κ).obj :=
    liftToCompact ((compactPartι M κ).hom ≫ (rexFunctors κ S D.obj).ι) fun F s ↦ by
      have := (h F.val).1 ((mem_compactObjects_obj_zero_iff _).1 F.property) s
      obtain ⟨x, hx⟩ := (ihomObj₀Equiv S D.obj).symm.surjective F.val.val
      rw [← hx, evalAt_app_ihomObj₀Equiv_symm] at this
      refine (congrArg (fun y ↦ IsCardinalCompact ((ihomObj₀Equiv S D.obj y).app _ s) κ) hx).mp ?_
      rwa [Equiv.apply_symm_apply]
  have hg₀ : g₀ ≫ j = (compactPartι M κ).hom ≫ (rexFunctors κ S D.obj).ι :=
    liftToCompact_map_ι _ _
  let g : (compactPart M κ).obj ⟶ rexFunctors κ S (compactPart D κ).obj :=
    Subcomplex.lift g₀ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun F ↦ by
      rw [← IsCardinalAccessible.preservesCardinalSmallColimits_comp_compactObjects_ι_iff]
      have h₁ := rexFunctors.preserves F.val
      refine (congrArg (PreservesCardinalSmallColimits · κ) ?_).mp h₁
      exact (congrArg (ihomObj₀Equiv S D.obj) (congrArg
        (fun q : (compactPart M κ).obj ⟶ (ihom S).obj D.obj ↦ q.app _ F) hg₀).symm).trans
        (ihomObj₀Equiv_ihom_map_app S (D.obj.compactObjects κ).ι (g₀.app _ F)))
  have hg : g ≫ (rexFunctors κ S (compactPart D κ).obj).ι = g₀ := Subcomplex.lift_ι _ _
  have : Mono j := inferInstance
  have : IsIso (ObjectProperty.homMk f : (⟨rexFunctors κ S (compactPart D κ).obj, inferInstance⟩ :
      QCat) ⟶ compactPart M κ) := by
    refine ⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
    · refine (cancel_mono (rexFunctors κ S (compactPart D κ).obj).ι).1 ((cancel_mono j).1 ?_)
      change ((f ≫ g) ≫ _) ≫ _ = (𝟙 _ ≫ _) ≫ _
      exact (Category.assoc (f ≫ g) _ _).trans ((Category.assoc f g _).trans ((congrArg (f ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) hg).trans hg₀))).trans
          ((Category.assoc _ _ _).symm.trans (hf.trans (congrArg (· ≫ j)
            (Category.id_comp _).symm)))))
    · refine (cancel_mono (M.obj.compactObjects κ).ι).1
        ((cancel_mono (rexFunctors κ S D.obj).ι).1 ?_)
      change ((g ≫ f) ≫ (compactPartι M κ).hom) ≫ _ = (𝟙 _ ≫ (compactPartι M κ).hom) ≫ _
      exact (Category.assoc (g ≫ f) _ _).trans ((Category.assoc g f _).trans ((congrArg (g ≫ ·)
        ((Category.assoc _ _ _).symm.trans hf)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ j) hg).trans (hg₀.trans (congrArg
            (· ≫ (rexFunctors κ S D.obj).ι) (Category.id_comp _).symm))))))
  exact ⟨ObjectProperty.homMk f, this, hf⟩

variable (hκ : κ.IsRegular) {C : QCat.{w + 1}} (hC : cardinalPresentableObjects.{w, w + 1} κ C)

include hκ in
/-- If `C` is a `κ`-compact object of `PrLCardinal κ`, then `C^κ` is a `κ`-compact object of
`RexCardinal κ`. -/
lemma isCardinalCompact_vertex_compactPart
    (hC' : IsCardinalCompact (CatInftyΔ.vertex _ _ C hC : PrLCardinal.{w, w + 1} κ _⦋0⦌) κ) :
    IsCardinalCompact (CatInftyΔ.vertex _ _ (compactPart C κ) hC.isRexObject_compactPart :
      RexCardinal.{w, w + 1} κ _⦋0⦌) κ := by
  rw [← compactObjectsFunctor_app_vertex κ hC]
  exact ((isCategoricalEquivalence_compactObjectsFunctor hκ).isCardinalCompact_iff _ κ).2 hC'

include hκ in
/-- **Accessibility of `Fun^L(C, D)`.** Let `κ` be an uncountable regular cardinal, and let `C` and
`D` be `κ`-presentable quasicategories such that `C` is `κ`-compact in `PrLCardinal κ`. Then the
quasicategory of functors `C ⟶ D` that preserve small colimits is `κ`-presentable, and its
`κ`-compact objects are the functors that preserve `κ`-compact objects. -/
theorem isCardinalAccessible_presentableLeftFunctors (hκ' : Cardinal.aleph0 < κ)
    (hC' : IsCardinalCompact (CatInftyΔ.vertex _ _ C hC : PrLCardinal.{w, w + 1} κ _⦋0⦌) κ)
    {D : QCat.{w + 1}} (hD : cardinalPresentableObjects.{w, w + 1} κ D) :
    cardinalPresentableObjects.{w, w + 1} κ
        ⟨presentableLeftFunctors.{w} C D, inferInstance⟩ ∧
      ∀ F : (presentableLeftFunctors.{w} C D : SSet) _⦋0⦌, IsCardinalCompact F κ ↔
        ∀ c, IsCardinalCompact c κ → IsCardinalCompact ((evalAt c D.obj).app _ F.val) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  obtain ⟨_, _⟩ := id hC
  obtain ⟨_, _⟩ := id hD
  have := IsCardinalAccessible.isLocallySmall (C := D.obj) (κ := κ)
  obtain ⟨h₁, h₂⟩ := hC.isRexObject_compactPart.isCardinalAccessible_rexFunctors hκ hκ'
    (isCardinalCompact_vertex_compactPart hκ hC hC') D.obj
  obtain ⟨q, hq, hq'⟩ := exists_restrict_presentableLeftFunctors (κ := κ) C D
  have : IsPresentable.{w, w + 1} (rexFunctors κ (compactPart C κ).obj D.obj : SSet) :=
    { exists_cardinal := ⟨κ, h₁⟩ }
  have := hq'.isPresentable_iff.{w, w + 1}.2 this
  refine ⟨⟨(hq'.isCardinalAccessible_iff κ).2 h₁, inferInstance⟩, fun F ↦ ?_⟩
  have h (a : (compactPart C κ).obj _⦋0⦌) : (evalAt a D.obj).app _ (q.app _ F).val =
      (evalAt a.val D.obj).app _ F.val := by
    refine (congrArg ((evalAt a D.obj).app _) (congrArg (fun g ↦ g.app _ F) hq)).trans ?_
    exact congrArg (fun g ↦ g.app _ F.val) (pre_app_comp_evalAt (compactPartι C κ).hom a D.obj)
  refine (hq'.isCardinalCompact_iff F κ).symm.trans ((h₂ _).trans ⟨fun hF c hc ↦ ?_, fun hF a ↦ ?_⟩)
  · exact (h ⟨c, (mem_compactObjects_obj_zero_iff _).2 hc⟩) ▸ hF _
  · exact (h a).symm ▸ hF _ ((mem_compactObjects_obj_zero_iff _).1 a.property)

private lemma comp_inv_hom_comp {A B R : QCat.{w + 1}} {M I J L : SSet.{w + 1}} {e : A ⟶ B}
    {f : R ⟶ B} [IsIso f] {i : B.obj ⟶ M} {m : M ⟶ I} {t : R.obj ⟶ J} {j : J ⟶ I} {a : A.obj ⟶ L}
    {q : L ⟶ M} {p : L ⟶ I} (hf : (f.hom ≫ i) ≫ m = t ≫ j) (he : e.hom ≫ i = a ≫ q)
    (hq : q ≫ m = p) : (e ≫ inv f).hom ≫ t ≫ j = a ≫ p := by
  have h : (inv f).hom ≫ f.hom = 𝟙 _ := congrArg (·.hom) (IsIso.inv_hom_id f)
  rw [← hf]
  change (e.hom ≫ (inv f).hom) ≫ (f.hom ≫ i) ≫ m = a ≫ p
  rw [Category.assoc, Category.assoc, reassoc_of% h, reassoc_of% he, hq]

include hκ in
/-- **Restriction to compact objects.** Let `κ` be an uncountable regular cardinal, and let `C` and
`D` be `κ`-presentable quasicategories such that `C` is `κ`-compact in `PrLCardinal κ`. Restriction
to the `κ`-compact objects is an equivalence from the `κ`-compact objects of `Fun^L(C, D)` to the
quasicategory of functors `C^κ ⟶ D^κ` that preserve `κ`-small colimits. -/
theorem exists_isCategoricalEquivalence_compactPart_presentableLeftFunctors
    (hκ' : Cardinal.aleph0 < κ)
    (hC' : IsCardinalCompact (CatInftyΔ.vertex _ _ C hC : PrLCardinal.{w, w + 1} κ _⦋0⦌) κ)
    {D : QCat.{w + 1}} (hD : cardinalPresentableObjects.{w, w + 1} κ D) :
    ∃ r : compactPart ⟨presentableLeftFunctors.{w} C D, inferInstance⟩ κ ⟶
        (⟨rexFunctors κ (compactPart C κ).obj (compactPart D κ).obj, inferInstance⟩ : QCat),
      IsCategoricalEquivalence r ∧
        r.hom ≫ Subcomplex.ι _ ≫ (ihom (compactPart C κ).obj).map (compactPartι D κ).hom =
          (compactPartι _ κ).hom ≫ Subcomplex.ι _ ≫ (pre (compactPartι C κ).hom).app D.obj := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  obtain ⟨_, _⟩ := id hC
  obtain ⟨_, _⟩ := id hD
  have := IsCardinalAccessible.isLocallySmall (C := D.obj) (κ := κ)
  obtain ⟨-, h⟩ := hC.isRexObject_compactPart.isCardinalAccessible_rexFunctors hκ hκ'
    (isCardinalCompact_vertex_compactPart hκ hC hC') D.obj
  obtain ⟨f, hf, hf'⟩ := exists_isIso_rexFunctors_compactPart _ D h
  obtain ⟨q, hq, hq'⟩ := exists_restrict_presentableLeftFunctors (κ := κ) C D
  obtain ⟨e, he⟩ := hq'.compactObjects κ
  refine ⟨e.hom ≫ inv f, ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e, rfl⟩).comp
    (.of_isIso _), ?_⟩
  exact comp_inv_hom_comp hf' he hq

/-- **The internal hom out of a `κ`-compact object** (Scholze, Proposition 3.8). Let `κ` be an
uncountable regular cardinal, and let `C` and `D` be `κ`-presentable quasicategories such that `C`
is `κ`-compact in `PrLCardinal κ`. Then the internal hom `Hom_κ(C, D)` is equivalent to the
quasicategory of functors `C ⟶ D` that preserve small colimits. -/
theorem exists_isEquivalence_prLIhomFunctor_presentableLeftFunctors (hκ' : Cardinal.aleph0 < κ)
    (hC' : IsCardinalCompact (CatInftyΔ.vertex _ _ C hC : PrLCardinal.{w, w + 1} κ _⦋0⦌) κ)
    {D : QCat.{w + 1}} (hD : cardinalPresentableObjects.{w, w + 1} κ D) :
    ∃ e : Edge ((prLIhomFunctor hκ hC).hom.app _ (CatInftyΔ.vertex _ _ D hD))
      (CatInftyΔ.vertex _ _ ⟨presentableLeftFunctors.{w} C D, inferInstance⟩
        (isCardinalAccessible_presentableLeftFunctors hκ hC hκ' hC' hD).1), e.IsEquivalence := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hM := (isCardinalAccessible_presentableLeftFunctors hκ hC hκ' hC' hD).1
  obtain ⟨_, _⟩ := id hC
  obtain ⟨_, _⟩ := id hD
  have := IsCardinalAccessible.isLocallySmall (C := D.obj) (κ := κ)
  obtain ⟨r, hr, -⟩ :=
    exists_isCategoricalEquivalence_compactPart_presentableLeftFunctors hκ hC hκ' hC' hD
  obtain ⟨e, -⟩ := (isCategoricalEquivalence_iff_exists_equivalence _).1 hr
  exact exists_isEquivalence_prLIhomFunctor hκ hC hD hM (f := e.inv)
    ((isCategoricalEquivalence_iff_exists_equivalence _).2 ⟨e.symm, rfl⟩)

end SSet
