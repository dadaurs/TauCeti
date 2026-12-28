/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Functorial
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.MarkedEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Weighted

import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.SimplicialSet.FrontFace

/-!
# The comparison with the weighted nerve of the localized slices

Let `q : E ⟶ N(B)` be a simplicial set over the nerve of a category. Mark the edges of
`E ×_{N(B)} N(B/b)` for `b : B`, compatibly with the arrows of `B`, and localize. The weighted nerve
of the resulting diagram is a coCartesian fibration over `N(B)`, and `E` maps to it. On the fibres
over `b` this is the inclusion of the fibre of `E` in `E ×_{N(B)} N(B/b)` followed by the
localization. So it is a categorical equivalence if this inclusion is a marked equivalence, where
the marked edges of the fibre are equivalences.

## Main declarations

* `SSet.fiberToOverPullback q b`: the inclusion of the fibre over `b` in `E ×_{N(B)} N(B/b)`.
* `SSet.fiber_ι_toWeightedNerve`: the comparison map on the fibres.
* `SSet.isCategoricalEquivalence_fiber_map_toWeightedNerve`: the criterion above.
-/

public section

universe v u

open CategoryTheory Limits Opposite Simplicial Functor

namespace SSet

section

variable {B : Type u} [Category.{v} B] {E : SSet.{max u v}} (q : E ⟶ nerve B) (b : B)

private lemma overForget_app_nerveEquiv_symm :
    (nerve.overForget b).app (op ⦋0⦌) (nerveEquiv.symm (Over.mk (𝟙 b))) = nerveEquiv.symm b :=
  (nerve.overForget_app b _).trans (ComposableArrows.ext₀ rfl)

/-- The inclusion of the fibre over `b` in `E ×_{N(B)} N(B/b)`, given by the identity of `b`. -/
noncomputable def fiberToOverPullback :
    (fiber q (nerveEquiv.symm b) : SSet) ⟶ (overPullback q).obj b :=
  pullback.lift (fiber q (nerveEquiv.symm b)).ι (const (nerveEquiv.symm (Over.mk (𝟙 b))))
    ((fiber.ι_comp q (nerveEquiv.symm b)).trans
      ((congrArg const (overForget_app_nerveEquiv_symm b).symm).trans
      (const_comp (nerveEquiv.symm (Over.mk (𝟙 b))) (nerve.overForget b)).symm))

@[reassoc (attr := simp)]
lemma fiberToOverPullback_fst :
    fiberToOverPullback q b ≫ pullback.fst q (nerve.overForget b) =
      (fiber q (nerveEquiv.symm b)).ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberToOverPullback_snd :
    fiberToOverPullback q b ≫ pullback.snd q (nerve.overForget b) =
      const (nerveEquiv.symm (Over.mk (𝟙 b))) :=
  pullback.lift_snd _ _ _

/-- On the fibre over `b`, the comparison map to the weighted nerve is the inclusion of the fibre in
the value of the diagram at `b`. -/
@[reassoc]
lemma fiber_ι_toWeightedNerve :
    (fiber q (nerveEquiv.symm b)).ι ≫ toWeightedNerve q =
      fiberToOverPullback q b ≫ weightedNerve.ι (overPullback q) b := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  have hσ : ((toWeightedNerve q).app n σ.val).base = (Functor.const _).obj b :=
    (toWeightedNerve_app_base q σ.val).trans congr($(fiber.ι_comp q (nerveEquiv.symm b)).app n σ)
  obtain ⟨x, hx⟩ := weightedNerve.exists_ι_app_eq ((toWeightedNerve q).app n σ.val) hσ
  refine hx.symm.trans (congrArg ((weightedNerve.ι (overPullback q) b).app n) ?_)
  have h₁ {s t : (overPullback q).weightedNerve.obj n} (h : s = t) (j) :
      (pullback.fst q (nerve.overForget _)).app _ (s.fib j) =
        (pullback.fst q (nerve.overForget _)).app _ (t.fib j) := by rw [h]
  have h₂ : (pullback.snd q (nerve.overForget b)).app _
      (((weightedNerve.ι (overPullback q) b).app n x).fib (Fin.last _)) =
        ((weightedNerve.ι (overPullback q) b).app n x).base.frontOver (Fin.last _) := by
    have key {s t : (overPullback q).weightedNerve.obj n} (h : s = t) (j)
        (ht : (pullback.snd q (nerve.overForget _)).app _ (t.fib j) = t.base.frontOver j) :
        (pullback.snd q (nerve.overForget _)).app _ (s.fib j) = s.base.frontOver j := by
      subst h
      exact ht
    exact key hx _ (snd_toWeightedNerve_app_fib q σ.val _)
  have h₃ := h₁ hx (Fin.last _)
  rw [fst_toWeightedNerve_app_fib] at h₃
  refine FunctorToTypes.pullback_app_ext ?_ ?_
  · refine ((congrArg _ (weightedNerve.ι_app_fib_last (n := n.unop.len) b x)).symm.trans
      (h₃.trans (map_subinterval_self E σ.val))).trans ?_
    exact congr($((fiberToOverPullback_fst q b).symm).app n σ)
  · refine ((congrArg _ (weightedNerve.ι_app_fib_last (n := n.unop.len) b x)).symm.trans h₂).trans
      (Eq.trans ?_ congr($((fiberToOverPullback_snd q b).symm).app n σ))
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl)
      fun _ _ _ ↦ heq_of_eq (Over.OverMorphism.ext rfl)

end

section

variable {B : Type u} [SmallCategory B] {E : SSet.{u}} (q : E ⟶ nerve B)
  (M : ∀ b, Set (((overPullback q).obj b) _⦋1⦌))
  (hM : ∀ ⦃b b' : B⦄ (k : b ⟶ b'), ∀ e ∈ M b, ((overPullback q).map k).app _ e ∈ M b')

/-- The comparison map to the weighted nerve of the localized slices, as a map over `N(B)`. -/
lemma toWeightedNerve_map_localizationDiagramι_π :
    (toWeightedNerve q ≫ weightedNerve.map (localizationDiagramι _ M hM)) ≫
      weightedNerve.π _ = q := by
  rw [Category.assoc, weightedNerve.map_π, toWeightedNerve_π]

/-- The comparison map from `E` to the weighted nerve of the localizations of `E ×_{N(B)} N(B/b)` is
a categorical equivalence on the fibres over `b` if the inclusion of the fibre in
`E ×_{N(B)} N(B/b)` is a marked equivalence, for a set of equivalences of the fibre. -/
theorem isCategoricalEquivalence_fiber_map_toWeightedNerve (b : B)
    [Quasicategory (fiber q (nerveEquiv.symm b))]
    [Quasicategory (fiber (weightedNerve.π (localizationDiagram _ M hM)) (nerveEquiv.symm b))]
    {W : Set ((fiber q (nerveEquiv.symm b) : SSet) _⦋1⦌)}
    (hW : ∀ w ∈ W, (Edge.mk' w).IsEquivalence)
    (h : IsMarkedEquivalence (fiberToOverPullback q b) W (M b)) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber q (nerveEquiv.symm b), inferInstance⟩)
      (Y := ⟨fiber (weightedNerve.π (localizationDiagram _ M hM)) (nerveEquiv.symm b),
        inferInstance⟩)
      (ObjectProperty.homMk (fiber.map _ (toWeightedNerve_map_localizationDiagramι_π q M hM)
        (nerveEquiv.symm b))) := by
  let Ψ := localizationDiagram _ M hM
  have hc : fiber.map _ (toWeightedNerve_map_localizationDiagramι_π q M hM) (nerveEquiv.symm b) =
      (fiberToOverPullback q b ≫ localization.ι (M b)) ≫ (weightedNerve.fiberIso Ψ b).inv := by
    rw [← cancel_mono (Subcomplex.ι _)]
    refine (fiber.map_ι _ (toWeightedNerve_map_localizationDiagramι_π q M hM)
      (nerveEquiv.symm b)).trans ?_
    rw [fiber_ι_toWeightedNerve_assoc,
      weightedNerve.ι_map]
    refine .trans ?_ (Category.assoc _ _ _).symm
    refine .trans ?_ (congrArg ((fiberToOverPullback q b ≫ localization.ι (M b)) ≫ ·)
      (weightedNerve.fiberIso_inv_ι b)).symm
    exact (Category.assoc _ _ _).symm
  have h₁ := h.isLocalization.isCategoricalEquivalence_iff_isEquivalence.2 hW
  let e : (⟨Ψ.obj b, inferInstance⟩ : QCat.{u}) ≅
      ⟨fiber (weightedNerve.π Ψ) (nerveEquiv.symm b), inferInstance⟩ :=
    ObjectProperty.isoMk _ (weightedNerve.fiberIso Ψ b).symm
  have h₂ := h₁.comp (.of_isIso e.hom)
  refine (congrArg (fun k ↦ QCat.IsCategoricalEquivalence
    (X := ⟨fiber q (nerveEquiv.symm b), inferInstance⟩)
    (Y := ⟨fiber (weightedNerve.π Ψ) (nerveEquiv.symm b), inferInstance⟩)
      (ObjectProperty.homMk k)) hc).mpr ?_
  exact h₂

end

end SSet
