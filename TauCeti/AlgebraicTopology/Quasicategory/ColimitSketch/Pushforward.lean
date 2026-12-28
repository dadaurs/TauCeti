/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Weak
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.RestrictionEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.CategoricalEquivalence

/-!
# Images of distinguished cones and cocones

Let `k : K ⟶ A` be a map of simplicial sets. The images of a class of distinguished cones or
cocones in `K` form such a class in `A`, and a functor on `A` preserves the images exactly when its
restriction to `K` preserves the given class. If `k` is a categorical equivalence, then restriction
along `k` is therefore an equivalence between the quasicategories of functors which preserve the
distinguished cones or cocones. This replaces a simplicial set by a small quasicategory.

## Main definitions

* `SSet.ColimitSketch.map X k` and `SSet.ConeClass.map k W`: the images of distinguished cocones and
  cones.

## Main results

* `SSet.ColimitSketch.isRestrictionEquivalence_map`
* `SSet.conePreserving.exists_isCatEquiv_map`

## References

* J. Lurie, *Higher Topos Theory*, Section 5.3.6.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

/-- **Restriction of a categorical equivalence to full subcategories**, for a predicate `P'` which
corresponds to `P` and a map which is given by `f` on the ambient quasicategories. -/
lemma isCatEquiv_fullEnhancedSubcategory {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {f : X ⟶ Y} (hf : IsCatEquiv f) {P' : X _⦋0⦌ → Prop} {P : Y _⦋0⦌ → Prop}
    (hP : ∀ ⦃y₀ y₁ : Y _⦋0⦌⦄ (e : Edge y₀ y₁), e.IsEquivalence → P y₀ → P y₁)
    (h : ∀ x, P' x ↔ P (f.app _ x))
    {g : (X.fullEnhancedSubcategory P' : SSet) ⟶ Y.fullEnhancedSubcategory P}
    (hg : g ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ f) : IsCatEquiv g := by
  obtain rfl : P' = fun x ↦ P (f.app _ x) := funext fun x ↦ propext (h x)
  obtain rfl : g = fullEnhancedSubcategory.map f fun _ h ↦ h := by
    rw [← cancel_mono (Y.fullEnhancedSubcategory P).ι, hg, fullEnhancedSubcategory.map_ι]
  exact hf.fullEnhancedSubcategory_map P hP

variable {K A D : SSet.{u}} [D.Quasicategory]

namespace ColimitSketch

variable {ι : Type w'} {S : ι → SSet.{u}} (X : ColimitSketch S)

/-- The images of the distinguished cocones of `X` under a map `k`. -/
@[expose, simps]
def map (k : X.carrier ⟶ A) : ColimitSketch S where
  carrier := A
  rel i φ := ∃ g, X.rel i g ∧ g ≫ k = φ

omit [D.Quasicategory] in
variable {X} in
lemma isContinuous_map_iff {k : X.carrier ⟶ A} (f : A ⟶ D) :
    (X.map k).IsContinuous f ↔ X.IsContinuous (k ≫ f) := by
  refine ⟨fun h i φ hφ ↦ ?_, ?_⟩
  · rw [← Category.assoc]
    exact h i _ ⟨φ, hφ, rfl⟩
  · rintro h i _ ⟨φ, hφ, rfl⟩
    exact (congrArg IsColimitCocone (Category.assoc φ k f)).mpr (h i φ hφ)

variable {X} in
/-- A categorical equivalence `k : X ⟶ Y` is a restriction equivalence if functors on `Y` are
continuous exactly when their restrictions to `X` are continuous. -/
theorem _root_.SSet.IsWeakCategoricalEquivalence.isRestrictionEquivalence {Y : ColimitSketch S}
    {k : X.carrier ⟶ Y.carrier} (hk : IsWeakCategoricalEquivalence k)
    (h : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f ↔ X.IsContinuous (k ≫ f)) :
    IsRestrictionEquivalence X Y k D := by
  refine ⟨fun f ↦ (h f).1, isCatEquiv_fullEnhancedSubcategory (hk D) (fun F F' e he hF ↦ ?_)
    (fun F ↦ ?_) (restrictFunctors_ι k _)⟩
  · obtain ⟨F, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
    obtain ⟨F', rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F'
    rw [Equiv.apply_symm_apply] at hF ⊢
    exact (isContinuous_iff_of_isEquivalence he).1 hF
  · exact (h _).trans (Iff.of_eq (congrArg X.IsContinuous (ihomObj₀Equiv_pre_app_app k F).symm))

/-- A categorical equivalence is a restriction equivalence to the image sketch. -/
theorem isRestrictionEquivalence_map {k : X.carrier ⟶ A} (hk : IsWeakCategoricalEquivalence k) :
    IsRestrictionEquivalence X (X.map k) k D :=
  hk.isRestrictionEquivalence (Y := X.map k) isContinuous_map_iff

variable {X} in
/-- A continuous map which is a restriction equivalence for all members of `P` is universal. -/
lemma IsUniversal.of_isRestrictionEquivalence {P : ObjectProperty QCat.{u}} {B : SSet.{u}}
    {m : X.carrier ⟶ B} (hm : X.IsContinuous m)
    (h : ∀ D : QCat.{u}, P D → IsRestrictionEquivalence X (ofSSet S B) m D.obj) :
    IsUniversal P m :=
  ⟨hm, fun D hD ↦ (h D hD).choose_spec⟩

end ColimitSketch

/-- The images of the cones in `W` under a map `k`. -/
@[expose]
def ConeClass.map (k : K ⟶ A) (W : ConeClass K) : ConeClass A := fun J _ ↦
  {e | ∃ (q : J ⟶ K) (e' : (slice q) _⦋0⦌), e' ∈ W q ∧
    (slice.objEquiv e).val = (slice.objEquiv e').val ≫ k}

omit [D.Quasicategory] in
lemma preservesCones_map_iff {k : K ⟶ A} {W : ConeClass K} (f : A ⟶ D) :
    PreservesCones (W.map k) f ↔ PreservesCones W (k ≫ f) := by
  rw [preservesCones_iff_isLimitCone, preservesCones_iff_isLimitCone]
  refine ⟨fun h J q e he ↦ ?_, ?_⟩
  · have := h (q ≫ k) ((slice.map (𝟙 _) k (Category.id_comp _)).app _ e) ⟨q, e, he, by
      rw [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp]⟩
    rwa [slice.objEquiv_map_app_coe, join.map_id, Category.id_comp, Category.assoc] at this
  · rintro h J q e ⟨q', e', he', h'⟩
    rw [h', Category.assoc]
    exact h q' e' he'

/-- The functors which preserve the cones in `W` are closed under equivalences of functors. -/
lemma PreservesCones.of_isEquivalence {W : ConeClass K} {F F' : ((ihom K).obj D) _⦋0⦌}
    (e : Edge F F') (he : e.IsEquivalence) (h : PreservesCones W (ihomObj₀Equiv _ _ F)) :
    PreservesCones W (ihomObj₀Equiv _ _ F') := by
  rw [preservesCones_iff_isLimitCone] at h ⊢
  intro J q c hc
  have h₁ := h q c hc
  rw [← ihomObj₀Equiv_pre_app_app] at h₁ ⊢
  exact (isLimitCone_iff_of_isEquivalence (e.map ((pre _).app D)) (he.map _)).1 h₁

/-- **Functors which preserve the images of cones.** For a categorical equivalence `k`, restriction
along `k` is an equivalence from the functors which preserve the images of the cones in `W` to the
functors which preserve the cones in `W`. -/
theorem conePreserving.exists_isCatEquiv_map {k : K ⟶ A} (hk : IsWeakCategoricalEquivalence k)
    (W : ConeClass K) (D : SSet.{u}) [D.Quasicategory] :
    ∃ g : (conePreserving (W.map k) D : SSet) ⟶ conePreserving W D,
      g ≫ (conePreserving W D).ι = (conePreserving (W.map k) D).ι ≫ (pre k).app D ∧
        IsCatEquiv g := by
  let g : (conePreserving (W.map k) D : SSet) ⟶ conePreserving W D :=
    lift ((conePreserving (W.map k) D).ι ≫ (pre k).app D) fun F ↦ by
      have h := (preservesCones_map_iff _).1 ((mem_iff _).1 F.property)
      rwa [← ihomObj₀Equiv_pre_app_app] at h
  refine ⟨g, lift_ι _ _, isCatEquiv_fullEnhancedSubcategory (hk D)
    (fun _ _ e he ↦ PreservesCones.of_isEquivalence e he) (fun F ↦ ?_) (lift_ι _ _)⟩
  rw [preservesCones_map_iff, ihomObj₀Equiv_pre_app_app]

end SSet
