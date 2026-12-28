/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.OppositeProduct
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Limit
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumSheaves

/-!
# Families of functors which preserve cones

Let `K` and `L` be simplicial sets with classes of cones `W₁` and `W₂`, and let `C` be a
quasicategory. A family of functors `K ⟶ C` which preserve the cones in `W₁`, parametrized by `L`,
is a functor of two variables `K ⊗ L ⟶ C`. We show that the family preserves the cones in `W₂`
exactly when the functor of two variables preserves cones in each variable, and that this identifies
the families with the functors which preserve cones in the first variable.

In contrast to `SSet.conePreserving.nonempty_iso_prod`, the identification is given by one functor
which does not depend on `W₂`.

## Main definitions

* `SSet.conePreserving.uncurryι L C W₁`: the functor from `Fun(L, Fun^{W₁}(K, C))` to
  `Fun(K ⊗ L, C)`.

## Main results

* `SSet.conePreserving.preservesCones_iff_forall_evalAt`: preservation of cones by a functor to
  `Fun^W(K, C)` is tested objectwise.
* `SSet.conePreserving.preservesCones_uncurryι_iff`: preservation of cones in both variables.
* `SSet.conePreserving.exists_iso_uncurryι`: the image of `uncurryι`.

## References

* J. Lurie, *Higher Topos Theory*, §5.1.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.conePreserving

variable {K L C : SSet.{u}} {W₁ : ConeClass K} {W₂ : ConeClass L}

/-- The inclusion of `Fun^W(K, C)` in all functors preserves and reflects the limit cones over
diagrams whose shape has limits in `C`. -/
lemma isLimit_map_ι_iff [C.Quasicategory] {J : SSet.{u}}
    (hC : ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c) (q : J ⟶ (conePreserving W₁ C : SSet))
    (e : (slice q) _⦋0⦌) :
    slice.IsLimit (q ≫ (conePreserving W₁ C).ι)
      ((slice.map (𝟙 J) (conePreserving W₁ C).ι (Category.id_comp _)).app _ e) ↔
        slice.IsLimit q e := by
  obtain ⟨c, hc, hP⟩ := exists_isLimit_ι hC q
  exact slice.isLimit_map_fullEnhancedSubcategory_ι_iff
    (fun F ↦ PreservesCones W₁ (ihomObj₀Equiv K C F)) q c hc hP e

/-- A functor to `Fun^W(K, C)` preserves cones if and only if its composites with the evaluations at
the vertices of `K` do, provided that `C` has the limits in question. -/
theorem preservesCones_iff_forall_evalAt [C.Quasicategory]
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ L), (W₂ q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c)
    (f : L ⟶ (conePreserving W₁ C : SSet)) :
    PreservesCones W₂ f ↔ ∀ k, PreservesCones W₂ (f ≫ (conePreserving W₁ C).ι ≫ evalAt k C) := by
  have h := SSet.preservesCones_iff_forall_evalAt hW (f ≫ (conePreserving W₁ C).ι)
  simp only [Category.assoc] at h
  rw [← h, preservesCones_iff, preservesCones_iff]
  refine forall₂_congr fun J q ↦ forall₂_congr fun e he ↦ ?_
  rw [← isLimit_map_ι_iff (hW q ⟨e, he⟩)]
  refine slice.isLimit_iff_of_val_eq ?_
  rw [slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe, slice.objEquiv_map_app_coe]
  simp

variable (W₁ L C) in
/-- A family of functors `K ⟶ C` which preserve the cones in `W₁`, parametrized by `L`, as a functor
of two variables. -/
@[expose]
noncomputable def uncurryι : (ihom L).obj (conePreserving W₁ C : SSet) ⟶ (ihom (K ⊗ L)).obj C :=
  (ihom L).map (conePreserving W₁ C).ι ≫ (ihomCurryIso K L C).inv

/-- The vertices of the image of `uncurryι` are obtained by uncurrying. -/
lemma ihomObj₀Equiv_uncurryι (F : ((ihom L).obj (conePreserving W₁ C : SSet)) _⦋0⦌) :
    ihomObj₀Equiv _ _ ((uncurryι L C W₁).app _ F) =
      uncurry (ihomObj₀Equiv _ _ F ≫ (conePreserving W₁ C).ι) := by
  rw [← curry_eq_iff, ← ihomObj₀Equiv_ihomCurry_app, ← ihomObj₀Equiv_ihom_map_app,
    ← ihomCurryIso_hom, uncurryι, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

instance [C.Quasicategory] : IsFullyFaithful (uncurryι L C W₁) := by
  have : IsFullyFaithful ((ihom L).map (conePreserving W₁ C).ι) :=
    isFullyFaithful_ihom_map_fullEnhancedSubcategory_ι _
  exact inferInstanceAs (IsFullyFaithful (_ ≫ _))

/-- Restricting an uncurried functor to a vertex of the second factor. -/
private lemma uncurry_vertex (G : L ⟶ (ihom K).obj C) (l : L _⦋0⦌) :
    CartesianMonoidalCategory.lift (𝟙 K) (const l) ≫ uncurry G =
      ihomObj₀Equiv K C (G.app _ l) :=
  (ihomObj₀Equiv_app _ _).symm

/-- **Preservation of cones in both variables.** -/
theorem preservesCones_uncurryι_iff [C.Quasicategory]
    (hW : ∀ ⦃J : SSet.{u}⦄ (q : J ⟶ L), (W₂ q).Nonempty → ∀ p : J ⟶ C, ∃ c, slice.IsLimit p c)
    (F : ((ihom L).obj (conePreserving W₁ C : SSet)) _⦋0⦌) :
    PreservesCones (W₁.prod W₂) (ihomObj₀Equiv _ _ ((uncurryι L C W₁).app _ F)) ↔
      PreservesCones W₂ (ihomObj₀Equiv _ _ F) := by
  rw [ihomObj₀Equiv_uncurryι, preservesCones_prod_iff, preservesCones_iff_forall_evalAt hW]
  have h (k : K _⦋0⦌) : CartesianMonoidalCategory.lift (const k) (𝟙 L) ≫
      uncurry (ihomObj₀Equiv _ _ F ≫ (conePreserving W₁ C).ι) =
        ihomObj₀Equiv _ _ F ≫ (conePreserving W₁ C).ι ≫ evalAt k C := by
    rw [← curry_evalAt, curry_uncurry, Category.assoc]
  simp only [h]
  refine and_iff_right fun l ↦ ?_
  have := (mem_iff _).1 ((ihomObj₀Equiv _ _ F).app _ l).property
  exact (congrArg (PreservesCones W₁) (uncurry_vertex _ l)).mpr this

variable (W₁ L C) in
/-- **The image of `uncurryι`.** The families of functors which preserve the cones in `W₁` are the
functors of two variables which preserve these cones in the first variable. -/
theorem exists_iso_uncurryι [C.Quasicategory] :
    ∃ e : (ihom L).obj (conePreserving W₁ C : SSet) ≅ conePreserving (W₁.prod (L := L) ⊥) C,
      e.hom ≫ (conePreserving (W₁.prod (L := L) ⊥) C).ι = uncurryι L C W₁ := by
  have h₁ (F : ((ihom L).obj (conePreserving W₁ C : SSet)) _⦋0⦌) :
      PreservesCones (W₁.prod (L := L) ⊥) (ihomObj₀Equiv _ _ ((uncurryι L C W₁).app _ F)) :=
    (preservesCones_uncurryι_iff (W₂ := ⊥) (fun _ _ ⟨_, h⟩ ↦ False.elim h) F).2
      ((preservesCones_iff _ _).2 fun _ _ _ h ↦ False.elim h)
  obtain ⟨g, hg⟩ : ∃ g : (conePreserving (W₁.prod (L := L) ⊥) C : SSet) ⟶
      (ihom L).obj (conePreserving W₁ C : SSet), g ≫ (ihom L).map (conePreserving W₁ C).ι =
        (conePreserving (W₁.prod (L := L) ⊥) C).ι ≫ (ihomCurryIso K L C).hom :=
    exists_lift_ihom_fullEnhancedSubcategory
    (P := fun F ↦ PreservesCones W₁ (ihomObj₀Equiv K C F))
    ((conePreserving (W₁.prod (L := L) ⊥) C).ι ≫ (ihomCurryIso K L C).hom) fun F l ↦ by
      have h := ((preservesCones_prod_iff _).1 ((mem_iff _).1 F.property)).1 l
      rw [NatTrans.comp_app_apply, ihomCurryIso_hom, ihomObj₀Equiv_ihomCurry_app, ← uncurry_vertex,
        uncurry_curry]
      exact h
  have : (ihom L).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction _)
  have : Mono (uncurryι L C W₁) := inferInstanceAs (Mono (_ ≫ _))
  have hg' : g ≫ uncurryι L C W₁ = (conePreserving (W₁.prod (L := L) ⊥) C).ι := by
    rw [uncurryι, reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]
  refine ⟨⟨lift _ h₁, g, ?_, ?_⟩, lift_ι _ _⟩
  · rw [← cancel_mono (uncurryι L C W₁), Category.assoc, hg', lift_ι, Category.id_comp]
  · rw [← cancel_mono (conePreserving (W₁.prod (L := L) ⊥) C).ι, Category.assoc, lift_ι, hg',
      Category.id_comp]

end SSet.conePreserving
