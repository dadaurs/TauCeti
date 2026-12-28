/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Opposite
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Product
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Currying
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Op
import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone

/-!
# Functors of two variables which preserve limit cones

Let `W₁` and `W₂` be classes of cones in `K` and `L`. The cones of `W₁` at the vertices of `L`,
together with the cones of `W₂` at the vertices of `K`, form a class of cones in `K ⊗ L`. The
functors that preserve them are the functors of two variables which preserve the given cones in each
variable, and they are the same as the functors from `L` to the quasicategory of functors
`K ⟶ C` which preserve the cones in `W₁`, that preserve the cones in `W₂`.

## Main definitions

* `SSet.ConeClass.prod W₁ W₂`: the class of cones in `K ⊗ L`.

## Main results

* `SSet.preservesCones_prod_iff`: preservation of cones in each variable.
* `SSet.ColimitSketch.isContinuous_ofCones_prod_iff`: the corresponding colimit sketch is the product
  of the sketches of `W₁` and `W₂`.
* `SSet.conePreserving.nonempty_iso_prod`: currying.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet

section

variable {K L C D : SSet.{u}}

/-- The class of cones in `K ⊗ L` consisting of the cones of `W₁` at vertices of `L` and the cones
of `W₂` at vertices of `K`. -/
@[expose]
def ConeClass.prod (W₁ : ConeClass K) (W₂ : ConeClass L) : ConeClass (K ⊗ L) := fun J _ ↦
  {e | (∃ (q : J ⟶ K) (e' : (slice q) _⦋0⦌) (_ : e' ∈ W₁ q) (l : L _⦋0⦌),
      (slice.objEquiv e).val = (slice.objEquiv e').val ≫ lift (𝟙 _) (const l)) ∨
    ∃ (q : J ⟶ L) (e' : (slice q) _⦋0⦌) (_ : e' ∈ W₂ q) (k : K _⦋0⦌),
      (slice.objEquiv e).val = (slice.objEquiv e').val ≫ lift (const k) (𝟙 _)}

variable {W₁ : ConeClass K} {W₂ : ConeClass L}

/-- The shapes of the cones in the product are those of the cones in the factors. -/
lemma ConeClass.nonempty_of_prod {J : SSet.{u}} {q : J ⟶ K ⊗ L} (h : (W₁.prod W₂ q).Nonempty) :
    (∃ q' : J ⟶ K, (W₁ q').Nonempty) ∨ ∃ q' : J ⟶ L, (W₂ q').Nonempty := by
  obtain ⟨e, ⟨q', e', h, -⟩ | ⟨q', e', h, -⟩⟩ := h
  exacts [.inl ⟨q', e', h⟩, .inr ⟨q', e', h⟩]

/-- **Preservation of cones in each variable.** -/
theorem preservesCones_prod_iff (g : K ⊗ L ⟶ C) : PreservesCones (W₁.prod W₂) g ↔
    (∀ l, PreservesCones W₁ (lift (𝟙 _) (const l) ≫ g)) ∧
      ∀ k, PreservesCones W₂ (lift (const k) (𝟙 _) ≫ g) := by
  simp only [preservesCones_iff_isLimitCone]
  refine ⟨fun h ↦ ⟨fun l J q e he ↦ ?_, fun k J q e he ↦ ?_⟩, fun ⟨h₁, h₂⟩ J q e he ↦ ?_⟩
  · have := h _ (slice.objEquiv.symm ⟨(slice.objEquiv e).val ≫ lift (𝟙 _) (const l), rfl⟩)
      (.inl ⟨q, e, he, l, by rw [Equiv.apply_symm_apply]⟩)
    rwa [Equiv.apply_symm_apply, Category.assoc] at this
  · have := h _ (slice.objEquiv.symm ⟨(slice.objEquiv e).val ≫ lift (const k) (𝟙 _), rfl⟩)
      (.inr ⟨q, e, he, k, by rw [Equiv.apply_symm_apply]⟩)
    rwa [Equiv.apply_symm_apply, Category.assoc] at this
  · obtain ⟨q', e', he', l, h⟩ | ⟨q', e', he', k, h⟩ := he
    · rw [h, Category.assoc]
      exact h₁ l q' e' he'
    · rw [h, Category.assoc]
      exact h₂ k q' e' he'

/-- Isomorphic quasicategories have isomorphic quasicategories of functors which preserve cones. -/
lemma conePreserving.nonempty_iso_of_iso (e : C ≅ D) :
    Nonempty ((conePreserving W₁ C : SSet) ≅ conePreserving W₁ D) := by
  have he : (MorphismProperty.monomorphisms SSet.{u}).rlp e.hom :=
    MorphismProperty.of_isIso (MorphismProperty.monomorphisms SSet.{u}).rlp e.hom
  exact ⟨Subcomplex.eqToIso conePreserving.eq_fullEnhancedSubcategory ≪≫
    fullEnhancedSubcategory.isoOfIso ((ihom K).mapIso e) (fun F ↦ by
      rw [Functor.mapIso_hom, ihomObj₀Equiv_ihom_map_app]
      exact (PreservesCones.comp_iff_of_rlp he).symm) ≪≫
    Subcomplex.eqToIso conePreserving.eq_fullEnhancedSubcategory.symm⟩

end

section

variable {K L C D : SSet.{w + 1}} {W₁ : ConeClass K} {W₂ : ConeClass L}
  (h₁ : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K), (W₁ q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
  (h₂ : ∀ ⦃J : SSet.{w + 1}⦄ (q : J ⟶ L), (W₂ q).Nonempty → Small.{w} (Σ n : ℕ, J _⦋n⦌))
include h₁ h₂

/-- The cones in the product are small. -/
lemma ConeClass.small_of_prod ⦃J : SSet.{w + 1}⦄ (q : J ⟶ K ⊗ L) (h : (W₁.prod W₂ q).Nonempty) :
    Small.{w} (Σ n : ℕ, J _⦋n⦌) := by
  obtain ⟨q', h⟩ | ⟨q', h⟩ := ConeClass.nonempty_of_prod h
  exacts [h₁ q' h, h₂ q' h]

/-- The colimit sketch of the product of two classes of cones has the same continuous functors as
the product of the colimit sketches. -/
theorem ColimitSketch.isContinuous_ofCones_prod_iff (f : K.op ⊗ L.op ⟶ D) :
    ((ColimitSketch.ofCones W₁).prod (.ofCones W₂)).IsContinuous f ↔
      (ColimitSketch.ofCones (W₁.prod W₂)).IsContinuous f := by
  refine (isContinuous_prod_iff (Z := .ofCones W₁) (X := .ofCones W₂) f).trans ?_
  refine Iff.trans ?_ (isContinuous_ofCones_iff (ConeClass.small_of_prod h₁ h₂)
    (K := K ⊗ L) f).symm
  rw [preservesCones_prod_iff]
  exact and_congr
    (opObjEquiv.symm.forall_congr_left.trans (forall_congr' fun x ↦ isContinuous_ofCones_iff h₁ _))
    (opObjEquiv.symm.forall_congr_left.trans (forall_congr' fun x ↦ isContinuous_ofCones_iff h₂ _))

/-- **Currying.** The functors of two variables which preserve cones in each variable are the
functors in the second variable, preserving cones, to the quasicategory of functors in the first
variable which preserve cones. -/
theorem conePreserving.nonempty_iso_prod [C.Quasicategory]
    (hC : HasColimitsOfShapes smallShape.{w, w + 1} C.op) :
    Nonempty ((conePreserving (W₁.prod W₂) C : SSet) ≅
      conePreserving W₂ (conePreserving W₁ C : SSet)) := by
  let Z := ColimitSketch.ofCones W₁
  let X := ColimitSketch.ofCones W₂
  let ε : C ≅ C.op.op := (opFunctorCompOpFunctorIso.app C).symm
  have h : (Z.prod X).functors C.op = (ColimitSketch.ofCones (W₁.prod W₂)).functors C.op :=
    congrArg (fullEnhancedSubcategory _) (funext fun F ↦
      propext (ColimitSketch.isContinuous_ofCones_prod_iff h₁ h₂ _))
  obtain ⟨a⟩ := conePreserving.nonempty_iso_of_iso (W₁ := W₁.prod W₂) ε
  obtain ⟨b⟩ := conePreserving.nonempty_iso_of_iso (W₁ := W₁) ε
  obtain ⟨c⟩ := conePreserving.nonempty_iso_of_iso (W₁ := W₂)
    ((ColimitSketch.functorsOfConesIso C.op h₁) ≪≫ b.symm)
  exact ⟨a ≪≫ (ColimitSketch.functorsOfConesIso C.op (ConeClass.small_of_prod h₁ h₂)).symm ≪≫
    opFunctor.mapIso (Subcomplex.eqToIso h.symm ≪≫ ColimitSketch.curryIso Z X hC) ≪≫
      ColimitSketch.functorsOfConesIso _ h₂ ≪≫ c⟩

end

end SSet
