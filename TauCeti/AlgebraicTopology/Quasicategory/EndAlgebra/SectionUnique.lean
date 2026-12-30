/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.StrictExtension
public import TauCeti.AlgebraicTopology.Quasicategory.SectionTransport
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitLift

/-!
# Uniqueness of units in families of symmetric monoidal quasicategories

Let `X` be a diagram on `Fin_* × T` whose members are symmetric monoidal quasicategories. Then the
sections of the unstraightening of `X` which send all edges to coCartesian edges are the families of
units. We show that there is exactly one morphism between two such sections in the homotopy category
of sections. Hence maps from a fixed section to units which agree up to an isomorphism of the
targets are equal.

## Main results

* `SSet.sectionMonoid.exists_transposeSection_obj_eq`
* `SSet.SectionCategory.nonempty_unique_of_isCoCartesianLift`
* `SSet.SectionCategory.eq_of_agreeUpToTarget`

## References

* J. Lurie, *Higher Algebra*, Corollary 3.2.1.9.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  SSet.InfinityOperad

open scoped Prod

namespace SSet

open Functor

variable {T : Type u} [SmallCategory T] {X : FinPointed.{u} × T ⥤ SSet.{u}}
  [∀ l, Quasicategory (X.obj l)]

/-- **Families of units come from units in `Γ`.** -/
theorem sectionMonoid.exists_transposeSection_obj_eq {b' : SectionCategory X}
    (hb' : IsCoCartesianLift (weightedNerve.π X) b'.val) :
    ∃ b : LiftCategory (sectionMonoid.π X) (𝟙 _),
      IsCoCartesianLift (sectionMonoid.π X) b.val ∧ transposeSection.obj b = b' := by
  let h : nerve (FinPointed.{u} × T) ⊗ Δ[0] ⟶ X.weightedNerve := fst _ _ ≫ b'.val
  have hH : h ≫ weightedNerve.π X = fst _ _ :=
    (Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) b'.property)
  have hT (z : Δ[0] _⦋0⦌) (n : FinPointed.{u}) {t t' : T} (f : t ⟶ t') :
      (((nerve.edgeMk (𝟙 n ×ₘ f)).tensor (Edge.id z)).map h).IsCoCartesian
        (weightedNerve.π X) :=
    (hb' (nerve.edgeMk (𝟙 n ×ₘ f))).of_edge_eq rfl
  let J := sectionMap h hH hT
  have hJ : nerve T ◁ J ≫ evaluation X = reorder h :=
    (whiskerLeft_evaluation X J).trans (whiskerLeft_sectionMap_ev h hH hT)
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let b : LiftCategory (sectionMonoid.π X) (𝟙 _) := LiftCategory.of
    (CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ J)
      (by rw [Category.assoc, sectionMap_π, lift_fst])
  have hz : nerve T ◁ (CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ J) ≫
      evaluation X = sectionBase T ≫ CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ h := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hJ, whiskerLeft_lift_reorder]
  have hb : (transposeSection.obj b).val = b'.val := by
    rw [← cancel_epi (sectionBase T), sectionBase_transposeSection_obj]
    exact hz.trans (congrArg (sectionBase T ≫ ·) ((lift_fst_assoc _ _ _).trans
      (Category.id_comp _)))
  refine ⟨b, ?_, Subtype.ext hb⟩
  intro x y e
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective e
  refine markedFamily.isCoCartesian_of_forall_evalAt _ fun t ↦ ?_
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
  exact (hb' (nerve.edgeMk (g ×ₘ 𝟙 t))).of_edge_eq (sectionMap_app_edge h hH hT _ t g).symm

namespace SectionCategory

/-- **Families of units are unique**, up to a unique isomorphism. -/
theorem nonempty_unique_of_isCoCartesianLift
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X)) {b b' : SectionCategory X}
    (hb : IsCoCartesianLift (weightedNerve.π X) b.val)
    (hb' : IsCoCartesianLift (weightedNerve.π X) b'.val) : Nonempty (Unique (b ⟶ b')) := by
  have hΓ : SymmetricMonoidal (sectionMonoid.π X) := sectionMonoid.symmetricMonoidal hX
  obtain ⟨a, ha, rfl⟩ := sectionMonoid.exists_transposeSection_obj_eq hb
  obtain ⟨a', ha', rfl⟩ := sectionMonoid.exists_transposeSection_obj_eq hb'
  obtain ⟨h⟩ := LiftCategory.nonempty_unique_of_isUnit a a' ha fun _ _ e _ ↦ ha' e
  refine ⟨⟨⟨sectionMonoid.transposeSection.map h.default⟩, fun φ ↦ ?_⟩⟩
  obtain ⟨c, ψ, -, hψ⟩ := sectionMonoid.exists_transposeSection_map_eq hb' φ
  obtain rfl : c = a' := sectionMonoid.transposeSection_obj_injective
    (congrArg (fun f : Arrow _ ↦ f.right.val) hψ)
  exact (Arrow.mk_injective _ _ hψ).symm.trans (congrArg _ (h.uniq ψ))

/-- Maps to a family of units which agree up to an isomorphism of the targets are equal. -/
theorem eq_of_agreeUpToTarget
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X)) {c b : SectionCategory X}
    (hb : IsCoCartesianLift (weightedNerve.π X) b.val) {φ φ' : c ⟶ b}
    (h : AgreeUpToTarget φ φ') : φ = φ' := by
  obtain ⟨_, θ, h⟩ := h
  obtain ⟨hu⟩ := nonempty_unique_of_isCoCartesianLift hX hb hb
  have hθ : θ.hom = 𝟙 _ := (hu.uniq _).trans (hu.uniq _).symm
  simpa [hθ] using h

/-- Two maps from a section to families of units agree up to an isomorphism of the targets if they
are identified by some map of the targets. -/
theorem agreeUpToTarget_of_comp_eq
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X)) {c b b' : SectionCategory X}
    (hb : IsCoCartesianLift (weightedNerve.π X) b.val)
    (hb' : IsCoCartesianLift (weightedNerve.π X) b'.val) (φ : c ⟶ b) (θ : b ⟶ b') :
    AgreeUpToTarget φ (φ ≫ θ) := by
  obtain ⟨h₁⟩ := nonempty_unique_of_isCoCartesianLift hX hb hb
  obtain ⟨h₂⟩ := nonempty_unique_of_isCoCartesianLift hX hb' hb'
  obtain ⟨h₃⟩ := nonempty_unique_of_isCoCartesianLift hX hb' hb
  have : IsIso θ := ⟨h₃.default, (h₁.uniq _).trans (h₁.uniq _).symm,
    (h₂.uniq _).trans (h₂.uniq _).symm⟩
  exact .comp_isIso φ θ

end SectionCategory

end SSet

end
