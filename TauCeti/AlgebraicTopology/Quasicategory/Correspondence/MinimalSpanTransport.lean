/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MinimalSpanLegs
import TauCeti.AlgebraicTopology.Quasicategory.Isom
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Equalizer

/-!
# Transport of a family of arrows along an equivalence of sources

The right lifting property of evaluation on equivalences extends the
equivalence prescribed at the source together with the identity at the
target. This produces a family over a cylinder, with strict equations on
the original family and on both endpoint families.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Simplicial Opposite MorphismProperty

namespace SSet.corr.spanAnima

variable {C D K : SSet.{u}} {x : C _⦋0⦌}

/-- Lift a family of arrows with both endpoint lifts prescribed. -/
lemma lift_endpoints {p : C ⟶ D} (hp : (monomorphisms SSet.{u}).rlp p)
    (l : Δ[1] ⊗ K ⟶ D) {a b : K ⟶ C} (ha : a ≫ p = endpoint 0 l)
    (hb : b ≫ p = endpoint 1 l) :
    ∃ f : Δ[1] ⊗ K ⟶ C, f ≫ p = l ∧ endpoint 0 f = a ∧ endpoint 1 f = b := by
  let u := uncurry (pathEndpoints a b)
  have hu₀ : boundary.ι 1 ▷ K ≫ u = snd _ _ ≫ a := pathEndpoints_face a b 1
  have hu₁ : boundary.ι 0 ▷ K ≫ u = snd _ _ ≫ b := pathEndpoints_face a b 0
  have := hp (∂Δ[1].ι ▷ K) (monomorphisms.infer_property _)
  have sq : CommSq u (∂Δ[1].ι ▷ K) p l := by
    constructor
    apply boundary.hom_ext_whiskerRight
    intro i
    rw [← comp_whiskerRight_assoc (boundary.ι i), boundary.ι_ι, face_endpoint]
    fin_cases i
    · change boundary.ι 0 ▷ K ≫ u ≫ p = snd _ _ ≫ endpoint 1 l
      rw [← Category.assoc, hu₁, Category.assoc, hb]
    · change boundary.ι 1 ▷ K ≫ u ≫ p = snd _ _ ≫ endpoint 0 l
      rw [← Category.assoc, hu₀, Category.assoc, ha]
  refine ⟨sq.lift, sq.fac_right, ?_, ?_⟩
  · have w := boundary.ι 1 ▷ K ≫= sq.fac_left
    rw [hu₀, ← comp_whiskerRight_assoc, boundary.ι_ι, face_endpoint] at w
    have h := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫= w
    rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp] at h
    exact h
  · have w := boundary.ι 0 ▷ K ≫= sq.fac_left
    rw [hu₁, ← comp_whiskerRight_assoc, boundary.ι_ι, face_endpoint] at w
    have h := lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫= w
    rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp] at h
    exact h

private lemma range_curry {r : Δ[1] ⊗ K ⟶ C} (hr : Subcomplex.range r ≤ C.core) :
    Subcomplex.range (curry r) ≤ isom C := by
  rw [range_le_isom_iff]
  intro k
  rw [ihomObj₀Equiv_app, uncurry_curry]
  exact (range_le_core_iff _).mp ((Subfunctor.range_comp_le _ _).trans hr) _

private lemma uncurry_endpoints (f : Δ[1] ⊗ K ⟶ (ihom Δ[1]).obj C) (i : Fin 2) :
    endpoint i (lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫
      uncurry f : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ C) =
      (β_ K Δ[1]).hom ≫ uncurry (endpoint i f) := by
  rw [endpoint, endpoint, uncurry_natural_left]
  ext n z
  rfl

/-- Move the source of a family of arrows, keeping its target strictly fixed. -/
theorem transport [Quasicategory C] (l r : Δ[1] ⊗ K ⟶ C)
    (h : endpoint 0 l = endpoint 0 r) (hx : endpoint 1 l = const x)
    (hr : Subcomplex.range r ≤ C.core) :
    ∃ t : Δ[1] ⊗ (K ⊗ Δ[1]) ⟶ C, Δ[1] ◁ ι₀ ≫ t = l ∧
      endpoint 0 t = (β_ K Δ[1]).hom ≫ r ∧ endpoint 1 t = const x := by
  have hc : Subcomplex.range (const x : Δ[1] ⊗ K ⟶ C) ≤ C.core := by
    rw [range_le_core_iff]
    intro _
    exact Edge.isEquivalence_mk'_map_of_eq x (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) rfl
  let a := Subcomplex.lift (curry r) (range_curry hr)
  let b := Subcomplex.lift (curry (const x : Δ[1] ⊗ K ⟶ C)) (range_curry hc)
  let p := (isom C).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) C
  have ha : a ≫ p = endpoint 0 l := by
    rw [show p = _ from rfl, ← Category.assoc, Subcomplex.lift_ι, curry_evalAt, h]
    rfl
  have hb : b ≫ p = endpoint 1 l := by
    rw [show p = _ from rfl, ← Category.assoc, Subcomplex.lift_ι, curry_evalAt,
      comp_const, hx]
  obtain ⟨g, hg, hg₀, hg₁⟩ := lift_endpoints (isom.rlp_evalAt 0) l ha hb
  let q := g ≫ (isom C).ι
  refine ⟨lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫ uncurry q, ?_, ?_, ?_⟩
  · have w : endpoint 0 (uncurry q) = l := by
      rw [endpoint, ← curry_evalAt, curry_uncurry]
      unfold q
      rw [Category.assoc, hg]
    exact w
  · rw [uncurry_endpoints, endpoint_postcomp, hg₀, Subcomplex.lift_ι, uncurry_curry]
  · rw [uncurry_endpoints, endpoint_postcomp, hg₁, Subcomplex.lift_ι, uncurry_curry,
      comp_const]

end SSet.corr.spanAnima
