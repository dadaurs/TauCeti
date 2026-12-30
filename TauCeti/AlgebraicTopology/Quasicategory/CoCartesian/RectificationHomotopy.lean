/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Rectification
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.EquivalentEdges
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeightedHom

/-!
# Rectification of functors under a diagram, up to equivalence

Let `m : V ⟶ M` and `f : V ⟶ X` be natural transformations between diagrams of quasicategories, and
let `G : ∫ M ⟶ ∫ X` be a functor over the nerve of the index category which preserves coCartesian
edges. Suppose that `∫ m ≫ G` and `∫ f` are equivalent. We show that `G` is equivalent to a natural
transformation under `V` after replacing `M` by a levelwise equivalent diagram under `V`. This
extends `SSet.exists_rectification`, where `m` is a monomorphism and the equivalence is an equality.

## Main results

* `CategoryTheory.Functor.weightedNerve.mono_map`: the weighted nerve preserves monomorphisms.
* `SSet.exists_mono_isLevelwiseEquivalence`: factorization of natural transformations.
* `SSet.CoCartesianFunctor.exists_homotopy_extension`: the homotopy extension property.
* `SSet.exists_rectification_of_homotopy`

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open CategoryTheory.Functor CategoryTheory.Functor.weightedNerve

/-- The weighted nerve sends levelwise monomorphisms to monomorphisms. -/
theorem CategoryTheory.Functor.weightedNerve.mono_map {B : Type u} [Category.{v} B]
    {Φ Ψ : B ⥤ SSet.{max u v}} (α : Φ ⟶ Ψ) (hα : ∀ b, Mono (α.app b)) :
    Mono (weightedNerve.map α) := by
  have h := isPullback_map (a₁ := 𝟙 Φ) (a₂ := 𝟙 Φ) (β₁ := α) (β₂ := α)
    fun b ↦ IsKernelPair.id_of_mono (α.app b)
  rw [weightedNerve.map_id] at h
  exact IsKernelPair.mono_of_isIso_fst h

namespace SSet

variable {C : Type u} [SmallCategory C] {V M X : C ⥤ SSet.{u}}

/-- A natural transformation between diagrams of quasicategories is a levelwise monomorphism
followed by a levelwise equivalence. -/
theorem exists_mono_isLevelwiseEquivalence [∀ c, Quasicategory (M.obj c)] (m : V ⟶ M) :
    ∃ (M' : C ⥤ SSet.{u}) (i : V ⟶ M') (p : M' ⟶ M), (∀ c, Mono (i.app c)) ∧
      IsLevelwiseEquivalence p ∧ i ≫ p = m := by
  let d := MorphismProperty.factorizationData
    ((MorphismProperty.monomorphisms SSet.{u}).functorCategory C)
    (modelCategoryQuillen.I.rlp.functorCategory C) m
  have hp (c : C) : (MorphismProperty.monomorphisms SSet.{u}).rlp (d.p.app c) := by
    rw [rlp_monomorphisms]
    exact d.hp c
  have h (c : C) : Quasicategory (d.Z.obj c) :=
    have : InnerFibration (d.p.app c) :=
      (CategoricalFibration.of_rlp_monomorphisms (hp c)).toInnerFibration
    quasicategory_of_innerFibration (d.p.app c)
  exact ⟨d.Z, d.i, d.p, d.hi, ⟨h, inferInstance, fun c ↦ .of_rlp_monomorphisms (hp c)⟩, d.fac⟩

/-- A map which is equivalent to a coCartesian functor preserves coCartesian edges. -/
lemma CoCartesianFunctor.isCoCartesian_map_of_homotopy {Y Z S : SSet.{u}} [S.Quasicategory]
    {q : Y ⟶ S} {p : Z ⟶ S} [CoCartesianFibration p] (G : CoCartesianFunctor q p) {g : Y ⟶ Z}
    (H : Homotopy G.hom g) (hH : ∀ x, (H.component x).IsEquivalence) {x y : Y _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian q) : (e.map g).IsCoCartesian p :=
  have := quasicategory_of_innerFibration p
  (G.isCoCartesian_map e he).of_comp_eq_comp (hH x) (hH y) (H.homMk_component_naturality e)

/-- **Homotopy extension for coCartesian functors.** An equivalence from the restriction of `G` to
a simplicial subset to another map extends to an equivalence of coCartesian functors. -/
theorem CoCartesianFunctor.exists_homotopy_extension {A Y Z S : SSet.{u}} [S.Quasicategory]
    {q : Y ⟶ S} {p : Z ⟶ S} [CoCartesianFibration p] (G : CoCartesianFunctor q p) (i : A ⟶ Y)
    [Mono i] {g : A ⟶ Z} (H : Homotopy (i ≫ G.hom) g) (hH : H.h ≫ p = fst _ _ ≫ i ≫ q)
    (hH' : ∀ x, (H.component x).IsEquivalence) :
    ∃ (G' : CoCartesianFunctor q p) (K : Homotopy G.hom G'.hom), i ≫ G'.hom = g ∧
      K.h ≫ p = fst _ _ ≫ q ∧ (∀ x, (K.component x).IsEquivalence) ∧ i ▷ _ ≫ K.h = H.h := by
  obtain ⟨K, hK, hK₀, hKp, hKc⟩ := CoCartesianFibration.exists_lift_homotopy_extension p i G.hom
    (fst _ _ ≫ q) (by rw [← Category.assoc, ι₀_fst, Category.id_comp, G.hom_comp]) H.h H.h₀
    (by rw [hH, whiskerRight_fst_assoc]) fun x ↦ ((hH' x).isCoCartesian p).of_edge_eq
      (H.component_edge x)
  let L : Homotopy G.hom (ι₁ ≫ K) := .mk' K hK₀ rfl
  have hL (x) : (L.component x).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ p).2
      ⟨(hKc x).of_edge_eq (L.component_edge x).symm, ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (q.app _ x))
    rw [Edge.map_edge, L.component_edge, ← yonedaEquiv_comp, Homotopy.mk'_h, Category.assoc, hKp,
      lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  exact ⟨⟨ι₁ ≫ K, by rw [Category.assoc, hKp, ← Category.assoc, ι₁_fst, Category.id_comp],
    fun e he ↦ G.isCoCartesian_map_of_homotopy L hL e he⟩, L, by
      change i ≫ ι₁ ≫ K = g
      rw [← ι₁_comp_assoc, hK, H.h₁], hKp, hL, hK⟩

variable [∀ c, Quasicategory (V.obj c)] [∀ c, Quasicategory (M.obj c)]
  [∀ c, Quasicategory (X.obj c)]

/-- **Rectification up to equivalence.** Let `G : ∫ M ⟶ ∫ X` be a functor over the nerve of `C`
which preserves coCartesian edges, and let `m : V ⟶ M` and `f : V ⟶ X` be natural transformations
with an equivalence `χ : ∫ m ≫ G ⟶ ∫ f` over the nerve of `C`. Then there are a diagram `P` under
`V`, a levelwise equivalence `p : P ⟶ M` under `V` and a natural transformation `g : P ⟶ X` under
`V`, such that `∫ p ≫ G` is equivalent to `∫ g`. The equivalence is a composite of two equivalences
over the nerve of `C`, whose restrictions to `∫ V` are `χ` and a constant homotopy. -/
theorem exists_rectification_of_homotopy (m : V ⟶ M) (f : V ⟶ X)
    (G : CoCartesianFunctor (π M) (π X))
    (χ : Homotopy (weightedNerve.map m ≫ G.hom) (weightedNerve.map f))
    (hχ : χ.h ≫ π X = fst _ _ ≫ π V) (hχ' : ∀ x, (χ.component x).IsEquivalence) :
    ∃ (P : C ⥤ SSet.{u}) (v : V ⟶ P) (p : P ⟶ M) (g : P ⟶ X), IsLevelwiseEquivalence p ∧
      v ≫ p = m ∧ v ≫ g = f ∧
      ∃ (G' : P.weightedNerve ⟶ X.weightedNerve) (H₁ : Homotopy (weightedNerve.map p ≫ G.hom) G')
        (H₂ : Homotopy G' (weightedNerve.map g)),
        (H₁.h ≫ π X = fst _ _ ≫ π P ∧ (∀ x, (H₁.component x).IsEquivalence) ∧
          weightedNerve.map v ▷ _ ≫ H₁.h = χ.h) ∧
        H₂.h ≫ π X = fst _ _ ≫ π P ∧ (∀ x, (H₂.component x).IsEquivalence) ∧
          weightedNerve.map v ▷ _ ≫ H₂.h = fst _ _ ≫ weightedNerve.map f := by
  obtain ⟨M', i, r, hi, hr, rfl⟩ := exists_mono_isLevelwiseEquivalence m
  have : ∀ c, Quasicategory (M'.obj c) := hr.1
  have := weightedNerve.mono_map i hi
  let χ' : Homotopy (weightedNerve.map i ≫ ((mapCoCartesianFunctor r).comp G).hom)
      (weightedNerve.map f) := .mk' χ.h (χ.h₀.trans (by
        rw [CoCartesianFunctor.comp_hom, mapCoCartesianFunctor_hom, weightedNerve.map_comp,
          Category.assoc])) χ.h₁
  obtain ⟨G', K, hG', hK, hK', hK''⟩ := ((mapCoCartesianFunctor r).comp G).exists_homotopy_extension
    (weightedNerve.map i) χ' (by rw [Homotopy.mk'_h, hχ, map_π]) fun x ↦ (hχ' x).of_edge_eq (by
      rw [Homotopy.component_edge, Homotopy.component_edge]
      rfl)
  obtain ⟨P, v, p, g, hp, hv, hv', H, hH, hH', hH''⟩ := exists_rectification i f G' hG'
  have hKp : (K.precomp (weightedNerve.map p)).h = weightedNerve.map p ▷ _ ≫ K.h :=
    Homotopy.precomp_h _ _
  let H₁ : Homotopy (weightedNerve.map (p ≫ r) ≫ G.hom) (weightedNerve.map p ≫ G'.hom) :=
    .mk' (weightedNerve.map p ▷ _ ≫ K.h) (by
      rw [ι₀_comp_assoc, K.h₀, CoCartesianFunctor.comp_hom, mapCoCartesianFunctor_hom,
        weightedNerve.map_comp, Category.assoc]) (by rw [ι₁_comp_assoc, K.h₁])
  refine ⟨P, v, p ≫ r, g, hp.comp hr, by rw [reassoc_of% hv], hv', _, H₁, H,
    ⟨?_, fun x ↦ (hK' ((weightedNerve.map p).app _ x)).of_edge_eq ?_, ?_⟩, hH, hH', hH''⟩
  · rw [Homotopy.mk'_h, Category.assoc, hK, whiskerRight_fst_assoc, map_π]
  · rw [← Homotopy.component_precomp, Homotopy.component_edge, Homotopy.component_edge, hKp]
    rfl
  · rw [Homotopy.mk'_h, ← comp_whiskerRight_assoc, ← weightedNerve.map_comp, hv, hK'']
    rfl

end SSet
