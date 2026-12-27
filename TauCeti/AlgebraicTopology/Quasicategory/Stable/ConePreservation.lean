/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConePreservation
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopOpposite
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.SpectrumObjects
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.Stable.LoopCriterion

/-!
# Sheaves with values in a stable quasicategory

Let `C` be a stable quasicategory. For every simplicial set `K` the quasicategory `Fun(K, C)` is
stable, and so is its full subcategory `Fun^W(K, C)` of the maps that send the cones in a class `W`
to limit cones (`SSet.conePreserving`). For the cones given by the covers, or by the hypercovers, of
a site this is the statement that sheaves, or hypersheaves, with values in `C` form a stable
quasicategory.

For the proof one has to show that looping is an equivalence of `Fun^W(K, C)`. A loop square in
`Fun(K, C)` is a map from `K` to the loop squares in `C`. The two functors taking a loop square in
`C` to its vertices `(0, 0)` and `(1, 1)` are trivial fibrations, so they preserve and reflect
limit cones. Hence the vertex `(1, 1)` of a loop square in `Fun(K, C)` lies in `Fun^W(K, C)` if the
vertex `(0, 0)` does.

## Main results

* `SSet.IsLoopSq.comp_evalAt`: evaluation at a vertex preserves loop squares.
* `SSet.isStable_ihom`: `Fun(K, C)` is stable if `C` is stable.
* `SSet.loopSquares.exists_lift`: families of loop squares with vertices in a full subcategory.
* `SSet.conePreserving.isStable`: `Fun^W(K, C)` is stable if `C` is stable.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.1.3.1 and Lemma 1.1.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite MorphismProperty

namespace SSet

variable {C D J K S Z : SSet.{u}} [Quasicategory C]

/-- The values of a zero vertex of `Fun(K, C)` are zero vertices, if `C` has one. -/
lemma IsZeroVertex.evalAt (h₀ : C.HasZeroVertex) {F : ((ihom K).obj C) _⦋0⦌}
    (hF : ((ihom K).obj C).IsZeroVertex F) (k : K _⦋0⦌) :
    C.IsZeroVertex ((SSet.evalAt k C).app _ F) := by
  obtain ⟨o, ho⟩ := hasZeroVertex_iff.1 h₀
  let G : ((ihom K).obj C) _⦋0⦌ := (ihomObj₀Equiv K C).symm (const o)
  have hG' (k) : C.IsZeroVertex ((SSet.evalAt k C).app _ G) := by
    rw [evalAt_app_ihomObj₀Equiv_symm]
    simpa using ho
  have hG : ((ihom K).obj C).IsZeroVertex G := isZeroVertex_of_forall_evalAt hG'
  obtain ⟨e⟩ := hF.isTerminalVertex.nonempty_edge G
  have he := (hG.isTerminalVertex.nonempty_invStruct hF.isTerminalVertex e).some.isEquivalence
  exact (isZeroVertex_iff_of_isEquivalence _ (he.map (SSet.evalAt k C))).1 (hG' k)

/-- Evaluation at a vertex preserves loop squares. -/
lemma IsLoopSq.comp_evalAt (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    {τ : Δ[1] ⊗ Δ[1] ⟶ (ihom K).obj C} (h : IsLoopSq τ) (k : K _⦋0⦌) :
    IsLoopSq (τ ≫ evalAt k C) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [square.vertex_comp]
    exact h.isZeroVertex.evalAt h₀ k
  · exact (isPullbackSquare_comp_iff_isLimit _ _).2
      ((slice.isLimit_iff_forall_evalAt (fun _ ↦ hC _) _).1
        ((isPullbackSquare_iff _).1 h.isPullbackSquare) k)
  · rw [square.vertex_comp]
    exact h.isZeroVertex'.evalAt h₀ k

/-- **Functor quasicategories are stable**: `Fun(K, C)` is stable if `C` is stable
(HA Proposition 1.1.3.1). -/
instance isStable_ihom [C.IsStable] (K : SSet.{u}) : ((ihom K).obj C).IsStable := by
  have h₀ : C.HasZeroVertex := IsStable.hasZeroVertex
  have hC (q : (Λ[2, 2] : SSet.{u}) ⟶ C) := IsStable.exists_isLimit q
  have h₀' := hasZeroVertex_ihom h₀ K
  have hC' (q : (Λ[2, 2] : SSet.{u}) ⟶ (ihom K).obj C) : ∃ c, slice.IsLimit q c :=
    slice.exists_isLimit_of_forall_evalAt fun _ ↦ hC _
  exact .of_isCatEquiv_loop h₀' hC' (loopSquares.isCatEquiv_loop_ihom h₀ hC
    (loopSquares.rlp_base h₀' hC') (loopSquares.isCatEquiv_loop C))

omit [Quasicategory C] in
/-- A family of maps `K ⟶ C` with values in a full subcategory is a family of maps to this
subcategory. -/
lemma exists_lift_ihom_fullEnhancedSubcategory {P : C _⦋0⦌ → Prop} (l : Z ⟶ (ihom K).obj C)
    (hP : ∀ z k, P ((ihomObj₀Equiv _ C (l.app _ z)).app _ k)) :
    ∃ m : Z ⟶ (ihom K).obj (C.fullEnhancedSubcategory P : SSet),
      m ≫ (ihom K).map (C.fullEnhancedSubcategory P).ι = l := by
  refine ⟨curry (Subcomplex.lift (uncurry l) ((range_le_fullEnhancedSubcategory_iff _ _).2
    fun x ↦ ?_)), ?_⟩
  · have h := hP x.2 x.1
    rwa [ihomObj₀Equiv_app_vertex] at h
  · rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]

omit [Quasicategory C] in
/-- A family of loop squares in `C` whose vertices lie in a full subcategory is a family of loop
squares in this subcategory. -/
lemma loopSquares.exists_lift {P : C _⦋0⦌ → Prop} (l : Z ⟶ (ihom (Δ[1] ⊗ Δ[1])).obj C)
    (hl : ∀ z, IsLoopSq (ihomObj₀Equiv _ C (l.app _ z)))
    (hP : ∀ z x, P ((ihomObj₀Equiv _ C (l.app _ z)).app _ x)) :
    ∃ m : Z ⟶ (loopSquares (C.fullEnhancedSubcategory P : SSet) : SSet),
      m ≫ (loopSquares (C.fullEnhancedSubcategory P : SSet)).ι ≫
        (ihom _).map (C.fullEnhancedSubcategory P).ι = l := by
  obtain ⟨m, rfl⟩ := exists_lift_ihom_fullEnhancedSubcategory l hP
  refine ⟨loopSquares.lift m fun z ↦ .of_comp_fullEnhancedSubcategory_ι ?_, ?_⟩
  · rw [← ihomObj₀Equiv_ihom_map_app, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
    exact hl z
  · rw [loopSquares.lift_ι_assoc]

namespace conePreserving

variable {W : ConeClass K}

/-- If the vertex `(0, 0)` of a loop square in `Fun(K, C)` preserves the cones in `W`, then so does
its vertex `(1, 1)`, for `C` stable. -/
lemma preservesCones_of_isLoopSq [C.IsStable] {τ : Δ[1] ⊗ Δ[1] ⟶ (ihom K).obj C}
    (hτ : IsLoopSq τ) (h : PreservesCones W (ihomObj₀Equiv K C (τ.app _ (square.pt 0 0)))) :
    PreservesCones W (ihomObj₀Equiv K C (τ.app _ (square.pt 1 1))) := by
  have h₀ : C.HasZeroVertex := IsStable.hasZeroVertex
  have hC (q : (Λ[2, 2] : SSet.{u}) ⟶ C) := IsStable.exists_isLimit q
  -- The square as a map from `K` to the loop squares in `C`.
  let l : K ⟶ (loopSquares C : SSet) := loopSquares.lift (ihomSwapEquiv _ _ _ τ) fun k ↦ by
    rw [ihomObj₀Equiv_ihomSwapEquiv_app]
    exact hτ.comp_evalAt h₀ hC k
  have h₁ : l ≫ loopSquares.loop C = ihomObj₀Equiv K C (τ.app _ (square.pt 0 0)) := by
    rw [loopSquares.loop_def, loopSquares.lift_ι_assoc, ihomSwapEquiv_evalAt]
  have h₂ : l ≫ loopSquares.base C = ihomObj₀Equiv K C (τ.app _ (square.pt 1 1)) := by
    rw [loopSquares.base_def, loopSquares.lift_ι_assoc, ihomSwapEquiv_evalAt]
  rw [← h₁, PreservesCones.comp_iff_of_rlp (loopSquares.rlp_loop C)] at h
  rwa [← h₂, PreservesCones.comp_iff_of_rlp (loopSquares.rlp_base h₀ hC)]

/-- The inclusion of `Fun^W(K, C)` into `Fun(K, C)` preserves loop squares. -/
lemma isLoopSq_comp_ι (h₀ : C.HasZeroVertex)
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c)
    {σ : Δ[1] ⊗ Δ[1] ⟶ (conePreserving W C : SSet)} (h : IsLoopSq σ) :
    IsLoopSq (σ ≫ (conePreserving W C).ι) := by
  have hz {x : (conePreserving W C : SSet) _⦋0⦌}
      (hx : (conePreserving W C : SSet).IsZeroVertex x) :
      ((ihom K).obj C).IsZeroVertex ((conePreserving W C).ι.app _ x) := by
    obtain ⟨o, ho, ho'⟩ := exists_isZeroVertex_ι (W := W) h₀
    obtain ⟨e⟩ := hx.isTerminalVertex.nonempty_edge o
    have he := (ho.isTerminalVertex.nonempty_invStruct hx.isTerminalVertex e).some.isEquivalence
    exact (isZeroVertex_iff_of_isEquivalence _ (he.map (conePreserving W C).ι)).1 ho'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [square.vertex_comp]
    exact hz h.isZeroVertex
  · exact (fullEnhancedSubcategory.isPullbackSquare_comp_ι_iff _ σ
      (exists_isLimit_ι hC _)).2 h.isPullbackSquare
  · rw [square.vertex_comp]
    exact hz h.isZeroVertex'

/-- In `Fun^W(K, C)`, for `C` stable, looping is a trivial fibration. -/
theorem rlp_loop [C.IsStable] :
    (monomorphisms SSet.{u}).rlp (loopSquares.loop (conePreserving W C : SSet)) := by
  have h₀ : C.HasZeroVertex := IsStable.hasZeroVertex
  intro A Z i (_ : Mono i)
  refine ⟨fun {t y} sq ↦ ?_⟩
  let ι := (conePreserving W C).ι
  let j := (loopSquares (conePreserving W C : SSet)).ι ≫ (ihom (Δ[1] ⊗ Δ[1])).map ι
  have hj (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : j ≫ evalAt x _ =
      (loopSquares (conePreserving W C : SSet)).ι ≫ evalAt x _ ≫ ι := by
    rw [Category.assoc, ihom_map_evalAt]
  have hj' : j ≫ evalAt (square.pt 0 0) _ = loopSquares.loop (conePreserving W C : SSet) ≫ ι := by
    rw [hj, loopSquares.loop_def, Category.assoc]
  obtain ⟨l, h₁, h₂, h₃⟩ := IsStable.exists_extension_of_isLoopSq i (t ≫ j) (y ≫ ι) (by
    rw [Category.assoc, hj', reassoc_of% sq.w]) fun a ↦ by
      have h := isLoopSq_comp_ι IsStable.hasZeroVertex (fun q ↦ IsStable.exists_isLimit q)
        ((loopSquares.mem_iff _).1 (t.app _ a).property)
      rwa [← ihomObj₀Equiv_ihom_map_app] at h
  have hv (z x) : (ihomObj₀Equiv _ _ (l.app _ z)).app _ x = (l ≫ evalAt x _).app _ z := by
    rw [ihomObj₀Equiv_app_vertex, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ← ihomObj₀Equiv_app_vertex]
    obtain ⟨f, hf⟩ := (ihomObj₀Equiv _ _).symm.surjective (l.app _ z)
    rw [← hf, Equiv.apply_symm_apply, evalAt_app_ihomObj₀Equiv_symm]
  obtain ⟨m, hm⟩ : ∃ m : Z ⟶ (loopSquares (conePreserving W C : SSet) : SSet), m ≫ j = l :=
    loopSquares.exists_lift l h₃ (P := fun F ↦ PreservesCones W (ihomObj₀Equiv K C F))
    fun z x ↦ by
      have h₀₀ : PreservesCones W (ihomObj₀Equiv K C
          ((ihomObj₀Equiv _ _ (l.app _ z)).app _ (square.pt 0 0))) := by
        rw [hv, h₂]
        exact (mem_iff _).1 (y.app _ z).property
      have hz {F} (hF : ((ihom K).obj C).IsZeroVertex F) :
          PreservesCones W (ihomObj₀Equiv K C F) := .of_forall_isTerminalVertex fun k ↦ by
        have h := (hF.evalAt h₀ k).isTerminalVertex
        obtain ⟨f, rfl⟩ := (ihomObj₀Equiv K C).symm.surjective F
        rwa [evalAt_app_ihomObj₀Equiv_symm, ← Equiv.apply_symm_apply (ihomObj₀Equiv K C) f] at h
      have h₀₁ := (h₃ z).isZeroVertex
      have h₁₀ := (h₃ z).isZeroVertex'
      rw [square.vertex_eq_app] at h₀₁ h₁₀
      obtain ⟨a, b, rfl⟩ := square.exists_eq_pt x
      revert a b
      exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨h₀₀, hz h₀₁⟩,
        Fin.forall_fin_two.2 ⟨hz h₁₀, preservesCones_of_isLoopSq (h₃ z) h₀₀⟩⟩
  have : Mono ι := inferInstanceAs (Mono (conePreserving W C).ι)
  have : Mono ((ihom (Δ[1] ⊗ Δ[1])).map ι) := inferInstance
  have : Mono j := mono_comp _ _
  refine ⟨⟨⟨m, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono j, Category.assoc, hm, h₁]
  · rw [← cancel_mono ι, Category.assoc, ← hj', reassoc_of% hm, h₂]

/-- **Sheaves with values in a stable quasicategory form a stable quasicategory**: if `C` is
stable, then so is the quasicategory `Fun^W(K, C)` of maps `K ⟶ C` that send the cones in `W` to
limit cones. -/
instance isStable [C.IsStable] : (conePreserving W C : SSet).IsStable :=
  .of_isCatEquiv_loop (hasZeroVertex IsStable.hasZeroVertex)
    (exists_isLimit fun q ↦ IsStable.exists_isLimit q) (.of_rlp rlp_loop)

end conePreserving

end SSet
