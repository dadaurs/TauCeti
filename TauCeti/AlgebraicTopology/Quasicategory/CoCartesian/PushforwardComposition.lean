/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Pushforward along composites

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory. If pushforward along two squares of
`S` which can be pasted in the first direction preserves Cartesian edges, then so does pushforward
along the composite (`SSet.PushforwardPreservesCartesian.comp`).

The proof uses that a family of horns `Λ[2, 0]` with coCartesian initial edges, over a family of
simplices `Δ[2]` of `S` parametrized by `Δ[1]`, can be filled
(`SSet.exists_lift_two_of_isCoCartesian`).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X S : SSet.{u}}

/-- Maps to a standard simplex are determined by their values on vertices. -/
lemma stdSimplex.hom_ext_of_app_zero {K : SSet.{u}} {n : ℕ} {f f' : K ⟶ Δ[n]}
    (h : ∀ v : K _⦋0⦌, f.app _ v = f'.app _ v) : f = f' := by
  refine NatTrans.ext (funext fun ⟨⟨m⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  refine stdSimplex.ext _ _ fun i ↦ ?_
  have := h (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op s)
  rw [f.naturality_apply, f'.naturality_apply] at this
  exact congrArg (fun t : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ t.down.toOrderHom 0) this

/-- Two maps `K ⟶ K ⊗ Δ[n]` agree if their components do, the second ones on vertices. -/
private lemma ι_whiskerLeft_eq {K : SSet.{u}} {n : ℕ} {f f' : K ⟶ K ⊗ Δ[n]}
    (h : f ≫ fst _ _ = f' ≫ fst _ _)
    (h' : ∀ v : K _⦋0⦌, (f ≫ snd _ _).app _ v = (f' ≫ snd _ _).app _ v) : f = f' :=
  CartesianMonoidalCategory.hom_ext _ _ h (stdSimplex.hom_ext_of_app_zero h')

/-- The initial vertices of the faces `2` and `1` of `Δ[2]` agree. -/
private lemma ι₀_whiskerLeft_δ_two (K : SSet.{u}) :
    ι₀ ≫ K ◁ stdSimplex.δ 2 = ι₀ ≫ K ◁ (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) :=
  ι_whiskerLeft_eq (by simp) fun v ↦ stdSimplex.ext _ _ fun i ↦ rfl

/-- The final vertex of the face `2` of `Δ[2]` is the initial vertex of the face `0`. -/
private lemma ι₁_whiskerLeft_δ_two (K : SSet.{u}) :
    ι₁ ≫ K ◁ stdSimplex.δ 2 = ι₀ ≫ K ◁ (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) :=
  ι_whiskerLeft_eq (by simp) fun v ↦ stdSimplex.ext _ _ fun i ↦ rfl

/-- The final vertices of the faces `1` and `0` of `Δ[2]` agree. -/
private lemma ι₁_whiskerLeft_δ_one (K : SSet.{u}) :
    ι₁ ≫ K ◁ stdSimplex.δ 1 = ι₁ ≫ K ◁ (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) :=
  ι_whiskerLeft_eq (by simp) fun v ↦ stdSimplex.ext _ _ fun i ↦ rfl

/-- **Factorization through a family of coCartesian lifts, over a family of simplices.** Let `p` be
a coCartesian fibration and `Ψ` a family of `2`-simplices of the base parametrized by `Δ[1]`. Let
`H` and `H'` be families of edges with the same sources over the faces `2` and `1` of `Ψ`, such that
the edges of `H` are coCartesian. Then `H` and `H'` are the faces `2` and `1` of a family of
`2`-simplices over `Ψ`. -/
theorem exists_lift_two_of_isCoCartesian {p : X ⟶ S} [CoCartesianFibration p]
    (Ψ : Δ[1] ⊗ Δ[2] ⟶ S) (H H' : Δ[1] ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ H = ι₀ ≫ H')
    (hH : H ≫ p = Δ[1] ◁ stdSimplex.δ 2 ≫ Ψ) (hH' : H' ≫ p = Δ[1] ◁ stdSimplex.δ 1 ≫ Ψ)
    (hc : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌,
      (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p) :
    ∃ l : Δ[1] ⊗ Δ[2] ⟶ X, Δ[1] ◁ stdSimplex.δ 2 ≫ l = H ∧ Δ[1] ◁ stdSimplex.δ 1 ≫ l = H' ∧
      l ≫ p = Ψ := by
  -- Lift to the base change of `p` along `Ψ`, over `Δ[2]`.
  have sq := IsPullback.of_hasPullback p Ψ
  have := CoCartesianFibration.of_isPullback sq
  let q := pullback.snd p Ψ ≫ snd Δ[1] Δ[2]
  have : InnerFibration q := by
    have : InnerFibration (snd (Δ[1] : SSet.{u}) (Δ[2] : SSet.{u})) :=
      have : InnerFibration (stdSimplex.isTerminalObj₀.{u}.from Δ[1]) :=
        (quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).1 inferInstance
      .of_isPullback (.of_is_product' (tensorProductIsBinaryProduct _ _) stdSimplex.isTerminalObj₀)
    exact ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)⟩
  let G : Δ[1] ⊗ Δ[1] ⟶ pullback p Ψ := pullback.lift H (Δ[1] ◁ stdSimplex.δ 2) hH
  let G' : Δ[1] ⊗ Δ[1] ⟶ pullback p Ψ := pullback.lift H' (Δ[1] ◁ stdSimplex.δ 1) hH'
  have hG : ι₀ ≫ G = ι₀ ≫ G' := by
    refine pullback.hom_ext ?_ ?_
    · simp only [G, G', Category.assoc, pullback.lift_fst]
      exact h₀
    · simp only [G, G', Category.assoc, pullback.lift_snd]
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.hom_ext_of_app_zero ?_)
      exact fun v ↦ stdSimplex.ext _ _ fun i ↦ rfl
  obtain ⟨l, hl, hl', hlq⟩ := Homotopy.exists_lift_stdSimplex_two_of_isCoCartesian (p := q)
    (τ := 𝟙 _) (f := ι₀ ≫ G) (g := ι₁ ≫ G) (g' := ι₁ ≫ G') (.mk' G rfl rfl) (.mk' G' hG.symm rfl)
    (by simp [G, q]) (by simp [G', q]) fun x ↦ by
      change (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ G))).IsCoCartesian q
      refine Edge.IsCoCartesian.comp (Edge.IsCoCartesian.of_isPullback sq ?_) ?_
      · refine (hc x).of_edge_eq ?_
        rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, ← yonedaEquiv_comp, Category.assoc,
          pullback.lift_fst]
      · rw [Edge.isCoCartesian_snd_iff]
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id x)
        rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp, ← yonedaEquiv_comp,
          Category.assoc, Category.assoc, pullback.lift_snd_assoc, whiskerLeft_fst, lift_fst,
          Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  replace hl : Δ[1] ◁ stdSimplex.δ 2 ≫ l = G := hl
  replace hl' : Δ[1] ◁ stdSimplex.δ 1 ≫ l = G' := hl'
  have hl₂ : l ≫ pullback.snd p Ψ = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.hom_ext_of_app_zero fun v ↦ ?_)
      (by simpa [q] using hlq)
    have key (j : Fin 3) (hj : Δ[1] ◁ stdSimplex.δ j ≫ l ≫ pullback.snd p Ψ = Δ[1] ◁ stdSimplex.δ j)
        (w : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) (hw : (Δ[1] ◁ stdSimplex.δ j).app _ w = v) :
        (l ≫ pullback.snd p Ψ ≫ fst Δ[1] Δ[2]).app _ v = (𝟙 (Δ[1] ⊗ Δ[2]) ≫ fst _ _).app _ v := by
      subst hw
      exact congrArg (fun φ : Δ[1] ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[2] ↦ (φ.app _ w).1) hj
    obtain ⟨a, i⟩ := v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    rw [Category.assoc]
    fin_cases i
    · exact key 2 (by rw [reassoc_of% hl]; exact pullback.lift_snd _ _ _)
        (a, stdSimplex.obj₀Equiv.symm 0) (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ rfl))
    · exact key 2 (by rw [reassoc_of% hl]; exact pullback.lift_snd _ _ _)
        (a, stdSimplex.obj₀Equiv.symm 1) (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ rfl))
    · exact key 1 (by rw [reassoc_of% hl']; exact pullback.lift_snd _ _ _)
        (a, stdSimplex.obj₀Equiv.symm 1) (Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ rfl))
  refine ⟨l ≫ pullback.fst p Ψ, ?_, ?_, ?_⟩
  · rw [reassoc_of% hl, pullback.lift_fst]
  · rw [reassoc_of% hl', pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, reassoc_of% hl₂]

/-- **Pushforward along composites.** Let `p` be a coCartesian fibration over a quasicategory and
`Ψ : Δ[2] × Δ[1] ⟶ S`. If pushforward along the squares given by the edges `0 ⟶ 1` and `1 ⟶ 2` of
`Δ[2]` preserves Cartesian edges, then so does pushforward along the square given by the edge
`0 ⟶ 2`. -/
theorem PushforwardPreservesCartesian.comp {p : X ⟶ S} [Quasicategory S] [CoCartesianFibration p]
    (Ψ : Δ[2] ⊗ Δ[1] ⟶ S) (h₁ : PushforwardPreservesCartesian p (stdSimplex.δ 2 ▷ Δ[1] ≫ Ψ))
    (h₂ : PushforwardPreservesCartesian p (stdSimplex.δ 0 ▷ Δ[1] ≫ Ψ)) :
    PushforwardPreservesCartesian p (stdSimplex.δ 1 ▷ Δ[1] ≫ Ψ) := by
  intro σ hσ hc hv
  let f : Δ[1] ⟶ X := ι₀ ≫ (β_ _ _).hom ≫ σ
  obtain ⟨K, hK₀, hKp, hKc⟩ := CoCartesianFibration.exists_lift_homotopy p f
    (Δ[1] ◁ stdSimplex.δ 2 ≫ (β_ _ _).hom ≫ Ψ) (by
      rw [Category.assoc, Category.assoc, hσ, ← BraidedCategory.braiding_naturality_right_assoc,
        reassoc_of% ι₀_whiskerLeft_δ_two])
  obtain ⟨L, hL₂, hL₁, hLp⟩ := exists_lift_two_of_isCoCartesian ((β_ _ _).hom ≫ Ψ) K
    ((β_ _ _).hom ≫ σ) hK₀ hKp (by
      rw [Category.assoc, hσ, BraidedCategory.braiding_naturality_right_assoc]) hKc
  -- The square given by the faces `2` of the family.
  have hc₁ (i : Fin 2) : (square.edgeFst ((β_ _ _).hom ≫ K) i).IsCoCartesian p := by
    refine (hKc (stdSimplex.obj₀Equiv.symm i)).of_edge_eq ?_
    rw [square.edgeFst_flip_edge, square.edgeSnd_edge]
    rfl
  have hv₁ : (square.edgeSnd ((β_ _ _).hom ≫ K) 1).IsCartesian p := by
    refine h₁ _ (by
      rw [Category.assoc, hKp, BraidedCategory.braiding_naturality_right_assoc,
        SymmetricCategory.symmetry_assoc]) hc₁ (hv.of_edge_eq ?_)
    rw [square.edgeSnd_flip_edge, ← square.edgeFst_flip_edge, square.edgeFst_edge,
      square.edgeFst_edge]
    exact congrArg yonedaEquiv hK₀.symm
  -- The square given by the faces `0`.
  have hL {i : Fin 3} (j : Fin 2) : (square.edgeFst ((β_ _ _).hom ≫ Δ[1] ◁ stdSimplex.δ i ≫ L)
      j).edge = X.δ i (yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ L)) := by
    rw [square.edgeFst_flip_edge, square.edgeSnd_edge, ← stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have hc₂ (j : Fin 2) :
      (square.edgeFst ((β_ _ _).hom ≫ Δ[1] ◁ stdSimplex.δ 0 ≫ L) j).IsCoCartesian p := by
    have h₀ := hL (i := 0) j
    have h₁' := hL (i := 1) j
    have h₂' := hL (i := 2) j
    obtain ⟨x, y, z, e, e', e'', c, hc'⟩ := Edge.CompStruct.exists_of_simplex
      (yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ L))
    rw [← hc', c.d₀] at h₀
    rw [← hc', c.d₁, hL₁, SymmetricCategory.symmetry_assoc] at h₁'
    rw [← hc', c.d₂, hL₂] at h₂'
    exact (((hc₁ j).of_edge_eq h₂').right_of_compStruct ((hc j).of_edge_eq h₁') c).of_edge_eq
      h₀.symm
  have hv₂ := h₂ ((β_ _ _).hom ≫ Δ[1] ◁ stdSimplex.δ 0 ≫ L) (by
    rw [Category.assoc, Category.assoc, hLp, BraidedCategory.braiding_naturality_right_assoc,
      SymmetricCategory.symmetry_assoc]) hc₂ (hv₁.of_edge_eq (by
        rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, square.edgeFst_edge,
          square.edgeFst_edge]
        exact congrArg yonedaEquiv ((congrArg (ι₁ ≫ ·) hL₂).symm.trans
          ((reassoc_of% (ι₁_whiskerLeft_δ_two Δ[1])) L))))
  refine hv₂.of_edge_eq ?_
  have hσ' : σ = (β_ _ _).hom ≫ Δ[1] ◁ stdSimplex.δ 1 ≫ L := by
    rw [hL₁, SymmetricCategory.symmetry_assoc]
  rw [hσ', square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, square.edgeFst_edge,
    square.edgeFst_edge]
  exact congrArg yonedaEquiv ((reassoc_of% (ι₁_whiskerLeft_δ_one Δ[1])) L).symm

end SSet
