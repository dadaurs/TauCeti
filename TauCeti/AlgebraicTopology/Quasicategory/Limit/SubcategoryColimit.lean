/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Colimits in a subcategory of an ∞-category

Let `i : N ⟶ C` be the inclusion of a subcategory of an ∞-category, so that a map to `C` factors
through `N` if and only if its edges do. A cocone in `N` whose image in `C` is a colimit cocone is a
colimit cocone in `N` if the comparison map from it to any other cocone in `N` belongs to `N`.

## Main definitions

* `SSet.IsDeterminedByEdges i`: a map to `C` factors through `i` if its edges do.

## Main results

* `SSet.isColimitCocone_of_isDeterminedByEdges`.
-/

public section

open CategoryTheory MorphismProperty Simplicial

universe u

namespace SSet

variable {K N C : SSet.{u}}

/-- A map `i : N ⟶ C` is determined by edges if every map to `C` whose edges factor through `i`
factors through `i`. -/
@[expose] def IsDeterminedByEdges (i : N ⟶ C) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ (f : K ⟶ C), (∀ y : Δ[1] ⟶ K, ∃ y', y' ≫ i = y ≫ f) → ∃ f', f' ≫ i = f

/-- A vertex of a join belongs to one of the factors. -/
private lemma exists_eq_inl_or_inr {L : SSet.{u}} (x : Δ[0] ⟶ join K L) :
    (∃ a, a ≫ join.inl K L = x) ∨ ∃ a, a ≫ join.inr K L = x := by
  have hconst (e : Fin 2) (h : yonedaEquiv (x ≫ join.π K L) 0 = e) :
      x ≫ join.π K L = const (stdSimplex.const 1 e _) :=
    stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun j ↦ by rwa [Fin.fin_one_eq_zero j]
  by_cases h : yonedaEquiv (x ≫ join.π K L) 0 = 0
  · exact .inl (join.exists_comp_inl_eq_iff.2 (hconst 0 h))
  · exact .inr (join.exists_comp_inr_eq_iff.2 (hconst 1 (Fin.eq_one_of_ne_zero _ h)))

/-- A colimit cocone has the extension property for boundaries of simplices. -/
private lemma IsColimitCocone.exists_extension {φ : join K Δ[0] ⟶ C} (hφ : IsColimitCocone φ)
    {n : ℕ} (a : join (join K Δ[0]) ∂Δ[n] ⟶ C) (b : join K Δ[n] ⟶ C) (ha : join.inl _ _ ≫ a = φ)
    (hab : join.map (join.inl K Δ[0]) (𝟙 _) ≫ a = join.map (𝟙 K) ∂Δ[n].ι ≫ b) :
    ∃ l : join (join K Δ[0]) Δ[n] ⟶ C, join.map (𝟙 _) ∂Δ[n].ι ≫ l = a ∧
      join.map (join.inl K Δ[0]) (𝟙 _) ≫ l = b := by
  have hb : join.inl K Δ[n] ≫ b = join.inl K Δ[0] ≫ φ := by
    have := congrArg (join.inl K ∂Δ[n] ≫ ·) hab
    simp only [join.inl_map_assoc, Category.id_comp, ha] at this
    exact this.symm
  have sq : CommSq (coslice.homEquiv.symm ⟨a, ha⟩) ∂Δ[n].ι (coslice.map (p := φ)
      (q := join.inl K Δ[0] ≫ φ) (join.inl K Δ[0]) (𝟙 C) (by simp))
      (coslice.homEquiv.symm ⟨b, hb⟩) := ⟨coslice.hom_ext (by simp [hab])⟩
  have := isColimitCocone_iff_rlp φ |>.1 hφ _ (monomorphisms.infer_property ∂Δ[n].ι)
  have h₁ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.fac_left
  have h₂ := congrArg (fun F ↦ (coslice.homEquiv F).val) sq.fac_right
  rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h₁
  rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id] at h₂
  exact ⟨(coslice.homEquiv sq.lift).val, h₁, h₂⟩

/-- **Colimits in a subcategory.** Let `i : N ⟶ C` be a monomorphism determined by edges, and `φ` a
cocone in `N` whose image in `C` is a colimit cocone. If for every map in `C` from `φ` to another
cocone in `N` the map of cone points belongs to `N`, then `φ` is a colimit cocone in `N`. -/
theorem isColimitCocone_of_isDeterminedByEdges {i : N ⟶ C} [Mono i] (hi : IsDeterminedByEdges i)
    {φ : join K Δ[0] ⟶ N} (hφ : IsColimitCocone (φ ≫ i))
    (H : ∀ F : join (join K Δ[0]) Δ[0] ⟶ C, join.inl _ _ ≫ F = φ ≫ i →
      (∃ b, b ≫ i = join.map (join.inl K Δ[0]) (𝟙 _) ≫ F) →
      ∃ e, e ≫ i = join.map (join.inr K Δ[0]) (𝟙 _) ≫ F) :
    IsColimitCocone φ := by
  refine isColimitCocone_of_exists_extension fun n a b ha hab ↦ ?_
  obtain ⟨l, hl₁, hl₂⟩ := hφ.exists_extension (a ≫ i) (b ≫ i) (by rw [reassoc_of% ha])
    (by rw [reassoc_of% hab])
  have hl : join.inl _ _ ≫ l = φ ≫ i := by
    rw [← reassoc_of% ha, ← hl₁, join.inl_map_assoc, Category.id_comp]
  obtain ⟨l', rfl⟩ := hi l fun y ↦ by
    have hm : yonedaEquiv (y ≫ join.π _ _) 0 ≤ yonedaEquiv (y ≫ join.π _ _) 1 :=
      stdSimplex.monotone_apply _ (Fin.zero_le _)
    have hconst (e : Fin 2) (h₀ : yonedaEquiv (y ≫ join.π _ _) 0 = e)
        (h₁ : yonedaEquiv (y ≫ join.π _ _) 1 = e) :
        y ≫ join.π _ _ = const (stdSimplex.const 1 e _) :=
      stdSimplex.eq_const_of_forall_yonedaEquiv_apply (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)
    by_cases h₁ : yonedaEquiv (y ≫ join.π _ _) 1 = 0
    · obtain ⟨z, rfl⟩ :=
        join.exists_comp_inl_eq_iff.2 (hconst 0 (Fin.le_zero_iff.1 (hm.trans h₁.le)) h₁)
      exact ⟨z ≫ φ, by simp [hl]⟩
    replace h₁ := Fin.eq_one_of_ne_zero _ h₁
    by_cases h₀ : yonedaEquiv (y ≫ join.π _ _) 0 = 0
    · obtain ⟨x, k, rfl⟩ := join.exists_eq_map_const y h₀ h₁
      obtain ⟨c, hc⟩ | ⟨c, hc⟩ := exists_eq_inl_or_inr (const x : Δ[0] ⟶ join K Δ[0])
      · refine ⟨(join.stdSimplexIso.{u} 0 0).inv ≫ join.map c (const k) ≫ b, ?_⟩
        rw [← hc, Category.assoc, Category.assoc, Category.assoc, ← hl₂, ← join.map_comp_assoc,
          Category.comp_id]
      · obtain ⟨e, he⟩ := H (join.map (𝟙 _) (const k) ≫ l)
          (by rw [join.inl_map_assoc, Category.id_comp, hl])
          ⟨join.map (𝟙 _) (const k) ≫ b, by
            rw [Category.assoc, ← hl₂, ← join.map_comp_assoc, ← join.map_comp_assoc]
            simp⟩
        refine ⟨(join.stdSimplexIso.{u} 0 0).inv ≫ e, ?_⟩
        rw [Category.assoc, he, ← join.map_comp_assoc, ← hc,
          stdSimplex.isTerminalObj₀.hom_ext c (𝟙 _)]
        simp
    · obtain ⟨z, rfl⟩ :=
        join.exists_comp_inr_eq_iff.2 (hconst 1 (Fin.eq_one_of_ne_zero _ h₀) h₁)
      refine ⟨z ≫ join.inr _ _ ≫ b, ?_⟩
      rw [Category.assoc, Category.assoc, ← hl₂, join.inr_map_assoc, Category.id_comp,
        Category.assoc]
  refine ⟨l', ?_, ?_⟩
  · rw [← cancel_mono i, Category.assoc, hl₁]
  · rw [← cancel_mono i, Category.assoc, hl₂]

/-- An edge of the join `K ⋆ Δ[0]` belongs to `K` or its target is the cone point. -/
lemma exists_comp_inl_eq_or (y : Δ[1] ⟶ join K Δ[0]) :
    (∃ z, z ≫ join.inl K Δ[0] = y) ∨ stdSimplex.δ 0 ≫ y = join.inr K Δ[0] := by
  have hm : yonedaEquiv (y ≫ join.π _ _) 0 ≤ yonedaEquiv (y ≫ join.π _ _) 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le _)
  by_cases h₁ : yonedaEquiv (y ≫ join.π _ _) 1 = 0
  · exact .inl (join.exists_comp_inl_eq_iff.2 (stdSimplex.eq_const_of_forall_yonedaEquiv_apply
      (Fin.forall_fin_two.2 ⟨Fin.le_zero_iff.1 (hm.trans h₁.le), h₁⟩)))
  · obtain ⟨c, hc⟩ | ⟨c, hc⟩ := exists_eq_inl_or_inr (stdSimplex.δ 0 ≫ y)
    · refine (h₁ ?_).elim
      have h : stdSimplex.δ 0 ≫ y ≫ join.π K Δ[0] = const (stdSimplex.const 1 0 _) := by
        rw [← Category.assoc, ← hc, Category.assoc, join.inl_π, comp_const]
      have h' := congrArg (fun f : Δ[0] ⟶ Δ[1] ↦ yonedaEquiv f (0 : Fin 1)) h
      rw [stdSimplex.yonedaEquiv_comp_apply] at h'
      exact h'
    · right
      rw [← hc, stdSimplex.isTerminalObj₀.hom_ext c (𝟙 _), Category.id_comp]

/-- **The triangle of a map of cocones.** A map `F` from a cocone `φ` to another cocone has, for
every vertex `k` of the diagram, a triangle on the legs of the cocones at `k` and the map of cone
points. -/
lemma exists_comp_eq_of_join (F : join (join K Δ[0]) Δ[0] ⟶ C) (k : Δ[0] ⟶ K) :
    ∃ σ : Δ[2] ⟶ C,
      stdSimplex.δ 2 ≫ σ =
        (join.stdSimplexIso 0 0).inv ≫ join.map k (𝟙 _) ≫ join.inl _ _ ≫ F ∧
      stdSimplex.δ 0 ≫ σ =
        (join.stdSimplexIso 0 0).inv ≫ join.map (join.inr K Δ[0]) (𝟙 _) ≫ F ∧
      stdSimplex.δ 1 ≫ σ = (join.stdSimplexIso 0 0).inv ≫ join.map k (𝟙 _) ≫
        join.map (join.inl K Δ[0]) (𝟙 _) ≫ F := by
  refine ⟨(join.stdSimplexIso 1 0).inv ≫ join.map ((join.stdSimplexIso 0 0).inv ≫
    join.map k (𝟙 _)) (𝟙 _) ≫ F, ?_, ?_, ?_⟩
  · refine (join.δ_last_comp_stdSimplexIso_inv_assoc 1 _).trans ?_
    rw [join.inl_map_assoc, Category.assoc]
  · refine (join.δ_castSucc_comp_stdSimplexIso_inv_assoc (n := 0) 0 _).trans ?_
    have h : stdSimplex.δ (0 : Fin 2) ≫ (join.stdSimplexIso.{u} 0 0).inv = join.inr _ _ :=
      (Iso.comp_inv_eq _).2 join.inr_comp_stdSimplexIso_zero_zero_hom.symm
    rw [← join.map_comp_assoc, reassoc_of% h, join.inr_map, Category.id_comp, Category.comp_id]
  · refine (join.δ_castSucc_comp_stdSimplexIso_inv_assoc (n := 0) 1 _).trans ?_
    rw [← join.map_comp_assoc]
    have h : stdSimplex.δ (1 : Fin 2) ≫ (join.stdSimplexIso.{u} 0 0).inv = join.inl _ _ :=
      join.δ_last_comp_stdSimplexIso_inv 0
    rw [reassoc_of% h, join.inl_map, join.map_comp_assoc]

end SSet
