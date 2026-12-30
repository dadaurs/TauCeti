/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Maps from a join to a strict Segal simplicial set

Let `C` be a strict Segal simplicial set, such as the nerve of a category, and let
`g : A ⋆ B ⟶ C` be a map which is constant on `A`. Then the edge of `C` attached to a vertex `a`
of `A` and a vertex `b` of `B` depends only on `b` and the connected component of `a`. Hence `g` is
determined by its restriction to `B` and the edges from one vertex of `A`, if `A` is connected. If
`g` is constant on `B` as well and `B` is connected, then `g` is the composite of the projection
`A ⋆ B ⟶ Δ[1]` and an edge of `C`.

## Main results

* `SSet.join.hom_ext_of_inl_eq_const`: maps which are constant on `A` are determined by the
  restriction to `B` and the edges from `a₀`.
* `SSet.join.exists_eq_π_comp`: maps which are constant on `A` and `B` factor through `Δ[1]`.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- In a strict Segal simplicial set, two `2`-simplices agree if their edges `0 ⟶ 1` and `1 ⟶ 2`
agree. -/
private lemma ext_of_δ {C : SSet.{u}} [C.IsStrictSegal] {s s' : C _⦋2⦌}
    (h₂ : C.δ 2 s = C.δ 2 s') (h₀ : C.δ 0 s = C.δ 0 s') : s = s' := by
  have h₂' : SimplexCategory.mkOfSucc (n := 2) 0 = SimplexCategory.δ 2 := by
    ext t
    fin_cases t <;> rfl
  have h₀' : SimplexCategory.mkOfSucc (n := 2) 1 = SimplexCategory.δ 0 := by
    ext t
    fin_cases t <;> rfl
  refine (IsStrictSegal.segal (X := C) _).injective (Path.ext' (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · rw [spine_arrow, spine_arrow, h₂']
    exact h₂
  · rw [spine_arrow, spine_arrow, h₀']
    exact h₀

/-- In a strict Segal simplicial set, if the edge `0 ⟶ 1` of a `2`-simplex is degenerate, then the
other two edges agree. -/
private lemma δ_one_eq_δ_zero {C : SSet.{u}} [C.IsStrictSegal] {s : C _⦋2⦌} {c : C _⦋0⦌}
    (h : C.δ 2 s = C.σ 0 c) : C.δ 1 s = C.δ 0 s := by
  have : s = C.σ 0 (C.δ 0 s) := by
    refine ext_of_δ ?_ (C.δ_comp_σ_self_apply 0 _).symm
    have hc : C.δ 1 (C.δ 0 s) = c := by
      rw [← C.δ_comp_σ_self_apply 0 c]
      exact (C.δ_comp_δ_apply (i := 0) (j := 1) (by simp) s).symm.trans (congrArg (C.δ 0) h)
    exact h.trans ((congrArg (C.σ 0) hc.symm).trans
      (C.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by simp) (C.δ 0 s)).symm)
  rw [this]
  exact (C.δ_comp_σ_succ_apply 0 _).trans (C.δ_comp_σ_self_apply 0 _).symm

/-- In a strict Segal simplicial set, if the edge `1 ⟶ 2` of a `2`-simplex is degenerate, then the
other two edges agree. -/
private lemma δ_two_eq_δ_one {C : SSet.{u}} [C.IsStrictSegal] {s : C _⦋2⦌} {c : C _⦋0⦌}
    (h : C.δ 0 s = C.σ 0 c) : C.δ 2 s = C.δ 1 s := by
  have : s = C.σ 1 (C.δ 2 s) := by
    refine ext_of_δ (C.δ_comp_σ_succ_apply 1 _).symm ?_
    have hc : C.δ 0 (C.δ 2 s) = c := by
      rw [← C.δ_comp_σ_succ_apply 0 c]
      exact (C.δ_comp_δ_apply (i := 0) (j := 1) (by simp) s).trans (congrArg (C.δ 1) h)
    exact h.trans ((congrArg (C.σ 0) hc.symm).trans
      (C.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by simp) (C.δ 2 s)).symm)
  rw [this]
  exact (C.δ_comp_σ_succ_apply 1 _).trans (C.δ_comp_σ_self_apply 1 _).symm

namespace join

/-- Maps from `Δ[0] ⋆ Δ[0]` to a standard simplex are determined by the images of the two
vertices. -/
private lemma hom_ext_zero_zero {n : ℕ} {f g : join Δ[0] Δ[0] ⟶ (Δ[n] : SSet.{u})}
    (hl : inl _ _ ≫ f = inl _ _ ≫ g) (hr : inr _ _ ≫ f = inr _ _ ≫ g) : f = g := by
  rw [← cancel_epi (stdSimplexIso 0 0).inv]
  rw [← δ_one_comp_stdSimplexIso_inv, Category.assoc, Category.assoc] at hl
  rw [← δ_zero_comp_stdSimplexIso_inv, Category.assoc, Category.assoc] at hr
  have hδ₁ (F : (Δ[1] : SSet.{u}) ⟶ Δ[n]) :
      yonedaEquiv F 0 = yonedaEquiv (stdSimplex.δ 1 ≫ F) 0 := by
    simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
  have hδ₀ (F : (Δ[1] : SSet.{u}) ⟶ Δ[n]) :
      yonedaEquiv F 1 = yonedaEquiv (stdSimplex.δ 0 ≫ F) 0 := by
    simp [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_apply]
  exact yonedaEquiv.injective (stdSimplex.ext _ _ (Fin.forall_fin_two.2
    ⟨by rw [hδ₁, hδ₁ (_ ≫ g), hl], by rw [hδ₀, hδ₀ (_ ≫ g), hr]⟩))

/-- The edges `0 ⟶ 2` and `1 ⟶ 2` of `Δ[1] ⋆ Δ[0] ≅ Δ[2]`. -/
@[reassoc]
private lemma map_δ_id_comp_stdSimplexIso_hom (i : Fin 2) :
    map (stdSimplex.δ i) (𝟙 Δ[0]) ≫ (stdSimplexIso.{u} 1 0).hom =
      (stdSimplexIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  apply hom_ext_zero_zero
  · rw [inl_map_assoc, inl_comp_stdSimplexIso_zero_zero_hom_assoc]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
    simp only [stdSimplex.yonedaEquiv_comp_apply]
    refine (yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) _).trans ?_
    fin_cases i <;> fin_cases t <;> rfl
  · rw [inr_map_assoc, inr_comp_stdSimplexIso_zero_zero_hom_assoc]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
    simp only [stdSimplex.yonedaEquiv_comp_apply]
    refine (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 1) (m := 0) _).trans ?_
    fin_cases i <;> fin_cases t <;> rfl

/-- The edges `0 ⟶ 1` and `0 ⟶ 2` of `Δ[0] ⋆ Δ[1] ≅ Δ[2]`. -/
@[reassoc]
private lemma map_id_δ_comp_stdSimplexIso_hom (i : Fin 2) :
    map (𝟙 Δ[0]) (stdSimplex.δ i) ≫ (stdSimplexIso.{u} 0 1).hom =
      (stdSimplexIso 0 0).hom ≫ stdSimplex.δ i.succ := by
  apply hom_ext_zero_zero
  · rw [inl_map_assoc, inl_comp_stdSimplexIso_zero_zero_hom_assoc]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
    simp only [stdSimplex.yonedaEquiv_comp_apply]
    refine (yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := 1) _).trans ?_
    fin_cases i <;> fin_cases t <;> rfl
  · rw [inr_map_assoc, inr_comp_stdSimplexIso_zero_zero_hom_assoc]
    refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
    simp only [stdSimplex.yonedaEquiv_comp_apply]
    refine (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 1) _).trans ?_
    fin_cases i <;> fin_cases t <;> rfl

/-- The edge `0 ⟶ 1` of `Δ[1] ⋆ Δ[0] ≅ Δ[2]`. -/
@[reassoc]
private lemma inl_one_zero_comp_stdSimplexIso_hom :
    inl Δ[1] Δ[0] ≫ (stdSimplexIso.{u} 1 0).hom = stdSimplex.δ 2 := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
  refine (yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 1) (m := 0) _).trans ?_
  fin_cases t <;> rfl

/-- The edge `1 ⟶ 2` of `Δ[0] ⋆ Δ[1] ≅ Δ[2]`. -/
@[reassoc]
private lemma inr_zero_one_comp_stdSimplexIso_hom :
    inr Δ[0] Δ[1] ≫ (stdSimplexIso.{u} 0 1).hom = stdSimplex.δ 0 := by
  refine yonedaEquiv.injective (stdSimplex.ext _ _ fun t ↦ ?_)
  refine (yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 1) _).trans ?_
  fin_cases t <;> rfl

variable {C : SSet.{u}} [C.IsStrictSegal] {A B : SSet.{u}} {g g' : join A B ⟶ C}

/-- If `g` is constant on `A`, then the edges attached to `(a, b)` and `(a', b)` agree if there is
an edge from `a` to `a'`. -/
lemma map_const_comp_eq_of_inl_eq_const {c : C _⦋0⦌} (h : inl A B ≫ g = const c) {a a' : A _⦋0⦌}
    (e : Edge a a') (b : B _⦋0⦌) :
    map (const a : Δ[0] ⟶ A) (const b : Δ[0] ⟶ B) ≫ g = map (const a') (const b) ≫ g := by
  let k : join Δ[1] Δ[0] ⟶ C := map (yonedaEquiv.symm e.edge) (const b) ≫ g
  have hk (i : Fin 2) : map (stdSimplex.δ i) (𝟙 _) ≫ k =
      (stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ i.castSucc (yonedaEquiv
        ((stdSimplexIso 1 0).inv ≫ k))) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← map_δ_id_comp_stdSimplexIso_hom_assoc, Iso.hom_inv_id_assoc]
  have h₂ : C.δ 2 (yonedaEquiv ((stdSimplexIso 1 0).inv ≫ k)) = C.σ 0 c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← inl_one_zero_comp_stdSimplexIso_hom_assoc,
      Iso.hom_inv_id_assoc, inl_map_assoc, h, comp_const]
    exact yonedaEquiv_const_one c
  have h₁ : map (stdSimplex.δ 1) (𝟙 _) ≫ k = map (stdSimplex.δ 0) (𝟙 _) ≫ k := by
    rw [hk, hk]
    exact congrArg (fun x ↦ (stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm x) (δ_one_eq_δ_zero h₂)
  rw [← Category.assoc, ← Category.assoc, ← map_comp, ← map_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, e.tgt_eq,
    Category.id_comp, yonedaEquiv_symm_zero, yonedaEquiv_symm_zero] at h₁
  exact h₁

/-- If `g` is constant on `B`, then the edges attached to `(a, b)` and `(a, b')` agree if there is
an edge from `b` to `b'`. -/
lemma map_const_comp_eq_of_inr_eq_const {c : C _⦋0⦌} (h : inr A B ≫ g = const c) (a : A _⦋0⦌)
    {b b' : B _⦋0⦌} (e : Edge b b') :
    map (const a : Δ[0] ⟶ A) (const b : Δ[0] ⟶ B) ≫ g = map (const a) (const b') ≫ g := by
  let k : join Δ[0] Δ[1] ⟶ C := map (const a) (yonedaEquiv.symm e.edge) ≫ g
  have hk (i : Fin 2) : map (𝟙 _) (stdSimplex.δ i) ≫ k =
      (stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm (C.δ i.succ (yonedaEquiv
        ((stdSimplexIso 0 1).inv ≫ k))) := by
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      ← map_id_δ_comp_stdSimplexIso_hom_assoc, Iso.hom_inv_id_assoc]
  have h₀ : C.δ 0 (yonedaEquiv ((stdSimplexIso 0 1).inv ≫ k)) = C.σ 0 c := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← inr_zero_one_comp_stdSimplexIso_hom_assoc,
      Iso.hom_inv_id_assoc, inr_map_assoc, h, comp_const]
    exact yonedaEquiv_const_one c
  have h₁ : map (𝟙 _) (stdSimplex.δ 1) ≫ k = map (𝟙 _) (stdSimplex.δ 0) ≫ k := by
    rw [hk, hk]
    exact congrArg (fun x ↦ (stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm x) (δ_two_eq_δ_one h₀)
  rw [← Category.assoc, ← Category.assoc, ← map_comp, ← map_comp,
    stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, e.tgt_eq,
    Category.id_comp, yonedaEquiv_symm_zero, yonedaEquiv_symm_zero] at h₁
  exact h₁

/-- If `g` is constant on `A`, then the edge attached to `(a, b)` depends only on `b` and the
connected component of `a`. -/
lemma map_const_comp_eq_of_isPreconnected_left [A.IsPreconnected] {c : C _⦋0⦌}
    (h : inl A B ≫ g = const c) (a a' : A _⦋0⦌) (b : B _⦋0⦌) :
    map (const a : Δ[0] ⟶ A) (const b : Δ[0] ⟶ B) ≫ g = map (const a') (const b) ≫ g := by
  have he := (π₀.mk_eq_mk_iff a a').1 (Subsingleton.elim _ _)
  induction he with
  | rel _ _ e => exact map_const_comp_eq_of_inl_eq_const h e.some b
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- If `g` is constant on `B`, then the edge attached to `(a, b)` depends only on `a` and the
connected component of `b`. -/
lemma map_const_comp_eq_of_isPreconnected_right [B.IsPreconnected] {c : C _⦋0⦌}
    (h : inr A B ≫ g = const c) (a : A _⦋0⦌) (b b' : B _⦋0⦌) :
    map (const a : Δ[0] ⟶ A) (const b : Δ[0] ⟶ B) ≫ g = map (const a) (const b') ≫ g := by
  have he := (π₀.mk_eq_mk_iff b b').1 (Subsingleton.elim _ _)
  induction he with
  | rel _ _ e => exact map_const_comp_eq_of_inr_eq_const h a e.some
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Maps from a join to a strict Segal simplicial set which are constant on `A` and agree on `B`
agree if they agree on the edges from one vertex of `A`, when `A` is connected. -/
theorem hom_ext_of_inl_eq_const [A.IsPreconnected] {c : C _⦋0⦌} (h : inl A B ≫ g = const c)
    (h' : inl A B ≫ g' = const c) (hr : inr A B ≫ g = inr A B ≫ g') (a₀ : A _⦋0⦌)
    (H : ∀ b, map (const a₀ : Δ[0] ⟶ A) (const b : Δ[0] ⟶ B) ≫ g =
      map (const a₀) (const b) ≫ g') : g = g' :=
  hom_ext_of_edge (h.trans h'.symm) hr fun a b ↦
    (map_const_comp_eq_of_isPreconnected_left h a a₀ b).trans
      ((H b).trans (map_const_comp_eq_of_isPreconnected_left h' a₀ a b))

/-- A map from a join of connected simplicial sets to a strict Segal simplicial set which is
constant on the two factors is given by an edge. -/
theorem exists_eq_π_comp [A.IsConnected] [B.IsConnected] {c c' : C _⦋0⦌}
    (h : inl A B ≫ g = const c) (h' : inr A B ≫ g = const c') :
    ∃ e : Edge c c', g = π A B ≫ yonedaEquiv.symm e.edge := by
  obtain ⟨a₀, -⟩ := π₀.mk_surjective (Classical.arbitrary (π₀ A))
  obtain ⟨b₀, -⟩ := π₀.mk_surjective (Classical.arbitrary (π₀ B))
  let e := coneEdgeEquiv c' c ⟨map (const a₀) (const b₀) ≫ g,
    by rw [inl_map_assoc, h, comp_const], by rw [inr_map_assoc, h', comp_const]⟩
  have he : yonedaEquiv.symm e.edge = (stdSimplexIso 0 0).inv ≫ map (const a₀) (const b₀) ≫ g := by
    simp [e]
  have he₀ : const (stdSimplex.const 1 0 _) ≫ yonedaEquiv.symm e.edge = (const c : A ⟶ C) := by
    rw [const_comp]
    exact congrArg const e.yonedaEquiv_symm_edge_app_zero
  have he₁ : const (stdSimplex.const 1 1 _) ≫ yonedaEquiv.symm e.edge = (const c' : B ⟶ C) := by
    rw [const_comp]
    exact congrArg const e.yonedaEquiv_symm_edge_app_one
  refine ⟨e, hom_ext_of_edge ?_ ?_ fun a b ↦ ?_⟩
  · rw [h, inl_π_assoc, he₀]
  · rw [h', inr_π_assoc, he₁]
  · rw [map_const_comp_eq_of_isPreconnected_left h a a₀ b,
      map_const_comp_eq_of_isPreconnected_right h' a₀ b b₀, map_π_assoc, he,
      ← stdSimplexIso_zero_zero_hom, Iso.hom_inv_id_assoc]

end join

end SSet
