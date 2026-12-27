/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Section
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Sections over a join

An edge of a join `X ⋆ L` lies in `X`, or in `L`, or is the unique edge from a vertex of `X` to a
vertex of `L`. Hence a section of a family of finite pointed sets over a join consists of sections
over the two factors which are compatible with the edges from `X` to `L`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

@[simp]
lemma stdSimplex.δ_one_edge (n : ℕ) (i j : Fin (n + 1)) (h : i ≤ j) :
    Δ[n].δ 1 (stdSimplex.edge.{u} n i j h) = stdSimplex.obj₀Equiv.symm i :=
  stdSimplex.obj₀Equiv.injective (by simp; rfl)

@[simp]
lemma stdSimplex.δ_zero_edge (n : ℕ) (i j : Fin (n + 1)) (h : i ≤ j) :
    Δ[n].δ 0 (stdSimplex.edge.{u} n i j h) = stdSimplex.obj₀Equiv.symm j :=
  stdSimplex.obj₀Equiv.injective (by simp; rfl)

namespace join

variable {X Y K L : SSet.{u}}

/-- The edge of `X ⋆ L` from a vertex of `X` to a vertex of `L`. -/
noncomputable def mixed (x : X _⦋0⦌) (l : L _⦋0⦌) : (join X L) _⦋1⦌ :=
  yonedaEquiv ((join.stdSimplexIso 0 0).inv ≫ join.map (yonedaEquiv.symm x) (yonedaEquiv.symm l))

lemma δ_one_mixed (x : X _⦋0⦌) (l : L _⦋0⦌) :
    (join X L).δ 1 (mixed x l) = (inl X L).app _ x := by
  rw [mixed, ← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_one_comp_stdSimplexIso_inv,
    join.inl_map, yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma δ_zero_mixed (x : X _⦋0⦌) (l : L _⦋0⦌) :
    (join X L).δ 0 (mixed x l) = (inr X L).app _ l := by
  rw [mixed, ← stdSimplex.yonedaEquiv_δ_comp, reassoc_of% join.δ_zero_comp_stdSimplexIso_inv,
    join.inr_map, yonedaEquiv_comp, Equiv.apply_symm_apply]

@[simp]
lemma map_mixed (f : X ⟶ Y) (g : L ⟶ K) (x : X _⦋0⦌) (l : L _⦋0⦌) :
    (join.map f g).app _ (mixed x l) = mixed (f.app _ x) (g.app _ l) := by
  rw [mixed, mixed, ← yonedaEquiv_comp, Category.assoc, ← join.map_comp, yonedaEquiv_symm_comp,
    yonedaEquiv_symm_comp]

/-- The triangle on an edge of `X` and a vertex of `L`. -/
lemma exists_triangle (a : X _⦋1⦌) (l : L _⦋0⦌) :
    ∃ t : (join X L) _⦋2⦌, (join X L).δ 2 t = (inl X L).app _ a ∧
      (join X L).δ 0 t = mixed (X.δ 0 a) l ∧ (join X L).δ 1 t = mixed (X.δ 1 a) l := by
  have key (i : Fin 2) : (join X L).δ i.castSucc (yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
      join.map (yonedaEquiv.symm a) (yonedaEquiv.symm l))) = mixed (X.δ i a) l := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_castSucc_comp_stdSimplexIso_inv_assoc,
      ← join.map_comp, Category.id_comp, stdSimplex.δ_comp_yonedaEquiv_symm]
    rfl
  refine ⟨yonedaEquiv ((join.stdSimplexIso 1 0).inv ≫
    join.map (yonedaEquiv.symm a) (yonedaEquiv.symm l)), ?_, key 0, key 1⟩
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg yonedaEquiv (join.δ_last_comp_stdSimplexIso_inv_assoc 1 _)).trans ?_
  rw [join.inl_map, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- An edge of a join from the first factor to the second is determined by its endpoints. -/
lemma ext_mixed {e e' : (join X L) _⦋1⦌} (hp : (π X L).app _ e = yonedaEquiv (𝟙 Δ[1]))
    (hp' : (π X L).app _ e' = yonedaEquiv (𝟙 Δ[1]))
    (h₁ : (join X L).δ 1 e = (join X L).δ 1 e') (h₀ : (join X L).δ 0 e = (join X L).δ 0 e') :
    e = e' := by
  obtain ⟨F, rfl⟩ := yonedaEquiv.surjective e
  obtain ⟨G, rfl⟩ := yonedaEquiv.surjective e'
  rw [← yonedaEquiv_comp] at hp
  have hF : F ≫ π X L = 𝟙 _ := yonedaEquiv.injective hp
  congr 1
  refine hom_ext_joinFiber fun i ↦ ?_
  rw [hF]
  have hi := joinFiber_ι_comp (𝟙 (Δ[1] : SSet.{u})) i
  rw [Category.comp_id] at hi
  rw [hi, const_comp, const_comp]
  congr 1
  have hv (H : Δ[1] ⟶ join X L) (i : Fin 2) :
      (join X L).δ i.rev (yonedaEquiv H) = H.app _ (stdSimplex.const 1 i _) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.const_const_eq_δ_rev, const_comp,
      yonedaEquiv_const]
  rw [← hv, ← hv]
  fin_cases i
  · exact h₁
  · exact h₀

/-- An edge of a join lies in one of the factors or goes from the first one to the second one. -/
lemma edge_cases (e : (join X L) _⦋1⦌) :
    (∃ a, e = (inl X L).app _ a) ∨ (∃ a, e = (inr X L).app _ a) ∨ ∃ x l, e = mixed x l := by
  have key {i : Fin 2} (h : (π X L).app _ e = stdSimplex.const 1 i _) :
      e ∈ (joinFiber (π X L) i).obj _ := by
    rw [mem_joinFiber_iff, h]
    exact fun _ ↦ rfl
  have hle : (π X L).app _ e 0 ≤ (π X L).app _ e 1 :=
    stdSimplex.monotone_apply _ (Fin.zero_le 1)
  have hv (i : Fin 2) (j : Fin 2) (h : (π X L).app _ e i = j) :
      (join X L).δ i.rev e ∈ (joinFiber (π X L) j).obj _ := by
    rw [mem_joinFiber_iff]
    intro k
    rw [δ_naturality_apply, stdSimplex.δ_apply]
    fin_cases k
    fin_cases i <;> exact h
  have hmix (h₀ : (π X L).app _ e 0 = 0) (h₁ : (π X L).app _ e 1 = 1) :
      ∃ x l, e = mixed x l := by
    have m₀ := hv 0 0 h₀
    have m₁ := hv 1 1 h₁
    rw [← range_inl] at m₀
    rw [← range_inr] at m₁
    obtain ⟨x, hx⟩ := m₀
    obtain ⟨l, hl⟩ := m₁
    refine ⟨x, l, ext_mixed ?_ ?_ (hx.symm.trans (δ_one_mixed x l).symm)
      (hl.symm.trans (δ_zero_mixed x l).symm)⟩
    · refine stdSimplex.ext _ _ fun j ↦ ?_
      fin_cases j
      · exact h₀
      · exact h₁
    · rw [mixed, ← yonedaEquiv_comp, Category.assoc, join.map_π]
      rw [← stdSimplexIso_zero_zero_hom, Iso.inv_hom_id]
  rcases Fin.exists_fin_two.mp ⟨(π X L).app _ e 0, rfl⟩ with h | h
  · rcases Fin.exists_fin_two.mp ⟨(π X L).app _ e 1, rfl⟩ with h' | h'
    · refine Or.inl ?_
      have := key (i := 0) (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> assumption)
      rw [← range_inl] at this
      obtain ⟨a, ha⟩ := this
      exact ⟨a, ha.symm⟩
    · exact Or.inr (Or.inr (hmix h h'))
  · refine Or.inr (Or.inl ?_)
    have h' : (π X L).app _ e 1 = 1 := le_antisymm (Fin.le_last _) (h ▸ hle)
    have := key (i := 1) (stdSimplex.ext _ _ fun j ↦ by fin_cases j <;> assumption)
    rw [← range_inr] at this
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha.symm⟩

lemma vertex_cases (v : (join X L) _⦋0⦌) :
    (∃ x, v = (inl X L).app _ x) ∨ ∃ l, v = (inr X L).app _ l := by
  by_cases h : v ∈ (joinFiber (π X L) 0).obj _
  · rw [← range_inl] at h
    obtain ⟨a, ha⟩ := h
    exact Or.inl ⟨a, ha.symm⟩
  · have h := (notMem_joinFiber_zero_iff_mem_one _).1 h
    rw [← range_inr] at h
    obtain ⟨a, ha⟩ := h
    exact Or.inr ⟨a, ha.symm⟩

open Classical in
/-- The function on the vertices of a join given by functions on the vertices of its factors. -/
noncomputable def vertexDesc {T : Type*} (a : X _⦋0⦌ → T) (y : L _⦋0⦌ → T) (v : (join X L) _⦋0⦌) :
    T :=
  if h : v ∈ (joinFiber (univ X L).p 0).obj _ then a ((univ X L).left.app _ ⟨v, h⟩) else
    y ((univ X L).right.app _ ⟨v, (notMem_joinFiber_zero_iff_mem_one _).1 h⟩)

@[simp]
lemma vertexDesc_inl {T : Type*} (a : X _⦋0⦌ → T) (y : L _⦋0⦌ → T) (x : X _⦋0⦌) :
    vertexDesc a y ((inl X L).app _ x) = a x := by
  have h : (inl X L).app _ x ∈ (joinFiber (univ X L).p 0).obj _ :=
    range_inl_le_joinFiber X L _ ⟨x, rfl⟩
  exact (dite_eq_left h).trans (congrArg a (univ_left_app_inl_app x h))

@[simp]
lemma vertexDesc_inr {T : Type*} (a : X _⦋0⦌ → T) (y : L _⦋0⦌ → T) (l : L _⦋0⦌) :
    vertexDesc a y ((inr X L).app _ l) = y l := by
  have h : (inr X L).app _ l ∈ (joinFiber (univ X L).p 1).obj _ :=
    range_inr_le_joinFiber X L _ ⟨l, rfl⟩
  exact (dite_eq_right ((notMem_joinFiber_zero_iff_mem_one _).2 h)).trans
    (congrArg y (univ_right_app_inr_app l h))

/-! ### The simplices of a map given by join data -/

lemma homEquiv_symm_app_left (d : JoinData Y X L) {n : SimplexCategoryᵒᵖ} (v : Y.obj n)
    (hv : v ∈ (joinFiber d.p 0).obj _) :
    (join.homEquiv.symm d).app _ v = (inl _ _).app _ (d.left.app _ ⟨v, hv⟩) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (join.joinFiber_zero_ι_comp_homEquiv_symm d) n) ⟨v, hv⟩

lemma homEquiv_symm_app_right (d : JoinData Y X L) {n : SimplexCategoryᵒᵖ} (v : Y.obj n)
    (hv : v ∈ (joinFiber d.p 1).obj _) :
    (join.homEquiv.symm d).app _ v = (inr _ _).app _ (d.right.app _ ⟨v, hv⟩) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (join.joinFiber_one_ι_comp_homEquiv_symm d) n) ⟨v, hv⟩

lemma le_of_mem_joinFiber {m : ℕ} (p : Δ[m] ⟶ (Δ[1] : SSet.{u})) {i j : Fin (m + 1)}
    (hi : yonedaEquiv p i = 0) (hj : yonedaEquiv p j = 1) : i ≤ j := by
  by_contra h
  have h' : yonedaEquiv p j ≤ yonedaEquiv p i :=
    (yonedaEquiv p).down.toOrderHom.monotone (not_le.1 h).le
  rw [hi, hj] at h'
  exact absurd h' (by decide)

/-- An edge of a simplex from the part over `0` to the part over `1` goes to the edge between the
images of its vertices. -/
lemma homEquiv_symm_app_edge {m : ℕ} (d : JoinData Δ[m] X L) {i j : Fin (m + 1)}
    (hi : yonedaEquiv d.p i = 0) (hj : yonedaEquiv d.p j = 1) :
    (join.homEquiv.symm d).app _ (stdSimplex.edge m i j (le_of_mem_joinFiber d.p hi hj)) =
      mixed (d.left.app _ ⟨_, (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hi⟩)
        (d.right.app _ ⟨_, (obj₀Equiv_symm_mem_joinFiber_iff _ _ _).2 hj⟩) := by
  refine ext_mixed ?_ ?_ ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (homEquiv_symm_comp_π d) (op ⦋1⦌))
      (stdSimplex.edge m i j _)).trans (stdSimplex.ext _ _ fun k ↦ ?_)
    rw [stdSimplex.hom_app_apply]
    fin_cases k
    · exact hi
    · exact hj
  · rw [mixed, ← yonedaEquiv_comp, Category.assoc, join.map_π, ← stdSimplexIso_zero_zero_hom,
      Iso.inv_hom_id]
  · rw [δ_one_mixed, ← δ_naturality_apply, stdSimplex.δ_one_edge, homEquiv_symm_app_left]
  · rw [δ_zero_mixed, ← δ_naturality_apply, stdSimplex.δ_zero_edge, homEquiv_symm_app_right]

end join

namespace elements

variable {X Y K L : SSet.{u}} {b : K ⟶ finPointedOp.{u}} (h : join X L ⟶ K) (a : X _⦋0⦌ → ℕ)
  (y : L _⦋0⦌ → ℕ)

/-- The compatibility of a choice of elements at the vertices of a join with the edges. -/
structure JoinCompatible (b : K ⟶ finPointedOp.{u}) (h : join X L ⟶ K) (a : X _⦋0⦌ → ℕ)
    (y : L _⦋0⦌ → ℕ) : Prop where
  left (e : X _⦋1⦌) : finPointedOp.edgeAct ((join.inl X L ≫ h ≫ b).app _ e) (a (X.δ 0 e)) =
    a (X.δ 1 e) ∧ a (X.δ 1 e) ≠ 0
  right (e : L _⦋1⦌) : finPointedOp.edgeAct ((join.inr X L ≫ h ≫ b).app _ e) (y (L.δ 0 e)) =
    y (L.δ 1 e) ∧ y (L.δ 1 e) ≠ 0
  mixed (x : X _⦋0⦌) (l : L _⦋0⦌) :
    finPointedOp.edgeAct ((h ≫ b).app _ (join.mixed x l)) (y l) = a x

lemma JoinCompatible.left_ne_zero {b : K ⟶ finPointedOp.{u}} {h : join X L ⟶ K} {a : X _⦋0⦌ → ℕ}
    {y : L _⦋0⦌ → ℕ} (H : JoinCompatible b h a y) (x : X _⦋0⦌) : a x ≠ 0 := by
  have := (H.left (X.σ 0 x)).2
  rwa [show X.δ 1 (X.σ 0 x) = x from δ_comp_σ_succ_apply 0 x] at this

/-- The map from a join to the elements of a family given by compatible choices of elements on the
two factors. -/
noncomputable def joinLift (H : JoinCompatible b h a y) : join X L ⟶ elements b :=
  lift h (join.vertexDesc a y) fun e ↦ by
    obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨x, l, rfl⟩ := join.edge_cases e
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, join.vertexDesc_inl,
        join.vertexDesc_inl]
      exact H.left e
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, join.vertexDesc_inr,
        join.vertexDesc_inr]
      exact H.right e
    · rw [join.δ_zero_mixed, join.δ_one_mixed, join.vertexDesc_inl, join.vertexDesc_inr]
      exact ⟨H.mixed x l, H.left_ne_zero x⟩

variable {h a y}

@[reassoc (attr := simp)]
lemma joinLift_π (H : JoinCompatible b h a y) : joinLift h a y H ≫ π b = h := rfl

@[simp]
lemma num_joinLift_inl (H : JoinCompatible b h a y) (x : X _⦋0⦌) :
    num ((joinLift h a y H).app _ ((join.inl X L).app _ x)) = a x := by
  rw [joinLift, num_lift_app, join.vertexDesc_inl]

@[simp]
lemma num_joinLift_inr (H : JoinCompatible b h a y) (l : L _⦋0⦌) :
    num ((joinLift h a y H).app _ ((join.inr X L).app _ l)) = y l := by
  rw [joinLift, num_lift_app, join.vertexDesc_inr]

end elements

end SSet
