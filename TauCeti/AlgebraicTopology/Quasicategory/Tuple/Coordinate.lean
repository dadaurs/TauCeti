/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Component
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Existence

/-!
# Coordinates given by subdiagrams

Let `b` be a cone of finite pointed sets over `K` and `x` an element at the cone point. If every
vertex `k` of `K` has at most one element which is sent to `x`, the coordinate of `b` at `x` is the
full subcomplex of `K` on the vertices which have such an element (`SSet.tuple.Coordinate.ofMono`).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- The triangle on a vertex of `X` and an edge of `L`. -/
lemma join.exists_triangle' {X L : SSet.{u}} (x : X _⦋0⦌) (e : L _⦋1⦌) :
    ∃ t : (join X L) _⦋2⦌, (join X L).δ 2 t = mixed x (L.δ 1 e) ∧
      (join X L).δ 0 t = (inr X L).app _ e ∧ (join X L).δ 1 t = mixed x (L.δ 0 e) := by
  have key (i : Fin 2) : (join X L).δ i.succ (yonedaEquiv ((join.coneIso 1).inv ≫
      join.map (yonedaEquiv.symm x) (yonedaEquiv.symm e))) = mixed x (L.δ i e) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_succ_comp_coneIso_inv_assoc, mixed,
      join.coneIso_zero, ← join.map_comp, Category.id_comp, stdSimplex.δ_comp_yonedaEquiv_symm]
  refine ⟨_, key 1, ?_, key 0⟩
  rw [← stdSimplex.yonedaEquiv_δ_comp, join.δ_zero_comp_coneIso_inv_assoc, join.inr_map,
    yonedaEquiv_comp, Equiv.apply_symm_apply]

namespace tuple

open finPointedOp

variable {C K L : SSet.{u}}

/-- The legs of the cone of a coordinate are the components of the legs of the cone of tuples. -/
lemma Coordinate.cone_app_mixed {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ}
    (S : Coordinate b x) (c : join Δ[0] K ⟶ tuple C) (hc : c ≫ proj C = b) (p : Δ[0] _⦋0⦌)
    (l : S.shape _⦋0⦌)
    (h : edgeAct ((proj C).app _ (c.app _ (join.mixed p (S.map.app _ l)))) (S.num l) ≠ 0) :
    (S.cone c hc).app _ (join.mixed p l) =
      component (c.app _ (join.mixed p (S.map.app _ l))) (S.num l) h := by
  refine evalOver_app_edge c hc ((elements.joinLift _ _ _ S.compatible).app _ (join.mixed p l))
    ?_ ?_ h
  · exact congrArg (c.app _) (join.map_mixed _ _ _ _)
  · rw [← δ_naturality_apply, join.δ_zero_mixed, elements.num_joinLift_inr]

/-- The edges of the diagram of a coordinate are components. -/
lemma Coordinate.diagram_app_edge {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ}
    (S : Coordinate b x) (q : K ⟶ tuple C) (hq : q ≫ proj C = join.inr _ _ ≫ b)
    (e : S.shape _⦋1⦌)
    (h : edgeAct ((proj C).app _ (q.app _ (S.map.app _ e))) (S.num (S.shape.δ 0 e)) ≠ 0) :
    (S.diagram q hq).app _ e =
      component (q.app _ (S.map.app _ e)) (S.num (S.shape.δ 0 e)) h := by
  refine evalOver_app_edge q hq (S.elements.app _ e) rfl ?_ h
  rw [← δ_naturality_apply, S.num_elements]

/-- For an edge `e : k ⟶ k'` of the diagram, the leg at `k'` of a cone of finite pointed sets is
the composite of `e` and the leg at `k`. -/
lemma edgeAct_mixed_edgeAct (b : join Δ[0] K ⟶ finPointedOp.{u}) (p : Δ[0] _⦋0⦌) (e : K _⦋1⦌)
    (a : ℕ) :
    edgeAct (b.app _ (join.mixed p (K.δ 1 e))) (edgeAct ((join.inr _ _ ≫ b).app _ e) a) =
      edgeAct (b.app _ (join.mixed p (K.δ 0 e))) a := by
  obtain ⟨t, h₂, h₀, h₁⟩ := join.exists_triangle' p e
  have := edgeAct_δ (b.app _ t) a
  rwa [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply, h₂, h₀, h₁] at this

variable {b : join Δ[0] K ⟶ finPointedOp.{u}} {x : ℕ}

/-- The coordinate at `x` given by a full subcomplex `i : L ⟶ K` on the vertices with an element
which is sent to `x`, if these elements are unique. -/
noncomputable def Coordinate.ofMono (i : L ⟶ K) [Mono i]
    (full : ∀ ⦃n : SimplexCategoryᵒᵖ⦄ (s : K.obj n), (∀ j, K.map (SimplexCategory.const ⦋0⦌ n.unop
      j).op s ∈ (Subcomplex.range i).obj _) → s ∈ (Subcomplex.range i).obj n)
    (num : L _⦋0⦌ → ℕ) (hx : IsElement b x)
    (hnum : ∀ p l, edgeAct (b.app _ (join.mixed p (i.app _ l))) (num l) = x)
    (huniq : ∀ p k a, IsValid (b.app _ ((join.inr _ _).app _ k)) a →
      edgeAct (b.app _ (join.mixed p k)) a = x → ∃ l, i.app _ l = k ∧ num l = a) :
    Coordinate b x where
  shape := L
  map := i
  num := num
  compatible :=
    { left := fun e ↦ by
        rw [join.inl_map_assoc, Category.id_comp]
        obtain rfl : e = stdSimplex.edge 0 0 0 le_rfl :=
          stdSimplex.ext _ _ fun j ↦ Subsingleton.elim (α := Fin 1) _ _
        exact hx
      right := fun e ↦ by
        let p : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
        rw [join.inr_map_assoc, NatTrans.comp_app, ConcreteCategory.comp_apply]
        have h := edgeAct_mixed_edgeAct b p (i.app _ e) (num (L.δ 0 e))
        rw [← δ_naturality_apply, ← δ_naturality_apply, hnum] at h
        have hv := isValid_edgeAct ((join.inr _ _ ≫ b).app _ (i.app _ e)) (num (L.δ 0 e))
        rw [← δ_naturality_apply, ← δ_naturality_apply] at hv
        obtain ⟨l, hl, hl'⟩ := huniq p _ _ hv h
        obtain rfl := injective_of_mono (i.app (op ⦋0⦌)) hl
        refine ⟨hl'.symm, fun h₀ ↦ hx.2 ?_⟩
        rw [← hnum p (L.δ 1 e), h₀, edgeAct_zero]
      mixed := fun p l ↦ by
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, join.map_mixed]
        exact hnum _ l }
  existsUnique {Z} r z hz hr := by
    let p : Δ[0] _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have key (v : Z _⦋0⦌) : ∃ l, i.app _ l = r.app _ v ∧ num l = z v := by
      refine huniq p _ _ ?_ (hr p v)
      have h := (hz (Z.σ 0 v)).1
      have h₀ : Z.δ 0 (Z.σ 0 v) = v := δ_comp_σ_self_apply 0 v
      have h₁ : Z.δ 1 (Z.σ 0 v) = v := δ_comp_σ_succ_apply 0 v
      rwa [h₀, h₁, σ_naturality_apply, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    have hrange : Subcomplex.range r ≤ Subcomplex.range i := by
      rintro n _ ⟨s, rfl⟩
      refine full _ fun j ↦ ?_
      rw [← NatTrans.naturality_apply]
      obtain ⟨l, hl, -⟩ := key (Z.map (SimplexCategory.const ⦋0⦌ n.unop j).op s)
      exact ⟨l, hl⟩
    let r' : Z ⟶ L := Subcomplex.lift r hrange ≫ inv (Subcomplex.toRange i)
    have hr' : r' ≫ i = r := by
      have : inv (Subcomplex.toRange i) ≫ i = (Subcomplex.range i).ι := by
        rw [IsIso.inv_comp_eq]
        rfl
      rw [Category.assoc, this]
      rfl
    refine ⟨r', ⟨hr', fun v ↦ ?_⟩, fun t ht ↦ ?_⟩
    · obtain ⟨l, hl, hl'⟩ := key v
      rw [← hl']
      refine congrArg num (injective_of_mono (i.app (op ⦋0⦌)) (.trans ?_ hl.symm))
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hr']
    · rw [← cancel_mono i, ht.1, hr']

end tuple

end SSet
