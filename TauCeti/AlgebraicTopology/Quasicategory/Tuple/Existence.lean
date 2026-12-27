/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Limit

/-!
# Existence of limits of tuples

A diagram `q : K ⟶ tuple C` has a limit as soon as its projection to `N(Fin_*ᵒᵖ)` has a limit
cone, all of whose coordinates have limits in `C`. Moreover the cones over the coordinates can be
prescribed.

## References

* J. Lurie, *Higher Algebra*, §2.4.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial

namespace SSet

/-- A map of joins preserves and reflects the simplices of the second factor. -/
lemma join.map_app_mem_range_inr_iff {K K' L L' : SSet.{u}} (f : K ⟶ K') (g : L ⟶ L')
    {n : SimplexCategoryᵒᵖ} (t : (join K L).obj n) :
    (join.map f g).app n t ∈ (Subcomplex.range (join.inr K' L')).obj _ ↔
      t ∈ (Subcomplex.range (join.inr K L)).obj _ := by
  have h : (joinFiber (join.π K' L') 1).preimage (join.map f g) = joinFiber (join.π K L) 1 := by
    rw [← join.map_π f g]
    rfl
  rw [join.range_inr, join.range_inr, ← h]
  rfl

/-- A simplex of `∂Δ[0] ⋆ K` lies in `K`, since `∂Δ[0]` is empty. -/
lemma join.range_map_boundary_zero_le {K : SSet.{u}} :
    Subcomplex.range (join.map ∂Δ[0].ι (𝟙 K)) ≤ Subcomplex.range (join.inr Δ[0] K) := by
  rintro n _ ⟨t, rfl⟩
  rw [join.map_app_mem_range_inr_iff, join.range_inr, mem_joinFiber_iff]
  intro j
  have hv : (join (∂Δ[0] : SSet.{u}) K).map (SimplexCategory.const ⦋0⦌ n.unop j).op t ∈
      (joinFiber (join.π _ K) 1).obj _ := by
    obtain ⟨x, -⟩ | ⟨l, hl⟩ := join.vertex_cases
      ((join (∂Δ[0] : SSet.{u}) K).map (SimplexCategory.const ⦋0⦌ n.unop j).op t)
    · exact (x.property fun a ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim
    · rw [← join.range_inr]
      exact ⟨l, hl.symm⟩
  have h := (mem_joinFiber_iff _ _ _).1 hv 0
  rw [NatTrans.naturality_apply] at h
  exact h

namespace tuple

variable {K C : SSet.{u}} {b : join Δ[0] K ⟶ finPointedOp.{u}} (q : K ⟶ tuple C)
  (hq : q ≫ proj C = join.inr _ _ ≫ b)

/-- The elements over the base of a cone given by a coordinate. -/
noncomputable def Coordinate.elements {x : ℕ} (S : Coordinate b x) :
    S.shape ⟶ elements (join.inr _ _ ≫ b) :=
  elements.lift S.map S.num fun e ↦ by
    have h := S.compatible.right e
    rwa [join.inr_map_assoc] at h

@[reassoc (attr := simp)]
lemma Coordinate.elements_π {x : ℕ} (S : Coordinate b x) :
    S.elements ≫ SSet.elements.π _ = S.map := rfl

@[simp]
lemma Coordinate.num_elements {x : ℕ} (S : Coordinate b x) (v : S.shape _⦋0⦌) :
    SSet.elements.num (S.elements.app _ v) = S.num v :=
  SSet.elements.num_lift_app _ _ _ v

/-- The diagram in `C` formed by the values of a diagram of tuples at a coordinate. -/
noncomputable def Coordinate.diagram {x : ℕ} (S : Coordinate b x) : S.shape ⟶ C :=
  S.elements ≫ evalOver q hq

lemma Coordinate.inr_cone {x : ℕ} (S : Coordinate b x) (c : join Δ[0] K ⟶ tuple C)
    (hc : c ≫ proj C = b) (h : join.inr _ _ ≫ c = q) :
    join.inr _ _ ≫ S.cone c hc = S.diagram q hq := by
  subst h
  have e : join.inr _ _ ≫ elements.joinLift _ _ _ S.compatible =
      S.elements ≫ elements.map b (join.inr _ _) := by
    refine elements.hom_ext ?_ fun v ↦ ?_
    · rw [Category.assoc, elements.joinLift_π, join.inr_map]
      rfl
    · exact (elements.num_joinLift_inr S.compatible _).trans (S.num_elements v).symm
  rw [Coordinate.cone, reassoc_of% e, map_evalOver]
  rfl

/-- There is a cone of tuples with a prescribed base, projection and coordinates. -/
theorem exists_cone (S : ∀ x, IsElement b x → Coordinate b x)
    (γ : ∀ x hx, join Δ[0] (S x hx).shape ⟶ C)
    (hγ : ∀ x hx, join.inr _ _ ≫ γ x hx = (S x hx).diagram q hq) :
    ∃ (c : join Δ[0] K ⟶ tuple C) (hc : c ≫ proj C = b), join.inr _ _ ≫ c = q ∧
      ∀ x hx, (S x hx).cone c hc = γ x hx := by
  let i := join.inr Δ[0] K
  let g : (Subcomplex.range i : SSet) ⟶ tuple C := inv (Subcomplex.toRange i) ≫ q
  have hg : Subcomplex.toRange i ≫ g = q := IsIso.hom_inv_id_assoc _ _
  have hbA : (Subcomplex.range i).ι ≫ b = g ≫ proj C := by
    rw [← cancel_epi (Subcomplex.toRange i), ← Category.assoc, ← Category.assoc, hg]
    exact hq.symm
  have hid : (const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) : Δ[0] ⟶ Δ[0]) = 𝟙 _ :=
    yonedaEquiv.injective (stdSimplex.ext _ _ fun _ ↦ Fin.ext (by omega))
  have hc : join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last 0))) (𝟙 K) ≫ b = b := by
    rw [hid, join.map_id, Category.id_comp]
  let S' (x : {x : ℕ // finPointedOp.descend (top b) x 0 ≠ 0}) : Coordinate b x :=
    S x (isElement_of_ne_zero hc x.property)
  obtain ⟨c, hcb, hcq, hcγ⟩ := exists_extension_of_existsUnique g hbA
    (fun x ↦ join Δ[0] (S' x).shape) (fun x ↦ (S' x).lift hc x.property) (fun m s hs ↦ by
      induction m using Opposite.rec with | op m
      induction m using SimplexCategory.rec with | _ m
      exact existsUnique_lift hc S' s fun h ↦ hs (join.range_map_boundary_zero_le _ h))
    (fun x ↦ γ x _) fun x ↦ by
      ext k p
      obtain ⟨p, hp⟩ := p
      have hp' := (join.map_app_mem_range_inr_iff (𝟙 _) (S' x).map p).1 hp
      obtain ⟨l, rfl⟩ := hp'
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hγ x _) k) l).trans ?_
      have e : join.inr _ _ ≫ (S' x).lift hc x.property ≫ elements.π b =
          (S' x).map ≫ join.inr _ _ := by
        rw [(S' x).lift_π, join.inr_map]
      refine ev_eq_of_eq ?_ (snd_eq_of_num (S' x).elements
        (join.inr _ _ ≫ (S' x).lift hc x.property) (fun v ↦ ?_) l) _ _
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hg k)
          ((S' x).map.app k l)).symm.trans
          (congrArg (g.app k) (Subtype.ext ?_))
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app e k) l).symm
      · exact ((S' x).num_elements v).trans
          (elements.num_joinLift_inr ((S' x).joinCompatible b hc x.property) _).symm
  have hcone (x hx) : (S x hx).cone c hcb = γ x hx := by
    refine .trans ?_ (hcγ ⟨x, hx.descend_ne_zero⟩)
    refine congrArg (· ≫ evalOver c hcb) (elements.hom_ext rfl fun v ↦ ?_)
    refine (num_lift_cone hc (S x hx) hx.descend_ne_zero v).symm.trans ?_
    rw [hid, join.map_id, Category.id_comp]
  refine ⟨c, hcb, ?_, hcone⟩
  rw [← hg, ← hcq]
  rfl

/-- **Existence of limits of tuples.** -/
theorem exists_isLimitCone (hb : IsLimitCone b) (S : ∀ x, IsElement b x → Coordinate b x)
    (γ : ∀ x hx, join Δ[0] (S x hx).shape ⟶ C)
    (hγ : ∀ x hx, join.inr _ _ ≫ γ x hx = (S x hx).diagram q hq)
    (hγ' : ∀ x hx, IsLimitCone (γ x hx)) :
    ∃ (c : join Δ[0] K ⟶ tuple C) (hc : c ≫ proj C = b), join.inr _ _ ≫ c = q ∧
      IsLimitCone c ∧ ∀ x hx, (S x hx).cone c hc = γ x hx := by
  obtain ⟨c, hc, hcq, hcone⟩ := exists_cone q hq S γ hγ
  refine ⟨c, hc, hcq, isLimitCone_of_coordinate hb S c hc fun x hx ↦ ?_, hcone⟩
  rw [hcone]
  exact hγ' x hx

end tuple

end SSet
