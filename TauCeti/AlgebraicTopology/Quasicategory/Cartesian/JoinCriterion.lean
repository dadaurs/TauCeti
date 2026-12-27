/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.ConeExtension

/-!
# Cartesian edges and cones over a point

An edge of `X` is a cone `c : Δ[0] ⋆ Δ[0] ⟶ X` over a point. It is `p`-Cartesian if every map
`∂Δ[n + 1] ⋆ Δ[0] ⟶ X` which restricts to `c` at the last vertex of `∂Δ[n + 1]` extends to
`Δ[n + 1] ⋆ Δ[0]` over a given extension of its image under `p`
(`SSet.Edge.isCartesian_of_join`). This is the horn criterion for Cartesian edges, since the horn
`Λ[n + 2, n + 2]` is `∂Δ[n + 1] ⋆ Δ[0]`.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet

/-- The join of the last vertex of `Δ[n + 1]` with `Δ[0]` is the last edge of `Δ[n + 2]`. -/
lemma join.map_const_last_comp_stdSimplexIso_hom (n : ℕ) :
    join.map (const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) (𝟙 Δ[0]) ≫
      (join.stdSimplexIso.{u} (n + 1) 0).hom =
    (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm
      (stdSimplex.edge (n + 2) (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) (Fin.le_last _)) := by
  refine join.hom_ext_stdSimplex ?_ ?_ <;> refine yonedaEquiv.injective (stdSimplex.ext _ _ ?_)
  · intro j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [join.inl_map_assoc, ← Category.assoc (join.inl _ _), stdSimplex.yonedaEquiv_comp_apply,
      stdSimplex.yonedaEquiv_comp_apply, Equiv.apply_symm_apply]
    refine (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := n + 1) (m := 0) _).trans ?_
    refine .trans ?_ (congrArg (stdSimplex.edge (n + 2) _ _ _)
      (join.yonedaEquiv_inl_comp_stdSimplexIso_hom (n := 0) (m := 0) 0).symm)
    rfl
  · intro j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [join.inr_map_assoc, Category.id_comp, ← Category.assoc (join.inr _ _),
      stdSimplex.yonedaEquiv_comp_apply, Equiv.apply_symm_apply]
    refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n + 1) (m := 0) _).trans ?_
    refine .trans ?_ (congrArg (stdSimplex.edge (n + 2) _ _ _)
      (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := 0) (m := 0) 0).symm)
    rfl

variable {X S : SSet.{u}} {x y : X _⦋0⦌}

/-- The criterion for Cartesian edges in terms of joins with a point. -/
theorem Edge.isCartesian_of_join (f : Edge x y) (p : X ⟶ S)
    (H : ∀ (n : ℕ) (g : join (∂Δ[n + 1] : SSet) Δ[0] ⟶ X) (b : join Δ[n + 1] Δ[0] ⟶ S),
      join.map (boundary.last n) (𝟙 Δ[0]) ≫ g =
        (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm f.edge →
      join.map ∂Δ[n + 1].ι (𝟙 _) ≫ b = g ≫ p →
        ∃ G : join Δ[n + 1] Δ[0] ⟶ X, join.map ∂Δ[n + 1].ι (𝟙 _) ≫ G = g ∧ G ≫ p = b) :
    f.IsCartesian p := by
  refine isCartesian_of_hornFilling_last f p fun n σ₀ τ hσ hτ ↦ ?_
  let e := join.stdSimplexIso.{u} (n + 1) 0
  have hA := join.preimage_range_map_boundary_ι_id.{u} (n + 1)
  let k : join (∂Δ[n + 1] : SSet.{u}) Δ[0] ⟶ (Λ[n + 2, Fin.last (n + 2)] : SSet) :=
    Subcomplex.lift (join.map ∂Δ[n + 1].ι (𝟙 _) ≫ e.hom) (by
      refine le_trans ?_ hA.le
      rintro m _ ⟨s, rfl⟩
      refine ⟨s, ?_⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (show join.map ∂Δ[n + 1].ι (𝟙 _) = (join.map ∂Δ[n + 1].ι (𝟙 _) ≫ e.hom) ≫ e.inv by simp)
        m) s)
  have hk : k ≫ Λ[n + 2, Fin.last (n + 2)].ι = join.map ∂Δ[n + 1].ι (𝟙 _) ≫ e.hom := rfl
  obtain ⟨G, hG, hGp⟩ := H n (k ≫ σ₀) (e.hom ≫ τ) (by
    have h : join.map (boundary.last n) (𝟙 Δ[0]) ≫ k = (join.stdSimplexIso 0 0).hom ≫
        yonedaEquiv.symm (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
        (Fin.last (n + 2)) (Fin.le_last _) (by simp)) := by
      rw [← cancel_mono Λ[n + 2, Fin.last (n + 2)].ι, Category.assoc, hk, ← Category.assoc,
        ← join.map_comp, Category.comp_id, Category.assoc, yonedaEquiv_symm_comp]
      refine .trans ?_ (join.map_const_last_comp_stdSimplexIso_hom n)
      refine congrArg (fun v ↦ join.map v (𝟙 Δ[0]) ≫ e.hom) ?_
      rw [const_comp]
      exact congrArg const (boundary.vertex_val _ _)
    rw [← Category.assoc, h, Category.assoc, yonedaEquiv_symm_comp, hσ])
    (by rw [Category.assoc, hτ, ← Category.assoc, ← Category.assoc, hk])
  refine ⟨e.inv ≫ G, ?_, by rw [Category.assoc, hGp, Iso.inv_hom_id_assoc]⟩
  ext m ⟨s, hs⟩
  obtain ⟨q, hq⟩ := hA.ge _ hs
  have h₁ : k.app _ q = ⟨s, hs⟩ := by
    refine Subtype.ext ?_
    refine (congrArg (e.hom.app _) hq).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) s
  refine .trans ?_ (congrArg (σ₀.app _) h₁)
  refine (congrArg (G.app _) hq).symm.trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hG _) q

end SSet
