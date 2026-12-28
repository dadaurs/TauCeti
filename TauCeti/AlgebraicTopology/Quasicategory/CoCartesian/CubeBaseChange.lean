/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCartesian
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushoutBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local

/-!
# Detection of base change on components, for cubes

Let `q : Y ⟶ B` be a coCartesian fibration over a quasicategory and `b` a square in `B`. We give a
criterion for pushforward along `b` to preserve `q`-Cartesian edges. Let `Ψ k` be a family of cubes,
regarded as homotopies from `b` to squares `b k`, such that `q` satisfies the Segal condition for
the edges `Ψ k` over the vertices `(1, 0)` and `(1, 1)` of the square. If pushforward along the
squares `b k` and along the faces of the cubes over `{0} × Δ[1]` preserves Cartesian edges, then so
does pushforward along `b` (`SSet.PushforwardPreservesCartesian.of_isSegalAlong_cube`).
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {Y B : SSet.{u}} {q : Y ⟶ B} [CoCartesianFibration q] [Quasicategory B]

/-- The inclusion of the edge `{a} × Δ[1]` of the square. -/
noncomputable abbrev square.inclSnd (a : Fin 2) : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (const (stdSimplex.const 1 a _)) (𝟙 _)

namespace PushforwardPreservesCartesian

/-- **Detection of base change on components, for cubes.** -/
theorem of_isSegalAlong_cube {ι : Type v} [Finite ι] {b : Δ[1] ⊗ Δ[1] ⟶ B}
    {Ψ : ι → ((Δ[1] ⊗ Δ[1]) ⊗ Δ[1] ⟶ B)} (hΨ : ∀ k, ι₀ ≫ Ψ k = b)
    (hθ : ∀ k, ι₀ ≫ square.inclSnd 1 ▷ Δ[1] ≫ Ψ k = square.inclSnd 1 ≫ b)
    (hs : ∀ i : Fin 2,
      IsSegalAlong q fun k ↦ homotopyEdge (hθ k) (stdSimplex.obj₀Equiv.symm i))
    (h₀ : ∀ k, PushforwardPreservesCartesian q
      ((β_ _ _).hom ≫ square.inclSnd 0 ▷ Δ[1] ≫ Ψ k))
    (h₁ : ∀ k, PushforwardPreservesCartesian q (ι₁ ≫ Ψ k)) :
    PushforwardPreservesCartesian q b := by
  have := quasicategory_of_innerFibration q
  intro σ hσ hc hσ₀
  have hR (k : ι) := RelativeTransport.nonempty (q := q) (r := 𝟙 (Δ[1] ⊗ Δ[1])) (θ := Ψ k)
    (t := σ) (by rw [hσ, hΨ, Category.id_comp])
  let R (k : ι) := (hR k).some
  -- The transports of the two edges in the second direction.
  let S (a : Fin 2) (k : ι) : RelativeTransport q (square.inclSnd a ≫ σ) (𝟙 Δ[1])
      (square.inclSnd a ▷ Δ[1] ≫ Ψ k) :=
    { homotopy := square.inclSnd a ▷ _ ≫ (R k).homotopy
      ι₀_homotopy := by rw [ι₀_comp_assoc, (R k).ι₀_homotopy]
      homotopy_comp := by
        rw [Category.assoc, (R k).homotopy_comp, id_whiskerRight, id_whiskerRight,
          Category.id_comp, Category.id_comp]
      isCoCartesian := by
        rw [← (R k).precomp_homotopy]
        exact ((R k).precomp (square.inclSnd a)).isCoCartesian }
  have he {X : SSet.{u}} (τ : Δ[1] ⊗ Δ[1] ⟶ X) (a : Fin 2) :
      (square.edgeSnd τ a).edge = yonedaEquiv (square.inclSnd a ≫ τ) := by
    rw [square.edgeSnd_edge]
  have hS (a : Fin 2) (k : ι) : (square.edgeSnd (ι₁ ≫ (R k).homotopy) a).edge =
      yonedaEquiv (ι₁ ≫ (S a k).homotopy) := by
    rw [he, ι₁_comp_assoc]
  have key (k : ι) : (square.edgeSnd (ι₁ ≫ (R k).homotopy) 1).IsCartesian q := by
    refine h₁ k _ (by rw [Category.assoc, (R k).homotopy_comp, id_whiskerRight, Category.id_comp])
      (fun i ↦ ?_) ?_
    · let c := square.edgeFst (𝟙 (Δ[1] ⊗ Δ[1] : SSet.{u})) i
      have hc' {X : SSet.{u}} (τ : Δ[1] ⊗ Δ[1] ⟶ X) : (square.edgeFst τ i).edge =
          τ.app _ c.edge := by
        rw [square.edgeFst_edge, square.edgeFst_edge, Category.comp_id, yonedaEquiv_comp]
      obtain ⟨d, s, s', -, -⟩ := square.exists_compStruct ((R k).square c)
      have hd := CoCartesianFibration.isCoCartesian_of_compStruct
        ((hc i).of_edge_eq ((hc' σ).trans ((R k).square_edgeFst_zero c).symm))
        ((R k).isCoCartesian_edgeSnd_square c 1) s
      refine (((R k).isCoCartesian_edgeSnd_square c 0).right_of_compStruct hd s').of_edge_eq ?_
      rw [(R k).square_edgeFst_one, (R k).functor_fst]
      exact (hc' _).symm
    · exact ((h₀ k).isCartesian_transport (S 0 k) (hσ₀.of_edge_eq (he σ 0))).of_edge_eq
        (hS 0 k).symm
  have hσ₁ : yonedaEquiv.symm (square.edgeSnd σ 1).edge = square.inclSnd 1 ≫ σ := by
    rw [he, Equiv.symm_apply_apply]
  refine Edge.isCartesian_of_forall_isCartesian_transport hθ hs _ ?_
    (fun k ↦ { S 1 k with ι₀_homotopy := (S 1 k).ι₀_homotopy.trans hσ₁.symm })
    fun k ↦ (key k).of_edge_eq (hS 1 k)
  rw [he, ← yonedaEquiv_comp, Category.assoc, hσ]

end PushforwardPreservesCartesian

end SSet
