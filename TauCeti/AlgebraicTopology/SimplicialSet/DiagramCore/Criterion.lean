/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Boundary
public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Exchange

/-!
# Detecting categorical equivalences by relative extension of diagrams

For a map of arbitrary simplicial sets and a quasicategory of coefficients,
we characterize equivalence on homotopy categories of diagrams by extension
over the map, with a prescribed parameter boundary. Parameters of dimension
zero and one require a comparison relative to the boundary, whereas
dimension two requires only existence of the extension of the boundary.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 1.9.
-/

public section

open CategoryTheory Simplicial MonoidalClosed

universe u

namespace SSet

open diagramCore

variable {K L A B : SSet.{u}}

/-- Extension along `f` of diagrams in `Q` parametrized by `B`, with a
comparison in the core constant after restriction along `i`. -/
@[expose]
def ExtendsDiagramsUpToEquivalence (f : L ⟶ K) (i : A ⟶ B) (Q : SSet.{u}) : Prop :=
  ∀ (v : L ⟶ (ihom B).obj Q) (a : K ⟶ (ihom A).obj Q), v ≫ (pre i).app Q = f ≫ a →
    ∃ u : K ⟶ (ihom B).obj Q, u ≫ (pre i).app Q = a ∧
      ∃ H : Δ[1] ⟶ ((ihom L).obj ((ihom B).obj Q)).core,
        stdSimplex.δ 1 ≫ H = vertex v ∧ stdSimplex.δ 0 ≫ H = vertex (f ≫ u) ∧
        H ≫ core.map ((ihom L).map ((pre i).app Q)) =
          stdSimplex.isTerminalObj₀.from _ ≫ vertex (f ≫ a)

lemma liftsBoundaryUpToEquivalence_pre_app_iff (f : L ⟶ K) (Q : SSet.{u}) (l : ℕ) :
    LiftsBoundaryUpToEquivalence ((pre f).app Q) l ↔
      ExtendsDiagramsUpToEquivalence f ∂Δ[l].ι Q := by
  constructor
  · intro h v a e
    obtain ⟨b, hb, hp⟩ := h (ihomSwapEquiv _ K Q a) (ihomSwapEquiv _ L Q v)
      (by rw [← ihomSwapEquiv_comp, ← e, ihomSwapEquiv_comp_pre_app])
    obtain ⟨u, rfl⟩ := (ihomSwapEquiv Δ[l] K Q).surjective b
    refine ⟨u, (ihomSwapEquiv _ K Q).injective ?_, ?_⟩
    · rwa [ihomSwapEquiv_comp_pre_app]
    · rw [← ihomSwapEquiv_comp, ← ihomSwapEquiv_comp,
        hasRelativeCorePath_ihomSwapEquiv_iff] at hp
      exact hp
  · intro h b t ht
    obtain ⟨a, rfl⟩ := (ihomSwapEquiv (∂Δ[l] : SSet) K Q).surjective b
    obtain ⟨v, rfl⟩ := (ihomSwapEquiv Δ[l] L Q).surjective t
    obtain ⟨u, hu, hp⟩ := h v a (by
      apply (ihomSwapEquiv _ L Q).injective
      rw [ihomSwapEquiv_comp_pre_app, ihomSwapEquiv_comp, ht])
    refine ⟨ihomSwapEquiv _ K Q u, ?_, ?_⟩
    · rw [← ihomSwapEquiv_comp_pre_app, hu]
    · rw [← ihomSwapEquiv_comp, ← ihomSwapEquiv_comp, hasRelativeCorePath_ihomSwapEquiv_iff]
      exact hp

/-- Exchange diagram variables when only the extension of the prescribed
restriction, without any comparison, is required. -/
lemma reflects_extension_pre_app_iff (f : L ⟶ K) (i : A ⟶ B) (Q : SSet.{u}) :
    (∀ (b : A ⟶ (ihom K).obj Q) (t : B ⟶ (ihom L).obj Q),
      b ≫ (pre f).app Q = i ≫ t → ∃ u : B ⟶ (ihom K).obj Q, i ≫ u = b) ↔
    (∀ (v : L ⟶ (ihom B).obj Q) (a : K ⟶ (ihom A).obj Q),
      v ≫ (pre i).app Q = f ≫ a → ∃ u : K ⟶ (ihom B).obj Q, u ≫ (pre i).app Q = a) := by
  constructor
  · intro h v a e
    obtain ⟨b, hb⟩ := h (ihomSwapEquiv _ K Q a) (ihomSwapEquiv _ L Q v)
      (by rw [← ihomSwapEquiv_comp, ← e, ihomSwapEquiv_comp_pre_app])
    obtain ⟨u, rfl⟩ := (ihomSwapEquiv B K Q).surjective b
    exact ⟨u, (ihomSwapEquiv _ K Q).injective (by rwa [ihomSwapEquiv_comp_pre_app])⟩
  · intro h b t ht
    obtain ⟨a, rfl⟩ := (ihomSwapEquiv A K Q).surjective b
    obtain ⟨v, rfl⟩ := (ihomSwapEquiv B L Q).surjective t
    obtain ⟨u, hu⟩ := h v a (by
      apply (ihomSwapEquiv _ L Q).injective
      rw [ihomSwapEquiv_comp_pre_app, ihomSwapEquiv_comp, ht])
    exact ⟨ihomSwapEquiv _ K Q u, by rw [← ihomSwapEquiv_comp_pre_app, hu]⟩

/-- Liu–Zheng, Lemma 1.9, for a fixed coefficient quasicategory. Neither
simplicial set need be a quasicategory and `f` need not be a monomorphism. -/
theorem isEquivalence_hoFunctor_map_pre_app_iff (f : L ⟶ K) (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence ↔
      ExtendsDiagramsUpToEquivalence f ∂Δ[0].ι Q ∧
      ExtendsDiagramsUpToEquivalence f ∂Δ[1].ι Q ∧
      ∀ (v : L ⟶ (ihom Δ[2]).obj Q) (a : K ⟶ (ihom (∂Δ[2] : SSet)).obj Q),
        v ≫ (pre ∂Δ[2].ι).app Q = f ≫ a →
        ∃ u : K ⟶ (ihom Δ[2]).obj Q, u ≫ (pre ∂Δ[2].ι).app Q = a := by
  change (mapHomotopyCategory ((pre f).app Q)).IsEquivalence ↔ _
  rw [isEquivalence_mapHomotopyCategory_iff_boundary, liftsBoundaryUpToEquivalence_pre_app_iff,
    liftsBoundaryUpToEquivalence_pre_app_iff, reflects_extension_pre_app_iff]

end SSet
