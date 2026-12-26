/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

/-!
# Pullback of modules along isomorphisms of functors of perfect rings

Let `F` and `G` be functors from perfect rings in which `p = 0` to types. If `η : F ⟶ G` is an
isomorphism, then the pullback of modules along `η` is an equivalence from the modules on `G` to
those on `F` (`TauCeti.PointModule.isEquivalence_pullback`), whose inverse is the pullback along the
inverse of `η`. An example is the isomorphism of a functor with the functor of points of a perfect
scheme which represents it. So a statement on categories of modules can be proved for one of
several descriptions of a functor.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G F' G' : PerfAlg.{u} p ⥤ Type u}

/-- Pullback of modules along an isomorphism of functors is an equivalence of categories. -/
instance isEquivalence_pullback (η : F ⟶ G) [IsIso η] :
    (pullback η).IsEquivalence :=
  -- Pullback along the identity is the identity functor, by definition.
  (CategoryTheory.Equivalence.mk (pullback η) (pullback (inv η))
    (eqToIso (congrArg pullback (IsIso.inv_hom_id η).symm) ≪≫ pullbackComp (inv η) η)
    ((pullbackComp η (inv η)).symm ≪≫
      eqToIso (congrArg pullback (IsIso.hom_inv_id η)))).isEquivalence_functor

/-- Let `η' : F' ⟶ G'` be a map of functors which agrees with `η : F ⟶ G` up to isomorphisms
`σ : F' ⟶ F` and `τ : G ⟶ G'`. If every morphism between the pullbacks of `τ^* N` and `τ^* M` along
`η` is the pullback of a unique morphism, then the same holds for `η'`, `N` and `M`. -/
theorem bijective_pullback_map_of_comp_eq {η : F ⟶ G} {η' : F' ⟶ G'} {σ : F' ⟶ F} {τ : G ⟶ G'}
    [IsIso σ] [IsIso τ] (h : σ ≫ η ≫ τ = η') {N M : PointModule G'}
    (hη : Function.Bijective
      fun φ : (pullback τ).obj N ⟶ (pullback τ).obj M ↦ (pullback η).map φ) :
    Function.Bijective fun φ : N ⟶ M ↦ (pullback η').map φ := by
  subst h
  -- The pullback along the composite is the composite of the pullbacks, up to isomorphism.
  let e : (pullback τ ⋙ pullback η) ⋙ pullback σ ≅ pullback (σ ≫ η ≫ τ) :=
    (pullbackComp σ (η ≫ τ) ≪≫ Functor.isoWhiskerRight (pullbackComp η τ) (pullback σ)).symm
  have he : (fun φ : N ⟶ M ↦ (pullback (σ ≫ η ≫ τ)).map φ) =
      (e.app N).homCongr (e.app M) ∘ ((pullback τ ⋙ pullback η) ⋙ pullback σ).map :=
    funext fun φ ↦ (NatIso.naturality_1 e φ).symm
  rw [he]
  have hσ := (Functor.FullyFaithful.ofFullyFaithful (pullback σ)).map_bijective
  have hτ := (Functor.FullyFaithful.ofFullyFaithful (pullback τ)).map_bijective
  exact (Equiv.bijective _).comp ((hσ _ _).comp (hη.comp (hτ N M)))

end TauCeti.PointModule
