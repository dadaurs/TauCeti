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
those on `F` (`TauCeti.PointModule.pullbackEquivalence`), whose inverse is the pullback along the
inverse of `η`. An example is the isomorphism of a functor with the functor of points of a perfect
scheme which represents it. So a statement on categories of modules can be proved for one of
several descriptions of a functor.

## Main declarations

* `TauCeti.PointModule.pullbackEquivalence`: the equivalence.
* `TauCeti.PointModule.nonempty_iso_pullback_inv`: `e^* N ≅ M` gives `N ≅ (e⁻¹)^* M` for an
  isomorphism `e` of functors.
* `TauCeti.PointModule.bijective_pullback_map_of_comp_eq`: full faithfulness of pullback along a
  map of functors only depends on the map up to isomorphisms.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F G F' G' : PerfAlg.{u} p ⥤ Type u}

/-- Pullback of modules along an isomorphism `e : F ≅ G` of functors, as an equivalence of
categories with inverse the pullback along `e.inv`. -/
@[expose]
noncomputable def pullbackEquivalence (e : F ≅ G) : PointModule G ≌ PointModule F :=
  -- Pullback along the identity is the identity functor, by definition.
  .mk (pullback e.hom) (pullback e.inv)
    (eqToIso (congrArg pullback e.inv_hom_id.symm) ≪≫ pullbackComp e.inv e.hom)
    ((pullbackComp e.hom e.inv).symm ≪≫ eqToIso (congrArg pullback e.hom_inv_id))

/-- Pullback of modules along an isomorphism of functors is an equivalence of categories. -/
instance isEquivalence_pullback (η : F ⟶ G) [IsIso η] : (pullback η).IsEquivalence :=
  (pullbackEquivalence (asIso η)).isEquivalence_functor

/-- Let `e : F ≅ G`. If the pullback of `N` along `e` is isomorphic to `M`, then `N` is isomorphic
to the pullback of `M` along the inverse of `e`. -/
theorem nonempty_iso_pullback_inv (e : F ≅ G) {M : PointModule F} {N : PointModule G}
    (h : Nonempty ((pullback e.hom).obj N ≅ M)) : Nonempty (N ≅ (pullback e.inv).obj M) :=
  h.map fun α ↦ (pullbackEquivalence e).unitIso.app N ≪≫ (pullback e.inv).mapIso α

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
