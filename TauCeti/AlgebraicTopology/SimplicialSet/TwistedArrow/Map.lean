/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic

import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Domain
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.InitialVertex

/-!
# Twisted arrows in the total space of a left fibration

Let `q : E ⟶ B` be a left fibration. A twisted arrow `x ⟶ y` in `E` is determined, up to a
contractible choice, by `x` and its image in `B`: the map

  `twistedArrow E ⟶ Eᵒᵖ ×_{Bᵒᵖ} twistedArrow B`

is a trivial fibration (`SSet.twistedArrow.rlp_lift_left_map`). A section of this map, followed by
the projection `twistedArrow E ⟶ E` to the target, is the functor which sends an object `x` of `E`
and an arrow of `B` with source `q x` to the target of a lift of this arrow.

The lifting problem for `∂Δ[m] ⟶ Δ[m]` amounts to the extension of a map to `E` from the subcomplex
of `Δ[2 m + 1]` given by `∂Δ[m]` and the first copy of `Δ[m]`, whose inclusion is left anodyne.

## References

* J. Lurie, *Higher Algebra*, Section 5.2.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MorphismProperty

namespace SSet.twistedArrow

variable {E B : SSet.{u}}

/-- **Twisted arrows in the total space of a left fibration**: for a left fibration `q : E ⟶ B`, the
map from the twisted arrow simplicial set of `E` to the pullback of the one of `B` along
`Eᵒᵖ ⟶ Bᵒᵖ` is a trivial fibration. -/
theorem rlp_lift_left_map (q : E ⟶ B) [LeftFibration q] :
    (monomorphisms SSet.{u}).rlp (pullback.lift (left E) (map q) (map_left q).symm :
      twistedArrow E ⟶ pullback (opFunctor.map q) (left B)) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {a t} sq ↦ ?_⟩
  let b₁ : Δ[m] ⟶ E.op := t ≫ pullback.fst _ _
  let s : Δ[m] ⟶ twistedArrow B := t ≫ pullback.snd _ _
  have h₁ : a ≫ left E = ∂Δ[m].ι ≫ b₁ := by
    simpa [b₁] using sq.w =≫ pullback.fst _ _
  have h₂ : a ≫ map q = ∂Δ[m].ι ≫ s := by
    simpa [s] using sq.w =≫ pullback.snd _ _
  have h₃ : b₁ ≫ opFunctor.map q = s ≫ left B := by
    simp only [b₁, s, Category.assoc, pullback.condition]
  obtain ⟨φ, hφ₁, hφ₂, hφ⟩ := exists_domain_map False a b₁
    (const (opObjEquiv (b₁.app _ (stdSimplex.obj₀Equiv.symm 0)))) h₁ False.elim
  obtain ⟨c, hc, hc₁, hc₂⟩ := exists_ofMap_eq s
  have sq' : CommSq φ (domain ∂Δ[m] False).ι q c := ⟨by
    refine domain_hom_ext ?_ fun k σ hσ h ↦ ?_
    · refine (congrArg (q.app _) hφ₁).trans (Eq.trans ?_ hc₁.symm)
      rw [← yonedaEquiv_comp, ← h₃, yonedaEquiv_comp]
      rfl
    · refine (congrArg (q.app _) (hφ₂ k σ hσ h)).trans (Eq.trans ?_ (hc₂ k σ).symm)
      exact congr(objEquiv ($(h₂).app _ ⟨_, h⟩))⟩
  have := (leftAnodyneExtensions_domain_boundary_ι.{u} m).hasLiftingProperty q
  obtain ⟨h, h', -⟩ := hφ sq'.lift sq'.fac_left
  refine ⟨⟨ofMap sq'.lift, h, ?_⟩⟩
  ext1
  · simpa using h'
  · rw [Category.assoc, pullback.lift_snd, ← ofMap_comp, sq'.fac_right, hc]

end SSet.twistedArrow
