/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.FixedRestriction
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Fiber
import TauCeti.CategoryTheory.Adhesive.PullbackHom

/-!
# Spaces of coherent lifts through trivial fibrations

When restriction from a class of extensions to the original diagrams is a trivial
fibration, all diagrams in any family extend at once. The choices form a contractible
Kan complex, even when extensions on a subfamily are already fixed. Taking the identity
family gives the space of coherent sections of restriction.
-/

public section

universe u

open CategoryTheory MorphismProperty MonoidalCategory MonoidalClosed

namespace SSet.ihomOver

variable {K L E B : SSet.{u}} {p : E ⟶ B}

/-- The space of lifts of any family through a trivial fibration is a contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_of_rlp_monomorphisms
    (hp : (monomorphisms SSet.{u}).rlp p) (f : K ⟶ B) :
    KanComplex (ihomOver p f : SSet) ∧ IsWeaklyContractible (ihomOver p f : SSet) := by
  have h : (monomorphisms SSet.{u}).rlp ((ihom K).map p) := by
    intro A A' i (_ : Mono i)
    exact (Adjunction.hasLiftingProperty_iff (ihom.adjunction K) i p).1
      (hp (K ◁ i) (monomorphisms.infer_property _))
  obtain ⟨h₁, h₂⟩ := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1 h
  rw [ihomOver_eq_fiber]
  exact ⟨inferInstance, h₂ _⟩

/-- The restriction of lifts through a trivial fibration to a subfamily is itself
a trivial fibration. -/
theorem rlp_pre_of_rlp_monomorphisms (hp : (monomorphisms SSet.{u}).rlp p)
    (f : K ⟶ B) (i : L ⟶ K) [Mono i] :
    (monomorphisms SSet.{u}).rlp (pre (p := p) (f := f) i) := by
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom i p
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_pre sq) (sq.rlp_monomorphisms hp)

/-- Prescribing a lift on a subfamily still leaves a contractible Kan complex of choices. -/
theorem fixedRestriction.kanComplex_and_isWeaklyContractible_of_rlp_monomorphisms
    (hp : (monomorphisms SSet.{u}).rlp p) (f : K ⟶ B) (i : L ⟶ K) [Mono i]
    (a : {a : L ⟶ E // a ≫ p = i ≫ f}) :
    KanComplex (fixedRestriction i a : SSet) ∧
      IsWeaklyContractible (fixedRestriction i a : SSet) := by
  obtain ⟨h₁, h₂⟩ := rlp_monomorphisms_iff_fibration_and_isWeaklyContractible_fiber.1
    (rlp_pre_of_rlp_monomorphisms hp f i)
  rw [fixedRestriction_eq_fiber]
  exact ⟨inferInstance, h₂ _⟩

end SSet.ihomOver
