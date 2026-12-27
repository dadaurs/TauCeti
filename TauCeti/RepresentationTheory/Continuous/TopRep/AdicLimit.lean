/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicQuotient

/-!
# Complete adic representations as inverse limits

The linear lift out of a cone of adic reductions is continuous for the
adic topology, and equivariance can be checked in each quotient.
-/

public noncomputable section

namespace TopRep.AdicQuotient

open CategoryTheory Limits Opposite

variable {R G : Type*} [CommRing R] [TopologicalSpace R] [Monoid G]
  (I : Ideal R) (X : TopRep R G) (ht : X.hV3 = I.adicModuleTopology X.V)
  (s : Cone (diagram I X ht))

private abbrev coord (n : ℕ) : s.pt.V →ₗ[R] X.V ⧸ (I ^ n • ⊤ : Submodule R X.V) :=
  (s.π.app (op n)).hom.toContinuousLinearMap.toLinearMap

private theorem compatible {m n : ℕ} (h : m ≤ n) :
    Submodule.factorPow I X.V h ∘ₗ coord I X ht s n = coord I X ht s m := by
  ext x
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (s.w (homOfLE h).op) x)
  exact (map_apply I X ht h ((s.π.app (op n)).hom x)).symm

variable [IsAdicComplete I X.V]

private def lift : s.pt.V →ₗ[R] X.V :=
  IsAdicComplete.lift I (coord I X ht s) (compatible I X ht s)

private theorem proj_lift (n : ℕ) (x : s.pt.V) :
    (proj I X n).hom (lift I X ht s x) = (s.π.app (op n)).hom x := by
  rw [quotientπ_apply]
  exact IsAdicComplete.mk_lift I (compatible I X ht s) n x

private theorem continuous_lift : Continuous (lift I X ht s) := by
  rw [ht, Ideal.adicModuleTopology_eq_iInf_induced, continuous_iInf_rng]
  intro n
  rw [continuous_induced_rng]
  have e : (I ^ n • (⊤ : Submodule R X.V)).mkQ ∘ lift I X ht s = coord I X ht s n :=
    funext (IsAdicComplete.mk_lift I (compatible I X ht s) n)
  rw [e, ← (discrete I X ht n).eq_bot]
  exact (s.π.app (op n)).hom.continuous

private theorem eq_of_proj {x y : X.V} (h : ∀ n, (proj I X n).hom x = (proj I X n).hom y) :
    x = y := by
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro n
  have hn := h n
  rw [quotientπ_apply, quotientπ_apply] at hn
  exact hn

private def liftHom : s.pt ⟶ X :=
  ofHom
    { toContinuousLinearMap := ⟨lift I X ht s, continuous_lift I X ht s⟩
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro x
        change lift I X ht s (s.pt.ρ g x) = X.ρ g (lift I X ht s x)
        apply eq_of_proj I X
        intro n
        rw [proj_lift, hom_comm_apply (proj I X n), proj_lift]
        exact hom_comm_apply (s.π.app (op n)) g x }

/-- A complete representation with its adic topology is the limit of its reductions. -/
def isLimit : IsLimit (cone I X ht) where
  lift t := liftHom I X ht t
  fac t i := by
    ext x
    exact proj_lift I X ht t i.unop x
  uniq t m h := by
    ext x
    apply eq_of_proj I X
    intro n
    exact (ConcreteCategory.congr_hom (h (op n)) x).trans (proj_lift I X ht t n x).symm

end TopRep.AdicQuotient
