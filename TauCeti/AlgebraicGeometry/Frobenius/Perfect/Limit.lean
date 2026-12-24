/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect

/-!
# Limits of perfect schemes are perfect

The point of a limit cone over a nonempty diagram of perfect schemes is perfect: its absolute
Frobenius is the automorphism induced by the absolute Frobenii of the members, which are
isomorphisms and natural. In particular the limit of a cofiltered system of perfect schemes with
affine transition maps, formed in all schemes, is the limit in perfect schemes
(Bhatt–Scholze 2017, Proposition 3.12).

## Main results

* `AlgebraicGeometry.Scheme.isPerfect_of_isLimit`: a limit of perfect schemes is perfect.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Proposition 3.12.
-/

public section

open CategoryTheory Limits

universe u v w

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime]

/-- **A limit of perfect schemes is perfect.** The diagram has to be nonempty: the limit of the
empty diagram is `Spec ℤ`. -/
theorem isPerfect_of_isLimit {J : Type w} [Category.{v} J] [Nonempty J] {D : J ⥤ Scheme.{u}}
    {c : Cone D} (hc : IsLimit c) (hD : ∀ j, IsPerfect (D.obj j) p) : IsPerfect c.pt p := by
  have hp (j : J) : (p : Γ(D.obj j, ⊤)) = 0 := (hD j).natCast_eq_zero
  have hpt : (p : Γ(c.pt, ⊤)) = 0 :=
    natCast_eq_zero_of_hom (c.π.app (Classical.arbitrary J)) (hp _)
  -- The absolute Frobenii of the members form an automorphism of the diagram.
  let F : D ≅ D := NatIso.ofComponents (fun j ↦ asIso ((D.obj j).frobenius p (hp j)))
    fun f ↦ (frobenius_naturality (hp _) (hp _) (D.map f)).symm
  have hF : c.pt.frobenius p hpt = (hc.conePointsIsoOfNatIso hc F).hom :=
    hc.hom_ext fun j ↦ by
      rw [IsLimit.conePointsIsoOfNatIso_hom_comp, frobenius_naturality hpt (hp j)]
      rfl
  exact (isPerfect_iff_isIso hpt).2 (hF ▸ inferInstance)

end AlgebraicGeometry.Scheme
