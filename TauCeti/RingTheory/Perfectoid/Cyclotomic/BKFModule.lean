/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Quotient
public import TauCeti.Algebra.Category.BKFModule.RankOne
public import TauCeti.Algebra.Category.BKFModule.Semilinear
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# Breuil–Kisin–Fargues modules over `A_inf`

Let `S` be a perfect ring of characteristic `p`, let `W(S)` be its ring of Witt vectors with its
Frobenius automorphism `φ`, and let `ε ∈ S`. With `ξ = ∑ j < p, [ε^(1/p)]^j` and `ξ̃ = φ(ξ)`, the
**Breuil–Kisin–Fargues modules** over `W(S)` (`TauCeti.Perfectoid.BKFModule p ε`) are the finitely
presented `W(S)`-modules `M` with `M[1/p]` finite free over `W(S)[1/p]` and an isomorphism
`(φ^* M)[1/ξ̃] ≅ M[1/ξ̃]`; these are the modules `TauCeti.BKFModule` over the ring `W(S)` with
`ϖ = p` and `L = W(S)[1/ξ̃]`. For `S = O_C♭`, the tilt of the ring of integers of a perfectoid field
`C` with a compatible system of primitive `p`-power roots of unity `ε`, the ring `W(S)` is `A_inf`
and this is Definition 4.22 of Bhatt, Morrow and Scholze.

Since `φ` carries `ξ` to `ξ̃`, the Frobenius is equivalently a `φ`-semilinear isomorphism
`M[1/ξ] ≅ M[1/ξ̃]` (`TauCeti.Perfectoid.BKFModule.localizedFrobenius`,
`TauCeti.Perfectoid.BKFModule.ofLocalizedFrobenius`).

The examples of Bhatt, Morrow and Scholze are:

* the unit object `(A_inf, φ)`, `TauCeti.Perfectoid.BKFModule.unit p ε`;
* the torsion object `A_inf/p ^ n` with the Frobenius induced by `φ`,
  `TauCeti.Perfectoid.BKFModule.modPow p ε n`, which is not finite free for `n ≠ 0`; the case
  `n = 1` is `A_inf/p`;
* the twists `A_inf{n}`, `TauCeti.Perfectoid.BKFModule.twist p ε n`, on whose basis the linearized
  Frobenius is multiplication by `ξ̃ ^ (-n)`.

The period `μ = [ε] - 1` satisfies `φ(μ) = ξ̃ μ`, so `1 ↦ μ` is a morphism from the unit object to
`A_inf{1}` (`TauCeti.Perfectoid.BKFModule.unitToTwistOne`). This is the inclusion of
`A_inf ⊗ ℤ_p(1)`, on the basis given by `ε`, into `A_inf{1} = μ⁻¹ A_inf ⊗ ℤ_p(1)`. The two objects
are not isomorphic when `ε♯ = 1` and `ε ≠ 1`
(`TauCeti.Perfectoid.BKFModule.nonempty_twist_iso_iff`).

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22 and Examples 4.23 and 4.24.
-/

public section

noncomputable section

open CategoryTheory WittVector
open scoped ChangeOfRings

universe u

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- The **Breuil–Kisin–Fargues modules** over `W(S)`, for a perfect ring `S` of characteristic `p`
and `ε ∈ S`: finitely presented modules `M` with `M[1/p]` finite free and an isomorphism
`(φ^* M)[1/ξ̃] ≅ M[1/ξ̃]`, where `ξ̃ = φ(ξ)`. For `W(S) = A_inf` this is Definition 4.22 of Bhatt,
Morrow and Scholze, *Integral `p`-adic Hodge theory*. -/
abbrev BKFModule :=
  TauCeti.BKFModule (frobeniusEquiv p S : WittVector p S →+* WittVector p S)
    (Localization.Away (xiTilde p ε)) (p : WittVector p S)

namespace BKFModule

/-! ### The semilinear presentation -/

section Semilinear

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The isomorphism `W(S)[1/ξ] ≅ W(S)[1/ξ̃]` induced by the Frobenius. -/
def frobeniusAway : Localization.Away (xi p ε) ≃+* Localization.Away (xiTilde p ε) :=
  TauCeti.BKFModule.awayEquiv (frobeniusEquiv p S) (xiTilde_eq p ε).symm _ _

@[simp]
theorem frobeniusAway_algebraMap (x : WittVector p S) :
    frobeniusAway p ε (algebraMap _ _ x) = algebraMap _ _ (frobeniusEquiv p S x) :=
  TauCeti.BKFModule.awayEquiv_algebraMap _ _ _ _ x

private theorem comp_eq_frobeniusAway_comp :
    (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε))).comp
        (frobeniusEquiv p S : WittVector p S →+* WittVector p S) =
      (frobeniusAway p ε : _ →+* Localization.Away (xiTilde p ε)).comp
        (algebraMap (WittVector p S) (Localization.Away (xi p ε))) :=
  TauCeti.BKFModule.comp_algebraMap_eq_awayEquiv_comp _ _ _ _

variable {p ε}

/-- The `φ`-semilinear isomorphism `M[1/ξ] ≅ M[1/ξ̃]` of a Breuil–Kisin–Fargues module. -/
def localizedFrobenius (M : BKFModule p ε) :
    LocalizedModule (.powers (xi p ε)) M.carrier
        ≃ₛₗ[(frobeniusAway p ε : _ →+* Localization.Away (xiTilde p ε))]
      LocalizedModule (.powers (xiTilde p ε)) M.carrier :=
  TauCeti.BKFModule.localizedFrobenius _ (comp_eq_frobeniusAway_comp p ε) M

/-- The semilinear isomorphism `M[1/ξ] ≅ M[1/ξ̃]` sends `m / 1` to the Frobenius of `m`. -/
@[simp]
theorem localizedFrobenius_mk_one (M : BKFModule p ε) (m : M.carrier) :
    localizedFrobenius M (LocalizedModule.mk m 1) =
      (M.carrier.extendScalarsLocalizationIso (.powers (xiTilde p ε))).hom (M.frobenius m) :=
  TauCeti.BKFModule.localizedFrobenius_mk_one _ _ M m

section OfLocalizedFrobenius

variable (M : ModuleCat.{u} (WittVector p S)) [Module.FinitePresentation (WittVector p S) M]
  (hM : Module.Free (Localization.Away (p : WittVector p S))
    (LocalizedModule (.powers (p : WittVector p S)) M))
  (g : LocalizedModule (.powers (xi p ε)) M
      ≃ₛₗ[(frobeniusAway p ε : _ →+* Localization.Away (xiTilde p ε))]
    LocalizedModule (.powers (xiTilde p ε)) M)

/-- The Breuil–Kisin–Fargues module of a finitely presented module `M` with `M[1/p]` free and a
`φ`-semilinear isomorphism `M[1/ξ] ≅ M[1/ξ̃]`. -/
def ofLocalizedFrobenius : BKFModule p ε :=
  TauCeti.BKFModule.ofLocalizedFrobenius _ (comp_eq_frobeniusAway_comp p ε) M hM g

end OfLocalizedFrobenius

end Semilinear

end BKFModule

end TauCeti.Perfectoid
