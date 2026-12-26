/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.Dual
public import TauCeti.Algebra.Category.BKFModule.Quotient
public import TauCeti.Algebra.Category.BKFModule.RankOne
public import TauCeti.Algebra.Category.BKFModule.Semilinear
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Units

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

Breuil–Kisin–Fargues modules are a symmetric monoidal category, by the instances of
`TauCeti.Algebra.Category.BKFModule.Monoidal`, in which `A_inf{m} ⊗ A_inf{n} ≅ A_inf{m + n}`
(`TauCeti.Perfectoid.BKFModule.twistTensorIso`), and the finite free ones are a rigid subcategory
(`TauCeti.BKFModule.freeRigidCategory`).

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

open CategoryTheory MonoidalCategory WittVector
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

/-- `W(S)[1/ξ] ≅ W(S)[1/ξ̃]` lies over the Frobenius of `W(S)`. -/
theorem comp_eq_frobeniusAway_comp :
    (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε))).comp
        (frobeniusEquiv p S : WittVector p S →+* WittVector p S) =
      (frobeniusAway p ε : Localization.Away (xi p ε) →+* Localization.Away (xiTilde p ε)).comp
        (algebraMap (WittVector p S) (Localization.Away (xi p ε))) :=
  TauCeti.BKFModule.comp_algebraMap_eq_awayEquiv_comp _ _ _ _

variable {p ε}

/-- The `φ`-semilinear isomorphism `M[1/ξ] ≅ M[1/ξ̃]` of a Breuil–Kisin–Fargues module. -/
def localizedFrobenius (M : BKFModule p ε) :
    LocalizedModule (.powers (xi p ε)) M.carrier
        ≃ₛₗ[(frobeniusAway p ε : Localization.Away (xi p ε) →+* Localization.Away (xiTilde p ε))]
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
      ≃ₛₗ[(frobeniusAway p ε : Localization.Away (xi p ε) →+* Localization.Away (xiTilde p ε))]
    LocalizedModule (.powers (xiTilde p ε)) M)

/-- The Breuil–Kisin–Fargues module of a finitely presented module `M` with `M[1/p]` free and a
`φ`-semilinear isomorphism `M[1/ξ] ≅ M[1/ξ̃]`. -/
@[expose] def ofLocalizedFrobenius : BKFModule p ε :=
  TauCeti.BKFModule.ofLocalizedFrobenius _ (comp_eq_frobeniusAway_comp p ε) M hM g

@[simp] theorem ofLocalizedFrobenius_carrier : (ofLocalizedFrobenius M hM g).carrier = M := (rfl)

/-- The semilinear isomorphism of the module defined by `g : M[1/ξ] ≅ M[1/ξ̃]` is `g`. -/
@[simp]
theorem localizedFrobenius_ofLocalizedFrobenius :
    localizedFrobenius (ofLocalizedFrobenius M hM g) = g :=
  TauCeti.BKFModule.localizedFrobenius_ofLocalizedFrobenius _ _ M hM g

end OfLocalizedFrobenius

/-- A Breuil–Kisin–Fargues module is the one defined by its isomorphism `M[1/ξ] ≅ M[1/ξ̃]`. -/
@[simp]
theorem ofLocalizedFrobenius_localizedFrobenius (M : BKFModule p ε) :
    ofLocalizedFrobenius M.carrier M.property.2.1 (localizedFrobenius M) = M :=
  TauCeti.BKFModule.ofLocalizedFrobenius_localizedFrobenius _ _ M

end Semilinear

/-! ### The unit and torsion objects -/

/-- The unit Breuil–Kisin–Fargues module: `W(S)` with its Witt vector Frobenius. -/
abbrev unit : BKFModule p ε :=
  TauCeti.BKFModule.unit _ _ _

/-- The Frobenius of the unit is the Witt vector Frobenius. -/
theorem unit_frobenius_apply (x : WittVector p S) :
    (unit p ε).frobenius x =
      ModuleCat.ExtendScalars.oneTmul
        (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
        (ModuleCat.of _ (WittVector p S)) (WittVector.frobenius x) :=
  TauCeti.BKFModule.unit_frobenius_apply _ x

/-- The torsion Breuil–Kisin–Fargues module `W(S)/p ^ n`, with the Frobenius induced by the Witt
vector Frobenius. For `n = 1` it is `A_inf/p`. -/
@[expose] def modPow (n : ℕ) : BKFModule p ε :=
  TauCeti.BKFModule.quotient (I := Ideal.span {(p : WittVector p S) ^ n})
    (Submodule.fg_span_singleton _)
    (by simp only [Ideal.map_span, Set.image_singleton, map_pow, map_natCast])
    ⟨n, Ideal.mem_span_singleton_self _⟩

@[simp] theorem modPow_carrier (n : ℕ) :
    (modPow p ε n).carrier =
      ModuleCat.of _ (WittVector p S ⧸ Ideal.span {(p : WittVector p S) ^ n}) := (rfl)

/-- The Frobenius of `W(S)/p ^ n` is induced by the Witt vector Frobenius. -/
@[simp]
theorem modPow_frobenius_mk (n : ℕ) (x : WittVector p S) :
    (modPow p ε n).frobenius (Ideal.Quotient.mk (Ideal.span {(p : WittVector p S) ^ n}) x) =
      ModuleCat.ExtendScalars.oneTmul
        (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
        (ModuleCat.of _ (WittVector p S ⧸ Ideal.span {(p : WittVector p S) ^ n}))
        (Ideal.Quotient.mk _ (WittVector.frobenius x)) :=
  TauCeti.BKFModule.quotient_frobenius_mk _ _ _ x

/-- For `n ≠ 0`, the Breuil–Kisin–Fargues module `W(S)/p ^ n` is not finite free. -/
theorem not_isFree_modPow [Nontrivial S] {n : ℕ} (hn : n ≠ 0) :
    ¬ TauCeti.BKFModule.isFree _ _ _ (modPow p ε n) := by
  refine TauCeti.BKFModule.not_isFree_quotient _ _ _ ?_ ?_
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact ((WittVector.isRegular_natCast (p := p) (R := S)).pow n).ne_zero
  · rw [Ne, Ideal.span_singleton_eq_top, isUnit_pow_iff hn, WittVector.isUnit_natCast_iff]
    exact not_not.mpr dvd_rfl

/-! ### The twists -/

/-- The **Breuil–Kisin–Fargues twist** `A_inf{n}`, on its chosen basis: `W(S)` with Frobenius
`x ↦ ξ̃ ^ (-n) • (1 ⊗ φ(x))`. -/
abbrev twist (n : ℤ) : BKFModule p ε :=
  TauCeti.BKFModule.twist _ _ _ (xiTilde p ε) n

/-- Twists add up under the tensor product: `A_inf{m} ⊗ A_inf{n} ≅ A_inf{m + n}`. -/
def twistTensorIso (m n : ℤ) : twist p ε m ⊗ twist p ε n ≅ twist p ε (m + n) :=
  TauCeti.BKFModule.twistTensorIso (xiTilde p ε) m n

/-- On the basis `1 / 1`, the semilinear Frobenius `A_inf{n}[1/ξ] ≅ A_inf{n}[1/ξ̃]` is
multiplication by `ξ̃ ^ (-n)`. -/
theorem localizedFrobenius_twist_mk_one (n : ℤ) :
    localizedFrobenius (twist p ε n) (LocalizedModule.mk (1 : WittVector p S) 1) =
      (((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (xiTilde p ε))
        (xiTilde p ε)).unit ^ (-n) : (Localization.Away (xiTilde p ε))ˣ) :
          Localization.Away (xiTilde p ε)) • LocalizedModule.mk (1 : WittVector p S) 1 := by
  refine (localizedFrobenius_mk_one (twist p ε n) (1 : WittVector p S)).trans ?_
  refine (congrArg _ (TauCeti.BKFModule.rankOne_frobenius_apply _ _ _)).trans ?_
  refine (map_smul _ _ _).trans (congrArg (_ • ·) ?_)
  rw [map_one, ModuleCat.ExtendScalars.oneTmul_apply]
  exact (ModuleCat.of _ (WittVector p S)).extendScalarsLocalizationIso_hom_one_tmul
    (.powers (xiTilde p ε)) (1 : WittVector p S)

/-- The morphism from the unit object to `A_inf{1}` with `1 ↦ μ`. It commutes with the Frobenii as
`φ(μ) = ξ̃ μ`. -/
def unitToTwistOne : unit p ε ⟶ twist p ε 1 :=
  (TauCeti.BKFModule.rankOneHomEquiv _ _ _).symm ⟨mu p ε, by
    rw [Units.val_one, mul_one, zpow_neg_one, Units.eq_inv_mul_iff_mul_eq, IsUnit.unit_spec,
      ← map_mul, ← frobeniusEquiv_mu_eq_xiTilde_mul]
    rfl⟩

/-- The morphism from the unit object to `A_inf{1}` is multiplication by `μ`. -/
@[simp]
theorem unitToTwistOne_hom_hom :
    (unitToTwistOne p ε).hom.hom = ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (mu p ε)) :=
  TauCeti.BKFModule.rankOneHomEquiv_symm_hom_hom _ _ _ _

variable {p ε} in
/-- Over a perfect domain with `ε ≠ 1` and `ξ̃` not a unit, the twists `A_inf{n}` are pairwise
non-isomorphic. In particular `A_inf{1}` is not the unit object. -/
theorem nonempty_twist_iso_iff [IsDomain S] (hε : ε ≠ 1) (hξ : ¬ IsUnit (xiTilde p ε)) {m n : ℤ} :
    Nonempty (twist p ε m ≅ twist p ε n) ↔ m = n :=
  TauCeti.BKFModule.nonempty_twist_iso_iff _ _ (xiTilde_mem_nonZeroDivisors p hε) hξ

end BKFModule

end TauCeti.Perfectoid

namespace PreTilt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [hp : Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] {ε : PreTilt R p}

/-- On the tilt of a `p`-adically complete ring in which `p` is not a unit, `ξ̃` is not a unit when
`ε♯ = 1`, because Fontaine's map sends it to `p`. -/
theorem not_isUnit_xiTilde (hε : ε.untilt = 1) : ¬ IsUnit (xiTilde p ε) := fun h ↦
  hp.out (fontaineTheta_xiTilde ε hε ▸ h.map (fontaineTheta R p))

/-- For a domain `R` such as `O_C`, and `ε` in its tilt such that the sharp of `ε ^ (1 / p)` is a
primitive `p`-th root of unity, the twists `A_inf{n}` are pairwise non-isomorphic
Breuil–Kisin–Fargues modules. -/
theorem nonempty_bkfModule_twist_iso_iff [IsDomain R]
    (hε : IsPrimitiveRoot (untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p) {m n : ℤ} :
    Nonempty (BKFModule.twist p ε m ≅ BKFModule.twist p ε n) ↔ m = n :=
  BKFModule.nonempty_twist_iso_iff (ε.ne_one_of_isPrimitiveRoot hε)
    (not_isUnit_xiTilde (ε.untilt_eq_one_of_isPrimitiveRoot hε))

end PreTilt
