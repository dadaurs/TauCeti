/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.BaseChange
public import TauCeti.Algebra.Category.KisinModule.DirectSum
public import TauCeti.Algebra.Category.KisinModule.Linearization
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# Minuscule Breuil–Kisin–Fargues modules

Let `S` be a perfect ring of characteristic `p`, for instance the tilt `O_C♭` of the ring of
integers of a perfectoid field, let `A = W(S)` with its Witt vector Frobenius `φ`, and let
`xiTilde = φ(ξ) ∈ A` be the cyclotomic period attached to `ε ∈ S` (`TauCeti.Perfectoid.xiTilde`).
For `S = O_C♭` the ring `A` is `A_inf`.

A **minuscule Breuil–Kisin–Fargues module** is a finite free `A`-module `M` with an injective
linear map `F : φ^*M → M` such that `xiTilde M ⊆ F(φ^*M) ⊆ M`. This is a Kisin module over
`(A, φ, xiTilde)` of height at most `1`, and `TauCeti.Perfectoid.MinusculeBKFModule p ε` is defined
as that full subcategory of `TauCeti.KisinModule`. The two descriptions agree by regularity of
`xiTilde`:

* from `F` with `xiTilde M ⊆ range F` one gets an object
  (`TauCeti.Perfectoid.MinusculeBKFModule.ofLinearization`), and its linearized Frobenius is `F`;
* every object has `F` injective with `xiTilde M ⊆ range F`
  (`TauCeti.Perfectoid.minuscule_iff_injective_and_smul_mem_range`); in particular, injectivity
  is automatic;
* morphisms are the linear maps commuting with `F`
  (`TauCeti.KisinModule.forall_hom_frobenius_iff`).

The cokernel of `F` is killed by `xiTilde`
(`TauCeti.Perfectoid.MinusculeBKFModule.smul_quotient_eq_zero`), and `F[1/xiTilde]` is bijective
(`TauCeti.Perfectoid.MinusculeBKFModule.bijective_localization_linearization`).

## Duality

The duality `M ↦ M^∨ ⊗ (A, xiTilde • φ)` carries `(M, φ_M)` to `M^∨` with the Frobenius `φ'`
determined by `(φ' f) (φ_M m) = xiTilde * φ (f m)`, that is, `φ' = xiTilde • (F^∨)⁻¹` after
inverting `xiTilde`. It is an anti-equivalence of the category with itself
(`TauCeti.Perfectoid.MinusculeBKFModule.duality`), and applying it twice recovers `F`
(`TauCeti.Perfectoid.MinusculeBKFModule.bidualIso`). It exchanges the unit object `(A, φ)` and
`(A, xiTilde • φ)`, and the objects with Frobenius matrices `diag(1, xiTilde)` and
`diag(xiTilde, 1)`.

The period `xiTilde` is a non-zero-divisor for every perfect ring of characteristic `p`
(`TauCeti.Perfectoid.xiTilde_mem_nonZeroDivisors`), in particular for `S = O_C♭`. The last check
below also needs that `xiTilde` is not a unit, which holds for `S = B♭`, with `B` a `p`-adically
complete domain, when `ε^(1/p)` has sharp a primitive `p`-th root of unity
(`PreTilt.not_isUnit_xiTilde`). It fails without this: over a perfect field `S` and for `ε ≠ 1`,
`xiTilde` is a unit of `W(S)`, and every finite free module with a Frobenius of finite height is
minuscule.

## Checks

* `(A, φ)` has bijective `F` (`TauCeti.Perfectoid.MinusculeBKFModule.range_linearization_unit`).
* `(A, xiTilde • φ)` has cokernel `A ⧸ (xiTilde)`
  (`TauCeti.Perfectoid.MinusculeBKFModule.range_linearization_twist`).
* `(A, xiTilde² • φ)` is a Kisin module of height `2` and is not minuscule
  (`PreTilt.not_minuscule_rankOne_xiTilde_sq`).

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Definition 4.22 and Remark 4.29.
* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525v4, Remark 4.1.11
  and Proposition 4.1.12.
-/

public section

noncomputable section

open CategoryTheory Module Opposite WittVector
open scoped ChangeOfRings

universe u

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type u} [CommRing S] [CharP S p] [PerfectRing S p] (ε : S)

/-- The property of a Kisin module over `(W(S), φ, xiTilde)` of being a minuscule
Breuil–Kisin–Fargues module: `xiTilde` kills the cokernel of the linearized Frobenius. -/
abbrev minuscule :
    ObjectProperty (KisinModule (frobenius : WittVector p S →+* WittVector p S) (xiTilde p ε)) :=
  KisinModule.heightLE frobenius (xiTilde p ε) 1

/-- The category of **minuscule Breuil–Kisin–Fargues modules** over `W(S)`, with respect to the
period `xiTilde p ε`: finite free modules `M` with a Frobenius whose linearization
`F : φ^*M → M` satisfies `xiTilde M ⊆ range F`. Morphisms are the linear maps commuting with the
Frobenii. -/
abbrev MinusculeBKFModule := (minuscule p ε).FullSubcategory

variable {p ε}

/-- A Kisin module over `(W(S), φ, xiTilde)` is minuscule when it has `xiTilde`-height at most
`1`. -/
theorem minuscule_iff
    {M : KisinModule (frobenius : WittVector p S →+* WittVector p S) (xiTilde p ε)} :
    minuscule p ε M ↔ M.frobenius.HasHeightLE (xiTilde p ε) 1 :=
  KisinModule.heightLE_iff

/-- For a non-zero-divisor `xiTilde`, a Kisin module over `(W(S), φ, xiTilde)` is minuscule exactly
when its linearized Frobenius `F : φ^*M → M` is injective and `xiTilde M ⊆ range F`. -/
theorem minuscule_iff_injective_and_smul_mem_range
    (M : KisinModule (frobenius : WittVector p S →+* WittVector p S) (xiTilde p ε)) :
    minuscule p ε M ↔ Function.Injective M.linearization.hom ∧
      ∀ m : M, xiTilde p ε • m ∈ LinearMap.range M.linearization.hom := by
  rw [minuscule_iff, M.hasHeightLE_iff_injective_and_smul_mem_range
    (xiTilde_mem_nonZeroDivisors p ε), pow_one]

namespace MinusculeBKFModule

/-- The minuscule Breuil–Kisin–Fargues module of a finite free module `M` with a linear map
`F : φ^*M → M` such that `xiTilde M ⊆ range F`. -/
@[expose] def ofLinearization (M : ModuleCat.{u} (WittVector p S)) [Module.Free (WittVector p S) M]
    [Module.Finite (WittVector p S) M] (F : (ModuleCat.extendScalars frobenius).obj M ⟶ M)
    (hF : ∀ m : M, xiTilde p ε • m ∈ LinearMap.range F.hom) : MinusculeBKFModule p ε where
  obj := KisinModule.ofLinearization M F ⟨1, by simpa using hF⟩
  property := by
    rw [minuscule_iff, KisinModule.hasHeightLE_iff_smul_mem_range_linearization,
      KisinModule.linearization_ofLinearization]
    exact fun m ↦ (pow_one (xiTilde p ε)).symm ▸ hF m

/-- The linearized Frobenius of `ofLinearization M F hF` is `F`. -/
theorem linearization_ofLinearization (M : ModuleCat.{u} (WittVector p S))
    [Module.Free (WittVector p S) M] [Module.Finite (WittVector p S) M]
    (F : (ModuleCat.extendScalars frobenius).obj M ⟶ M)
    (hF : ∀ m : M, xiTilde p ε • m ∈ LinearMap.range F.hom) :
    (ofLinearization M F hF).obj.linearization = F :=
  KisinModule.linearization_ofLinearization M F ⟨1, by simpa using hF⟩

/-- The cokernel of the linearized Frobenius of a minuscule Breuil–Kisin–Fargues module is killed
by `xiTilde`. -/
theorem smul_quotient_eq_zero (M : MinusculeBKFModule p ε)
    (x : M.obj ⧸ LinearMap.range M.obj.linearization.hom) : xiTilde p ε • x = 0 := by
  simpa using M.obj.hasHeightLE_iff_smul_quotient_eq_zero.mp
    (KisinModule.heightLE_iff.mp M.property) x

/-- The linearized Frobenius `F` of a minuscule Breuil–Kisin–Fargues module becomes bijective
after inverting `xiTilde`. -/
theorem bijective_localization_linearization (M : MinusculeBKFModule p ε) :
    Function.Bijective
      (M.obj.linearization.hom.baseChange (Localization.Away (xiTilde p ε))) :=
  KisinModule.bijective_baseChange_linearization
    (IsLocalization.Away.algebraMap_isUnit (xiTilde p ε)) M.obj

/-! ### Duality -/

section Duality

/-- The dual `M^∨ ⊗ (W(S), xiTilde • φ)` of a minuscule Breuil–Kisin–Fargues module: the module
`M^∨` with the Frobenius `φ'` such that `(φ' f) (φ_M m) = xiTilde * φ (f m)`. -/
abbrev dual (M : MinusculeBKFModule p ε) : MinusculeBKFModule p ε :=
  KisinModule.twistedDual (xiTilde_mem_nonZeroDivisors p ε) M

/-- The Frobenius `φ'` of the dual satisfies `(φ' f) (φ_M m) = xiTilde * φ (f m)`. -/
theorem dual_frobenius_apply (M : MinusculeBKFModule p ε) (f : Dual (WittVector p S) M.obj)
    (m : M.obj) :
    (show Dual (WittVector p S) M.obj from (dual M).obj.frobenius f) (M.obj.frobenius m) =
      xiTilde p ε * frobenius (f m) := by
  have h := (KisinModule.heightLE_iff.mp M.property).twistedDual_apply_apply
    (xiTilde_mem_nonZeroDivisors p ε) f m
  rwa [pow_one] at h

/-- The duality `M ↦ M^∨ ⊗ (W(S), xiTilde • φ)`, an anti-equivalence of the category of minuscule
Breuil–Kisin–Fargues modules with itself. On morphisms it is the transpose. -/
abbrev duality : (MinusculeBKFModule p ε)ᵒᵖ ≌ MinusculeBKFModule p ε :=
  KisinModule.twistedDualEquivalence frobenius 1 (xiTilde_mem_nonZeroDivisors p ε)

/-- The double-dual isomorphism, given by evaluation `M ≃ M^∨∨`. As a morphism it commutes with the
Frobenii, so applying the duality twice recovers the Frobenius of `M`. -/
abbrev bidualIso (M : MinusculeBKFModule p ε) : M ≅ dual (dual M) :=
  KisinModule.twistedBidualIso (xiTilde_mem_nonZeroDivisors p ε) M

end Duality

/-! ### Rank-one objects -/

variable (p ε) in
/-- The unit object `(W(S), φ)`. -/
abbrev unit : MinusculeBKFModule p ε :=
  KisinModule.rankOneOfDvd frobenius (one_dvd _)

variable (p ε) in
/-- The rank-one object `(W(S), xiTilde • φ)`. -/
abbrev twist : MinusculeBKFModule p ε :=
  KisinModule.rankOneOfDvd frobenius (pow_one (xiTilde p ε)).symm.dvd

/-- The Frobenius of the unit object is `φ`. -/
theorem unit_frobenius_apply (x : WittVector p S) :
    (unit p ε).obj.frobenius x = frobenius x :=
  (KisinModule.rankOne_frobenius_apply 1 ⟨1, one_dvd _⟩ x).trans (one_mul (frobenius x))

/-- The Frobenius of `(W(S), xiTilde • φ)` is `x ↦ xiTilde * φ x`. -/
theorem twist_frobenius_apply (x : WittVector p S) :
    (twist p ε).obj.frobenius x = xiTilde p ε * frobenius x :=
  KisinModule.rankOne_frobenius_apply (xiTilde p ε) ⟨1, (pow_one (xiTilde p ε)).symm.dvd⟩ x

/-- The linearized Frobenius of the unit object has zero cokernel. -/
theorem range_linearization_unit :
    LinearMap.range (unit p ε).obj.linearization.hom = ⊤ :=
  (KisinModule.range_linearization _).trans <|
    (LinearMap.span_range_smul_toSemilinearMap frobenius 1).trans Ideal.span_singleton_one

/-- The linearized Frobenius of `(W(S), xiTilde • φ)` has image the ideal `(xiTilde)`, so that its
cokernel is `W(S) ⧸ (xiTilde)`. -/
theorem range_linearization_twist :
    LinearMap.range (twist p ε).obj.linearization.hom = Ideal.span {xiTilde p ε} :=
  (KisinModule.range_linearization _).trans <|
    LinearMap.span_range_smul_toSemilinearMap frobenius (xiTilde p ε)

/-- Duality carries the unit object `(W(S), φ)` to `(W(S), xiTilde • φ)`. -/
def dualUnitIso : dual (unit p ε) ≅ twist p ε :=
  KisinModule.twistedDualRankOneIso (xiTilde_mem_nonZeroDivisors p ε) (by rw [one_mul, pow_one])

/-- Duality carries `(W(S), xiTilde • φ)` to the unit object `(W(S), φ)`. -/
def dualTwistIso : dual (twist p ε) ≅ unit p ε :=
  KisinModule.twistedDualRankOneIso (xiTilde_mem_nonZeroDivisors p ε) (by rw [mul_one, pow_one])

/-- The entries of the diagonal matrices `diag(1, xiTilde)` and `diag(xiTilde, 1)` have product
`xiTilde`. -/
theorem diag_mul_diag (i : Fin 2) :
    ![1, xiTilde p ε] i * ![xiTilde p ε, 1] i = xiTilde p ε ^ 1 := by
  fin_cases i <;> simp

/-- The dual of the rank-two object with Frobenius matrix `diag(1, xiTilde)` is the one with
Frobenius matrix `diag(xiTilde, 1)`. -/
def dualDiagIso :
    dual (KisinModule.piOfHeightLE fun i : Fin 2 ↦
        KisinModule.rankOneOfDvd frobenius (Dvd.intro _ (diag_mul_diag (p := p) (ε := ε) i))) ≅
      KisinModule.piOfHeightLE fun i : Fin 2 ↦
        KisinModule.rankOneOfDvd frobenius
          (Dvd.intro_left _ (diag_mul_diag (p := p) (ε := ε) i)) :=
  KisinModule.twistedDualPiRankOneIso (xiTilde_mem_nonZeroDivisors p ε) diag_mul_diag

/-! ### Base change -/

/-- Base change of minuscule Breuil–Kisin–Fargues modules along a ring homomorphism
`f : W(S) → W(S')` that commutes with the Frobenii and carries `xiTilde` to a unit multiple of
`xiTilde'`. Flatness of `f` is not needed. -/
abbrev baseChange {S' : Type u} [CommRing S'] [CharP S' p] [PerfectRing S' p] {ε' : S'}
    {f : WittVector p S →+* WittVector p S'} (hf : frobenius.comp f = f.comp frobenius)
    (hξ : Associated (f (xiTilde p ε)) (xiTilde p ε')) :
    MinusculeBKFModule p ε ⥤ MinusculeBKFModule p ε' :=
  KisinModule.baseChangeHeightLE hf hξ.dvd 1

end MinusculeBKFModule

end TauCeti.Perfectoid

/-! ### The case of a tilt -/

namespace PreTilt

open TauCeti TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [IsDomain A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {ε : PreTilt A p}

/-- The Kisin module `(W(A♭), xiTilde² • φ)` is not a minuscule Breuil–Kisin–Fargues module. -/
theorem not_minuscule_rankOne_xiTilde_sq
    (hε : IsPrimitiveRoot (untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p) :
    ¬ minuscule p ε (KisinModule.rankOne frobenius (xiTilde p ε) (xiTilde p ε ^ 2)
      ⟨2, dvd_rfl⟩) := by
  rw [minuscule_iff, KisinModule.hasHeightLE_rankOne_pow_frobenius_iff
    (xiTilde_mem_nonZeroDivisors p ε) (ε.not_isUnit_xiTilde hε)]
  decide

end PreTilt
