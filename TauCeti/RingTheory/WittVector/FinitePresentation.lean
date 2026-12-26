/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.Algebra.Module.FiniteFreeResolution.Basic
public import TauCeti.RingTheory.WittVector.Units
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ProjectiveDimension
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.RegularElement
import TauCeti.Algebra.Homology.ModuleCat.Perfect.FiniteProjectiveDimension
import TauCeti.Algebra.Module.FiniteFreeResolution.LocalRing
import TauCeti.RingTheory.Coherent.PowerTorsion

/-!
# Finitely presented modules over the Witt vectors of a perfect valuation ring

Let `V` be a perfect valuation ring of characteristic `p`, for instance the tilt `O_C♭` of the ring
of integers of a complete algebraically closed extension `C` of `ℚ_p`, for which
`W(V) = A_inf`. The ring `W(V)` is not coherent in general, but `W(V) ⧸ (p) = V` is a valuation
ring, and this makes the finitely presented `W(V)`-modules `M` such that `M[1/p]` is projective
over `W(V)[1/p]` well behaved: they have finite free resolutions of length at most `2`, and their
torsion submodules are killed by a power of `p`, finitely presented, and again have finite free
resolutions of length at most `2`. No condition on the rank or the value group of `V` is needed, so
fields are allowed.

In the results below `M[1/p]` is an arbitrary localization `g : M → Mₚ` of `M` at the powers of
`p`, a module over an arbitrary localization `Aₚ` of `W(V)`.

## Main results

* `WittVector.exists_torsion_eq_torsionBy_p_pow`: the torsion submodule of `M` is the
  `p ^ n`-torsion for some `n`.
* `WittVector.finitePresentation_torsion`: the torsion submodule of `M` is finitely presented.
* `WittVector.hasFiniteFreeResolutionLE_two`, `WittVector.hasFiniteFreeResolutionLE_two_torsion`,
  `WittVector.hasFiniteFreeResolutionLE_one_quotient_torsion`: finite free resolutions of `M`, of
  its torsion submodule and of `M` modulo torsion.
* `WittVector.isPerfect_singleFunctor_obj`, `WittVector.isPerfect_singleFunctor_obj_torsion`: `M`
  and its torsion submodule are perfect complexes of `W(V)`-modules.
* `WittVector.isZero_Tor_of_two_lt`, `WittVector.isZero_Tor_two_map`: `Tor_i(M, -)` vanishes for
  `i > 2`, and `Tor₂(M, W(B))` vanishes for a homomorphism from `V` to a reduced ring `B`, such as
  the residue field of `V`.
* `WittVector.hasFiniteFreeResolutionLE_one_of_isSMulRegular_teichmuller`,
  `WittVector.isZero_Tor_succ_map_of_isSMulRegular_teichmuller`: if `ϖ` is a pseudouniformizer of
  `V` and `M` has no `[ϖ]`-torsion, then `M` has a finite free resolution of length at most `1` and
  `Tor_i(M, W(B))` vanishes for `i > 0`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemma 4.9.
-/

public section

open CategoryTheory Limits Submodule TauCeti.Module

universe w u

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime]

section Quotient

variable {V : Type*} [CommRing V] [IsDomain V] [CharP V p] [PerfectRing V p]

/-- For a perfect domain `V` of characteristic `p`, the quotient `W(V) ⧸ (p) ≃ V` is a domain. -/
instance isDomain_quotient_span_p :
    IsDomain (WittVector p V ⧸ Ideal.span {(p : WittVector p V)}) :=
  quotientPEquiv.toMulEquiv.isDomain V

/-- For a perfect valuation ring `V` of characteristic `p`, the quotient `W(V) ⧸ (p) ≃ V` is a
valuation ring. -/
instance valuationRing_quotient_span_p [ValuationRing V] :
    ValuationRing (WittVector p V ⧸ Ideal.span {(p : WittVector p V)}) :=
  have : PreValuationRing (WittVector p V ⧸ Ideal.span {(p : WittVector p V)}) :=
    quotientPEquiv.symm.surjective.preValuationRing
      (quotientPEquiv (p := p) (k := V)).symm.toMulEquiv.toMulHom
  {}

end Quotient

section Torsion

variable {V : Type*} [CommRing V] {M : Type*} [AddCommGroup M] [Module (WittVector p V) M]
  [Module.FinitePresentation (WittVector p V) M]
  (Aₚ : Type*) {Mₚ : Type*} [CommRing Aₚ] [Algebra (WittVector p V) Aₚ]
  [IsLocalization.Away (p : WittVector p V) Aₚ]
  [AddCommGroup Mₚ] [Module (WittVector p V) Mₚ] [Module Aₚ Mₚ]
  [IsScalarTower (WittVector p V) Aₚ Mₚ] (g : M →ₗ[WittVector p V] Mₚ)
  [IsLocalizedModule (.powers (p : WittVector p V)) g] [Module.Projective Aₚ Mₚ]

include Aₚ g

/-- **The torsion is bounded.** Let `V` be a reduced ring and `M` a finitely presented
`W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then the torsion submodule of `M`
is the `p ^ n`-torsion for some `n`. -/
theorem exists_torsion_eq_torsionBy_p_pow [IsReduced V] :
    ∃ n : ℕ, torsion (WittVector p V) M =
      torsionBy (WittVector p V) M ((p : WittVector p V) ^ n) :=
  exists_torsion_eq_torsionBy_pow p_mem_nonZeroDivisors_of_isReduced Aₚ g

/-- **The torsion is finitely presented.** Let `V` be a perfect valuation ring of characteristic
`p` and `M` a finitely presented `W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`.
Then the torsion submodule of `M` is finitely presented (Bhatt–Morrow–Scholze, *Integral `p`-adic
Hodge theory*, Lemma 4.9 (ii)). -/
theorem finitePresentation_torsion [IsDomain V] [ValuationRing V] [CharP V p] [PerfectRing V p] :
    Module.FinitePresentation (WittVector p V) (torsion (WittVector p V) M) :=
  finitePresentation_torsion_of_projective_away Aₚ g p_mem_nonZeroDivisors_of_isReduced

end Torsion

/-- For a ring homomorphism from `V` to a reduced ring `B`, the element `p` of `W(V)` acts
injectively on `W(B)`. -/
private theorem isSMulRegular_p_restrictScalars_map {V B : Type u} [CommRing V] [CommRing B]
    [IsReduced B] (f : V →+* B) :
    IsSMulRegular ((ModuleCat.restrictScalars (WittVector.map (p := p) f)).obj
      (ModuleCat.of (WittVector p B) (WittVector p B))) (p : WittVector p V) := by
  intro x y hxy
  refine isSMulRegular_p_of_isReduced (p := p) (R := B) (WittVector p B) ?_
  simp only [ModuleCat.restrictScalars.smul_def, map_natCast] at hxy
  exact hxy

variable {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [CharP V p] [PerfectRing V p]
  {M : Type u} [AddCommGroup M] [Module (WittVector p V) M]
  [Module.FinitePresentation (WittVector p V) M]
  (Aₚ : Type*) {Mₚ : Type*} [CommRing Aₚ] [Algebra (WittVector p V) Aₚ]
  [IsLocalization.Away (p : WittVector p V) Aₚ]
  [AddCommGroup Mₚ] [Module (WittVector p V) Mₚ] [Module Aₚ Mₚ]
  [IsScalarTower (WittVector p V) Aₚ Mₚ] (g : M →ₗ[WittVector p V] Mₚ)
  [IsLocalizedModule (.powers (p : WittVector p V)) g] [Module.Projective Aₚ Mₚ]

include Aₚ g

/-! ### Finite free resolutions and perfectness -/

/-- **Finite free resolutions over `W(V)`.** Let `V` be a perfect valuation ring of characteristic
`p` and `M` a finitely presented `W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`.
Then `M` has a finite free resolution of length at most `2` (Bhatt–Morrow–Scholze, *Integral
`p`-adic Hodge theory*, Lemma 4.9 (i)). -/
theorem hasFiniteFreeResolutionLE_two : HasFiniteFreeResolutionLE (WittVector p V) 2 M :=
  isFPD_iff_hasFiniteFreeResolutionLE.mp <|
    isFPD_of_projective_away Aₚ g p_mem_nonZeroDivisors_of_isReduced

/-- Let `V` be a perfect valuation ring of characteristic `p` and `M` a finitely presented
`W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then the torsion submodule of `M`
has a finite free resolution of length at most `2` (Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge
theory*, Lemma 4.9 (ii)). -/
theorem hasFiniteFreeResolutionLE_two_torsion :
    HasFiniteFreeResolutionLE (WittVector p V) 2 (torsion (WittVector p V) M) :=
  isFPD_iff_hasFiniteFreeResolutionLE.mp <|
    isFPD_torsion_of_projective_away Aₚ g p_mem_nonZeroDivisors_of_isReduced

/-- Let `V` be a perfect valuation ring of characteristic `p` and `M` a finitely presented
`W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then the quotient of `M` by its
torsion submodule has a finite free resolution of length at most `1`. -/
theorem hasFiniteFreeResolutionLE_one_quotient_torsion :
    HasFiniteFreeResolutionLE (WittVector p V) 1 (M ⧸ torsion (WittVector p V) M) :=
  isFPD_iff_hasFiniteFreeResolutionLE.mp <|
    isFPD_quotient_torsion_of_projective_away Aₚ g p_mem_nonZeroDivisors_of_isReduced

section Perfect

variable [HasDerivedCategory.{w} (ModuleCat.{u} (WittVector p V))]

/-- **Perfectness over `W(V)`.** Let `V` be a perfect valuation ring of characteristic `p` and `M`
a finitely presented `W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then `M`,
placed in any degree, is a perfect complex of `W(V)`-modules (Bhatt–Morrow–Scholze, *Integral
`p`-adic Hodge theory*, Lemma 4.9 (i)). -/
theorem isPerfect_singleFunctor_obj (n : ℤ) :
    TauCeti.DerivedDeRham.IsPerfect (WittVector p V)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (WittVector p V)) n).obj
        (ModuleCat.of (WittVector p V) M)) :=
  (hasFiniteFreeResolutionLE_two Aₚ g).isFPD.isPerfect_singleFunctor_obj n

/-- **The torsion is perfect.** Let `V` be a perfect valuation ring of characteristic `p` and `M` a
finitely presented `W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then the torsion
submodule of `M`, placed in any degree, is a perfect complex of `W(V)`-modules
(Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*, Lemma 4.9 (ii)). -/
theorem isPerfect_singleFunctor_obj_torsion (n : ℤ) :
    TauCeti.DerivedDeRham.IsPerfect (WittVector p V)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (WittVector p V)) n).obj
        (ModuleCat.of (WittVector p V) (torsion (WittVector p V) M))) :=
  (hasFiniteFreeResolutionLE_two_torsion Aₚ g).isFPD.isPerfect_singleFunctor_obj n

end Perfect

/-! ### Vanishing of `Tor` -/

/-- **`Tor`-dimension at most two.** Let `V` be a perfect valuation ring of characteristic `p` and
`M` a finitely presented `W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then
`Tor_i(M, N) = 0` for every `i > 2` and every `W(V)`-module `N` (Bhatt–Morrow–Scholze, *Integral
`p`-adic Hodge theory*, Lemma 4.9 (iii)). -/
theorem isZero_Tor_of_two_lt (N : ModuleCat.{u} (WittVector p V)) {i : ℕ} (hi : 2 < i) :
    IsZero (((Tor (ModuleCat.{u} (WittVector p V)) i).obj
      (ModuleCat.of (WittVector p V) M)).obj N) :=
  ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE M N
    (isFPD_iff_hasProjectiveDimensionLE.mp (hasFiniteFreeResolutionLE_two Aₚ g).isFPD).2 hi

/-- **Vanishing of `Tor₂` with `W(B)`.** Let `V` be a perfect valuation ring of characteristic `p`
and `M` a finitely presented `W(V)`-module such that `M[1/p]` is projective over `W(V)[1/p]`. Then
`Tor₂(M, W(B)) = 0` for every homomorphism from `V` to a reduced ring `B`, in particular when `B` is
the residue field `k` of `V` (Bhatt–Morrow–Scholze, *Integral `p`-adic Hodge theory*,
Lemma 4.9 (iii)). -/
theorem isZero_Tor_two_map {B : Type u} [CommRing B] [IsReduced B] (f : V →+* B) :
    IsZero (((Tor (ModuleCat.{u} (WittVector p V)) 2).obj (ModuleCat.of (WittVector p V) M)).obj
      ((ModuleCat.restrictScalars (WittVector.map (p := p) f)).obj
        (ModuleCat.of (WittVector p B) (WittVector p B)))) :=
  ModuleCat.isZero_Tor_succ_of_projective_away Aₚ g _ (isSMulRegular_p_restrictScalars_map f)
    (isFPD_iff_hasProjectiveDimensionLE.mp (hasFiniteFreeResolutionLE_two Aₚ g).isFPD).2

section Teichmuller

variable {ϖ : V} (hϖ : ∀ a : V, a ≠ 0 → ∃ n : ℕ, a ∣ ϖ ^ n)
  (hM : IsSMulRegular M (teichmuller p ϖ))
include hϖ hM

/-- **Finite free resolutions of length one.** Let `V` be a perfect valuation ring of characteristic
`p` and `ϖ ∈ V` an element some power of which is divisible by any given nonzero element of `V`,
such as a nonzero topologically nilpotent element of `O_C♭`. Let `M` be a finitely presented
`W(V)`-module without `[ϖ]`-torsion such that `M[1/p]` is projective over `W(V)[1/p]`. Then `M` has
a finite free resolution of length at most `1`. -/
theorem hasFiniteFreeResolutionLE_one_of_isSMulRegular_teichmuller :
    HasFiniteFreeResolutionLE (WittVector p V) 1 M := by
  refine isFPD_iff_hasFiniteFreeResolutionLE.mp <|
    isFPD_one_of_projective_away Aₚ g p_mem_nonZeroDivisors_of_isReduced fun r hr x hpx hrx ↦ ?_
  -- Modulo `p`, `r` is the Teichmüller lift of `a = r₀ ≠ 0`, which divides a power of `[ϖ]`.
  rw [← ker_constantCoeff, RingHom.mem_ker] at hr
  obtain ⟨n, b, hb⟩ := hϖ _ hr
  have h : r - teichmuller p (constantCoeff r) ∈ Ideal.span {(p : WittVector p V)} := by
    rw [← ker_constantCoeff, RingHom.mem_ker, map_sub]
    simp
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have hax : teichmuller p (constantCoeff r) • x = 0 := by
    rw [← sub_sub_cancel r (teichmuller p (constantCoeff r)), ← hc, sub_smul, hrx, mul_smul, hpx,
      smul_zero, sub_zero]
  refine (hM.pow n) ?_
  simp only [smul_zero]
  rw [← map_pow, hb, map_mul, mul_comm, mul_smul, hax, smul_zero]

/-- **Vanishing of higher `Tor` with `W(B)` in the absence of `[ϖ]`-torsion.** Let `V` be a perfect
valuation ring of characteristic `p` and `ϖ ∈ V` an element some power of which is divisible by any
given nonzero element of `V`, such as a nonzero topologically nilpotent element of `O_C♭`. Let `M`
be a finitely presented `W(V)`-module without `[ϖ]`-torsion such that `M[1/p]` is projective over
`W(V)[1/p]`. Then `Tor_i(M, W(B)) = 0` for every `i > 0` and every homomorphism from `V` to a
reduced ring `B`, in particular when `B` is the residue field `k` of `V` (Bhatt–Morrow–Scholze,
*Integral `p`-adic Hodge theory*, Lemma 4.9 (iii)). -/
theorem isZero_Tor_succ_map_of_isSMulRegular_teichmuller {B : Type u} [CommRing B] [IsReduced B]
    (f : V →+* B) (i : ℕ) :
    IsZero (((Tor (ModuleCat.{u} (WittVector p V)) (i + 1)).obj
      (ModuleCat.of (WittVector p V) M)).obj
      ((ModuleCat.restrictScalars (WittVector.map (p := p) f)).obj
        (ModuleCat.of (WittVector p B) (WittVector p B)))) := by
  have hd := (isFPD_iff_hasProjectiveDimensionLE.mp
    (hasFiniteFreeResolutionLE_one_of_isSMulRegular_teichmuller Aₚ g hϖ hM).isFPD).2
  cases i with
  | zero =>
    exact ModuleCat.isZero_Tor_succ_of_projective_away Aₚ g _
      (isSMulRegular_p_restrictScalars_map f) hd
  | succ i => exact ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE M _ hd (by omega)

end Teichmuller

end WittVector
