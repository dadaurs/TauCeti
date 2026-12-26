/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.RingTheory.Patching.TwoCharts
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Perfectoid.Integral.Tilt
import TauCeti.RingTheory.Perfectoid.PuncturedSpectrum.Lattice
import TauCeti.RingTheory.Regular.PrimePair
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Units

/-!
# Vector bundles on the punctured spectrum of `A_inf`

Let `V` be a perfect valuation ring of characteristic `p` and `A = W(V)`; the example is
`A_inf = W(𝒪_C^♭)`. Let `x ∈ A` be an element whose zeroth coordinate is nonzero, such as a
Teichmüller representative `[ϖ]` with `ϖ ≠ 0`. This file proves that finite projective `A`-modules
are equivalent to vector bundles on `D(p) ∪ D(x) ⊆ Spec A`, described by gluing data: a finite
projective module over `A[1/p]`, one over `A[1/x]`, and an isomorphism between their base changes to
`A[1/(p x)]`. The inverse functor takes global sections, that is, the fibre product of the two
modules over the overlap, and global sections are in fact finite free.

If the zeroth coordinate `x₀` generates an ideal of `V` with radical the maximal ideal, then the
maximal ideal of `A` is the radical of `(p, x)`, so `D(p) ∪ D(x)` is the complement of the closed
point of `Spec A`. This holds for every nonunit `x₀ ≠ 0` when `V` has rank one
(`TauCeti.radical_span_singleton_eq_maximalIdeal_of_ringKrullDim_le_one`). For other `x` the closed
set complementary to `D(p) ∪ D(x)` may contain further points, and the results hold all the same.

## Main results

* `TauCeti.WittVector.isWeaklyRegular_natCast_cons_singleton`: the sequence `p, x` is weakly
  regular on `W(V)`.
* `TauCeti.WittVector.isLocalRing`: the Witt vectors of a local ring of characteristic `p` form a
  local ring.
* `TauCeti.WittVector.radical_span_pair_eq_maximalIdeal`: if the maximal ideal of `V` is the radical
  of `(x₀)`, the maximal ideal of `W(V)` is the radical of `(p, x)`.
* `TauCeti.WittVector.nonempty_basis_of_isWeaklyRegular`: a `W(V)`-module on which `p, x` is weakly
  regular, and which is finite projective after inverting `p` and after inverting `x`, is finite
  free. The module is not assumed to be finitely generated.
* `TauCeti.WittVector.nonempty_basis_sections`: the global sections of a vector bundle on
  `D(p) ∪ D(x)` are finite free over `W(V)`.
* `TauCeti.WittVector.puncturedSpectrumEquiv`: the equivalence of categories.

* `PreTilt.exists_radical_span_singleton_eq_maximalIdeal`: for an integral perfectoid valuation ring
  `O` of rank one with `p ≠ 0`, the maximal ideal of `O♭` is the radical of a nonzero principal
  ideal.

The equivalence for bundles on the open subscheme itself is in
`TauCeti.AlgebraicGeometry.PuncturedSpectrum.WittVector`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Lemma 4.6.
-/

public section

open CategoryTheory IsLocalRing Module RingTheory.Sequence TensorProduct

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [CharP V p]

local notation "𝕎" => _root_.WittVector p

/-- If the zeroth coordinate of `x` is nonzero, the sequence `p, x` is weakly regular on `W(V)`:
`p` is a non-zero-divisor, and `x` is one modulo `p`, since `W(V) ⧸ (p) = V` is a domain. -/
theorem isWeaklyRegular_natCast_cons_singleton [IsDomain V] [PerfectRing V p] {x : 𝕎 V}
    (hx : x.coeff 0 ≠ 0) : IsWeaklyRegular (𝕎 V) [(p : 𝕎 V), x] :=
  isWeaklyRegular_pair_of_dvd_mul_left
    _root_.WittVector.isRegular_natCast.left.isSMulRegular fun y hy ↦ by
      rw [← Ideal.mem_span_singleton, _root_.WittVector.mem_span_p_iff_coeff_zero_eq_zero] at hy ⊢
      rw [_root_.WittVector.mul_coeff_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left hx

/-- In characteristic `p`, the Witt vectors of a local ring form a local ring. -/
instance isLocalRing [IsLocalRing V] : IsLocalRing (𝕎 V) :=
  have : IsLocalHom (_root_.WittVector.constantCoeff (p := p) (R := V)) :=
    ⟨fun _ ha ↦ _root_.WittVector.isUnit_iff_isUnit_coeff_zero.mpr ha⟩
  RingHom.domain_isLocalRing (_root_.WittVector.constantCoeff (p := p) (R := V))

/-- Let `V` be a perfect local ring of characteristic `p`, and let `x ∈ W(V)`. If the zeroth
coordinate `x₀` generates an ideal of `V` with radical the maximal ideal, then the maximal ideal of
`W(V)` is the radical of `(p, x)`. -/
theorem radical_span_pair_eq_maximalIdeal [IsLocalRing V] [PerfectRing V p] {x : 𝕎 V}
    (hx : (Ideal.span {x.coeff 0}).radical = maximalIdeal V) :
    (Ideal.span {(p : 𝕎 V), x}).radical = maximalIdeal (𝕎 V) := by
  let φ : 𝕎 V →+* V := _root_.WittVector.constantCoeff
  have hφ (a : 𝕎 V) : a ∈ maximalIdeal (𝕎 V) ↔ φ a ∈ (Ideal.span {x.coeff 0}).radical := by
    rw [hx]
    exact _root_.WittVector.isUnit_iff_isUnit_coeff_zero.not
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).mpr ?_) fun a ha ↦ ?_
  · rw [Ideal.span_le, Set.pair_subset_iff]
    refine ⟨(hφ _).mpr ?_, (hφ _).mpr (Ideal.le_radical (Ideal.mem_span_singleton_self _))⟩
    rw [map_natCast, CharP.cast_eq_zero]
    exact zero_mem _
  -- Write `a₀ ^ n = x₀ u`; then `a ^ n - x [u]` has zeroth coordinate zero, so it lies in `(p)`.
  obtain ⟨n, hn⟩ := (hφ a).mp ha
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hn
  refine ⟨n, ?_⟩
  have h : a ^ n - x * _root_.WittVector.teichmuller p u ∈ Ideal.span {(p : 𝕎 V)} := by
    rw [_root_.WittVector.mem_span_p_iff_coeff_zero_eq_zero]
    change φ (a ^ n - x * _root_.WittVector.teichmuller p u) = 0
    rw [map_sub, map_pow, map_mul, hu, sub_eq_zero]
    exact congrArg _ (_root_.WittVector.teichmuller_coeff_zero p u).symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h
  exact Ideal.mem_span_pair.mpr ⟨c, _root_.WittVector.teichmuller p u, by linear_combination -hc⟩

variable [IsDomain V] [ValuationRing V] [PerfectRing V p]

/-- **Extension of vector bundles over the closed point of `Spec A_inf`**, module form
(Bhatt–Morrow–Scholze, Lemma 4.6). Let `V` be a perfect valuation ring of characteristic `p` and
let `x ∈ W(V)` have nonzero zeroth coordinate. If `p, x` is weakly regular on the `W(V)`-module `M`,
and `M` becomes finite projective after inverting `p` and after inverting `x`, then `M` is finite
free. No finiteness of `M` itself is assumed. -/
theorem nonempty_basis_of_isWeaklyRegular {x : 𝕎 V} (hx : x.coeff 0 ≠ 0)
    {M : Type*} [AddCommGroup M] [Module (𝕎 V) M]
    (Ap : Type*) [CommRing Ap] [Algebra (𝕎 V) Ap] [IsLocalization.Away (p : 𝕎 V) Ap]
    [Module.Finite Ap (Ap ⊗[𝕎 V] M)] [Module.Projective Ap (Ap ⊗[𝕎 V] M)]
    (Ax : Type*) [CommRing Ax] [Algebra (𝕎 V) Ax] [IsLocalization.Away x Ax]
    [Module.Finite Ax (Ax ⊗[𝕎 V] M)] [Module.Projective Ax (Ax ⊗[𝕎 V] M)]
    (hM : IsWeaklyRegular M [(p : 𝕎 V), x]) :
    Nonempty (Basis (Fin (finrank (𝕎 V) M)) (𝕎 V) M) := by
  let k := ResidueField V
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
    rw [← map_natCast (residue V), CharP.cast_eq_zero, map_zero]
  have : PerfectRing k p := .ofSurjective _ p fun y ↦ by
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨z, rfl⟩ := surjective_frobenius V p y
    exact ⟨residue V z, by simp [frobenius_def]⟩
  let : Algebra (𝕎 V) V := (_root_.WittVector.constantCoeff (p := p) (R := V)).toAlgebra
  let : Algebra (𝕎 V) (𝕎 k) := (_root_.WittVector.map (residue V)).toAlgebra
  let : Algebra (𝕎 k) k := (_root_.WittVector.constantCoeff (p := p) (R := k)).toAlgebra
  have : IsScalarTower (𝕎 V) (𝕎 k) k := .of_algebraMap_eq fun a ↦
    (_root_.WittVector.map_coeff (residue V) a 0).symm
  have hsurj : Function.Surjective (algebraMap (𝕎 V) V) :=
    _root_.WittVector.constantCoeff_surjective p
  have hker : RingHom.ker (algebraMap (𝕎 V) V) = Ideal.span {(p : 𝕎 V)} := by
    ext a
    exact (_root_.WittVector.mem_span_p_iff_coeff_zero_eq_zero a).symm
  have : Module.IsTorsionFree V (V ⊗[𝕎 V] M) :=
    isTorsionFree_tmul_of_isWeaklyRegular hsurj hker Ax hM
  refine nonempty_basis_of_projective_away hsurj hker hx (𝕎 k) ?_ Ap Ax
    ((isWeaklyRegular_cons_iff M _ _).mp hM).1
  rw [map_natCast (algebraMap (𝕎 V) (𝕎 k))]
  exact _root_.WittVector.p_ne_zero p k

section Gluing

variable {x : _root_.WittVector p V} (hx : x.coeff 0 ≠ 0) {Ap Ax L : Type u}
  [CommRing Ap] [CommRing Ax] [CommRing L]
  [Algebra (_root_.WittVector p V) Ap] [Algebra (_root_.WittVector p V) Ax]
  [Algebra (_root_.WittVector p V) L] [Algebra Ap L] [Algebra Ax L]
  [IsScalarTower (_root_.WittVector p V) Ap L] [IsScalarTower (_root_.WittVector p V) Ax L]
  [IsLocalization.Away (p : _root_.WittVector p V) Ap] [IsLocalization.Away x Ax]
  [IsLocalization.Away (algebraMap (_root_.WittVector p V) Ap x) L]
  [IsLocalization.Away (algebraMap (_root_.WittVector p V) Ax (p : _root_.WittVector p V)) L]
include hx

/-- The global sections of a vector bundle on `D(p) ∪ D(x) ⊆ Spec W(V)`, given by gluing data on the
two charts, form a finite free `W(V)`-module. -/
theorem nonempty_basis_sections (D : PatchingData (_root_.WittVector p V) Ap Ax L)
    [Module.Finite Ap D.left] [Module.Projective Ap D.left]
    [Module.Finite Ax D.right] [Module.Projective Ax D.right] :
    Nonempty (Basis (Fin (finrank (𝕎 V) D.sections)) (𝕎 V) D.sections) := by
  have := D.isIso_compareHom_of_away (p : 𝕎 V) x
  let el : Ap ⊗[𝕎 V] D.sections ≃ₗ[Ap] D.left := .ofBijective D.compareLeft
    (D.bijective_compareLeft_of_away (p : 𝕎 V))
  let er : Ax ⊗[𝕎 V] D.sections ≃ₗ[Ax] D.right := .ofBijective D.compareRight
    (D.bijective_compareRight x)
  have : Module.Finite Ap (Ap ⊗[𝕎 V] D.sections) := .equiv el.symm
  have : Module.Projective Ap (Ap ⊗[𝕎 V] D.sections) := .of_equiv el.symm
  have : Module.Finite Ax (Ax ⊗[𝕎 V] D.sections) := .equiv er.symm
  have : Module.Projective Ax (Ax ⊗[𝕎 V] D.sections) := .of_equiv er.symm
  refine nonempty_basis_of_isWeaklyRegular hx Ap Ax (D.isWeaklyRegular_sections ?_)
  have : Module.Flat (𝕎 V) Ax := IsLocalization.flat Ax (Submonoid.powers x)
  have : Module.Flat (𝕎 V) D.right := .trans (𝕎 V) Ax _
  exact Module.Flat.isSMulRegular_of_isRegular _root_.WittVector.isRegular_natCast

variable (Ap Ax L) in
/-- **Vector bundles on the punctured spectrum of `A_inf`** (Bhatt–Morrow–Scholze, Lemma 4.6). For a
perfect valuation ring `V` of characteristic `p` and `x ∈ W(V)` with nonzero zeroth coordinate,
finite projective `W(V)`-modules are equivalent to gluing data of finite projective modules over
`W(V)[1/p]` and `W(V)[1/x]`. The functor is base change to the two charts, and the inverse takes
global sections, which are finite free by `TauCeti.WittVector.nonempty_basis_sections`. -/
@[expose, simps! functor inverse]
noncomputable def puncturedSpectrumEquiv :
    (finiteProjectiveModules (𝕎 V)).FullSubcategory ≌
      (PatchingData.finiteProjective (𝕎 V) Ap Ax L).FullSubcategory :=
  PatchingData.twoChartEquiv Ap Ax L (isWeaklyRegular_natCast_cons_singleton hx) fun D hD ↦ by
    obtain ⟨⟨_, _⟩, _, _⟩ := PatchingData.finiteProjective_iff.mp hD
    obtain ⟨b⟩ := nonempty_basis_sections hx D
    exact finiteProjectiveModules_iff.mpr ⟨.of_basis b, .of_basis b⟩

end Gluing

end TauCeti.WittVector

/-- Let `O` be an integral perfectoid valuation ring with `p ≠ 0`, of rank one in the sense that
every nonzero element divides a power of every nonunit. Then the maximal ideal of the tilt `O♭` is
the radical of a nonzero principal ideal, generated by an element whose sharp is a unit multiple
of `p`. -/
theorem PreTilt.exists_radical_span_singleton_eq_maximalIdeal {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [ValuationRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [TauCeti.Perfectoid.IsIntegralPerfectoid p O]
    (hO : ∀ ⦃x d : O⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (hp : (p : O) ≠ 0) :
    ∃ ϖ : PreTilt O p, ϖ ≠ 0 ∧ (Ideal.span {ϖ}).radical = maximalIdeal (PreTilt O p) := by
  obtain ⟨t, ht⟩ :=
    TauCeti.Perfectoid.IsIntegralPerfectoid.exists_associated_untilt_natCast (p := p) (A := O)
  have ht0 : t ≠ 0 := untilt_ne_zero_iff.mp fun h0 ↦ hp (ht.eq_zero_iff.mp h0)
  refine ⟨t, ht0, le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).mpr ?_) fun a ha ↦ ?_⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact fun htu ↦ (Fact.out : ¬IsUnit (p : O)) (ht.isUnit (htu.map untilt))
  · obtain ⟨n, hn⟩ := exists_dvd_pow_of_not_isUnit hO ha ht0
    exact ⟨n, Ideal.mem_span_singleton.mpr hn⟩
