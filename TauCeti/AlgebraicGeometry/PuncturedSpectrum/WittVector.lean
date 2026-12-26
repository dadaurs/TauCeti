/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PuncturedSpectrum
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenImmersion
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.ValuationRing
public import TauCeti.RingTheory.Perfectoid.PuncturedSpectrum.WittVector
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.TwoCharts
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import TauCeti.RingTheory.WittVector.Units

/-!
# Vector bundles on the punctured spectrum of `A_inf`

Let `V` be a perfect valuation ring of characteristic `p`, let `A = W(V)`, and let
`U = D(p) ∪ D(x) ⊆ Spec A` for an element `x` with nonzero zeroth coordinate. This file proves that
restriction of vector bundles from `Spec A` to `U` is an equivalence, whose inverse is the
pushforward `j_*` along the inclusion; in particular the bundle on `Spec A` extending a bundle `E`
on `U` has global sections `H⁰(U, E)`, which are finite free over `A`.

If the maximal ideal of `V` is the radical of `(x₀)`, then `U` is the punctured spectrum of `A`.
When `V` has rank one, any nonunit `x₀ ≠ 0` has this property. For `V = 𝒪_C^♭`, with `C` a complete
algebraically closed nonarchimedean extension of `ℚ_p`, this is the theorem of Kedlaya stated as
Lemma 4.6 of Bhatt–Morrow–Scholze: finite free `A_inf`-modules are equivalent to vector bundles on
`Spec A_inf` minus its closed point. If `V` is a field, `A` is a discrete valuation ring with
punctured spectrum `D(p)`, and restriction is not full; no `x` as above exists.

The corresponding statement for gluing data on the two charts is in
`TauCeti.RingTheory.Perfectoid.PuncturedSpectrum.WittVector`.

## Main results

* `TauCeti.WittVector.nonempty_basis_moduleSpecΓ_pushforward`: the module `H⁰(U, E)` of global
  sections of a vector bundle `E` on `U = D(p) ∪ D(x)` is finite free over `W(V)`.
* `TauCeti.WittVector.restrictEquiv`: restriction from `Spec W(V)` to `D(p) ∪ D(x)` is an
  equivalence on vector bundles.
* `TauCeti.WittVector.nonempty_basis_moduleSpecΓ_pushforward_puncturedSpectrum`: global sections of
  vector bundles on the punctured spectrum are finite free, under the same hypothesis on `V`.
* `TauCeti.WittVector.restrictPuncturedSpectrumEquiv`: restriction from `Spec W(V)` to the punctured
  spectrum is an equivalence on vector bundles, if the maximal ideal of `V` is the radical of a
  nonzero principal ideal.
* `TauCeti.WittVector.finiteProjectiveEquivPuncturedSpectrum`: finite projective `W(V)`-modules
  are equivalent to vector bundles on the punctured spectrum, under the same hypothesis.
* `PreTilt.finiteProjectiveEquivPuncturedSpectrum`: the case of `A_inf = W(O♭)` for an integral
  perfectoid valuation ring `O` of rank one with `p ≠ 0`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  Lemma 4.6.
-/

public section

open CategoryTheory IsLocalRing Module RingTheory.Sequence
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.IsLocalRing

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {V : Type u} [CommRing V] [CharP V p] [IsDomain V] [ValuationRing V]
  [PerfectRing V p]

local notation "𝕎" => _root_.WittVector p

section TwoCharts

variable {U : (Spec (.of (_root_.WittVector p V))).Opens} {x : _root_.WittVector p V}

/-- The global sections of a vector bundle on `D(p) ∪ D(x) ⊆ Spec W(V)` form a finite free
`W(V)`-module, for a perfect valuation ring `V` of characteristic `p` and `x` with nonzero zeroth
coordinate. -/
theorem nonempty_basis_moduleSpecΓ_pushforward (hx : x.coeff 0 ≠ 0)
    (hU : PrimeSpectrum.basicOpen (p : 𝕎 V) ⊔ PrimeSpectrum.basicOpen x = U)
    (E : FiniteLocallyFreeSheaf U) :
    Nonempty (Basis (Fin (finrank (𝕎 V) (moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj))))
      (𝕎 V) (moduleSpecΓFunctor.obj ((pushforward U.ι).obj E.obj))) := by
  have := quasiCompact_ι_of_basicOpen_sup_eq (R := .of (𝕎 V)) hU
  obtain ⟨_, _⟩ := finite_projective_tmul_moduleSpecΓ_pushforward E (f := (p : 𝕎 V))
    (le_sup_left.trans hU.le) (Localization.Away (p : 𝕎 V))
  obtain ⟨_, _⟩ := finite_projective_tmul_moduleSpecΓ_pushforward E (f := x)
    (le_sup_right.trans hU.le) (Localization.Away x)
  exact nonempty_basis_of_isWeaklyRegular hx (Localization.Away (p : 𝕎 V)) (Localization.Away x)
    (isWeaklyRegular_moduleSpecΓ_pushforward E hU _root_.WittVector.isRegular_natCast)

/-- Let `V` be a perfect valuation ring of characteristic `p`, let `x ∈ W(V)` have nonzero zeroth
coordinate, and let `U = D(p) ∪ D(x) ⊆ Spec W(V)`. Restriction to `U` is an equivalence from vector
bundles on `Spec W(V)` to vector bundles on `U`, with inverse the pushforward. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom]
noncomputable def restrictEquiv (hx : x.coeff 0 ≠ 0)
    (hU : PrimeSpectrum.basicOpen (p : 𝕎 V) ⊔ PrimeSpectrum.basicOpen x = U) :
    FiniteLocallyFreeSheaf (Spec (.of (𝕎 V))) ≌ FiniteLocallyFreeSheaf U :=
  FiniteLocallyFreeSheaf.restrictEquiv U.ι
    (fun E ↦ by
      have := quasiCompact_ι_of_basicOpen_sup_eq (R := .of (𝕎 V)) hU
      have := E.finite_projective_moduleSpecΓ.2
      refine isIso_restrictAdjunction_unit_app_of_isWeaklyRegular E.obj U.ι
        (f := (p : 𝕎 V)) (g := x) ?_ ?_ ?_
      · exact ((TensorProduct.rid (𝕎 V) _).isWeaklyRegular_congr _).mp
          (isWeaklyRegular_natCast_cons_singleton hx).isWeaklyRegular_lTensor
      · rw [Scheme.Opens.opensRange_ι]
        exact le_sup_left.trans hU.le
      · rw [Scheme.Opens.opensRange_ι]
        exact le_sup_right.trans hU.le)
    fun E ↦ by
      have := quasiCompact_ι_of_basicOpen_sup_eq (R := .of (𝕎 V)) hU
      obtain ⟨b⟩ := nonempty_basis_moduleSpecΓ_pushforward hx hU E
      exact (isFiniteLocallyFree_pushforward_ι_iff E.obj).mpr ⟨.of_basis b, .of_basis b⟩

end TwoCharts

section PuncturedSpectrum

/-- If the maximal ideal of `V` is the radical of a nonzero principal ideal `(ϖ)`, then the
punctured spectrum of `W(V)` is `D(p) ∪ D([ϖ])`. -/
theorem exists_basicOpen_sup_eq_puncturedSpectrum
    (hV : ∃ ϖ : V, ϖ ≠ 0 ∧ (Ideal.span {ϖ}).radical = maximalIdeal V) :
    ∃ x : 𝕎 V, x.coeff 0 ≠ 0 ∧
      PrimeSpectrum.basicOpen (p : 𝕎 V) ⊔ PrimeSpectrum.basicOpen x = puncturedSpectrum (𝕎 V) := by
  obtain ⟨ϖ, h0, hϖ⟩ := hV
  have h : (_root_.WittVector.teichmuller p ϖ).coeff 0 = ϖ :=
    _root_.WittVector.teichmuller_coeff_zero p ϖ
  refine ⟨_root_.WittVector.teichmuller p ϖ, h.symm ▸ h0, ?_⟩
  rw [puncturedSpectrum_eq_iSup_basicOpen _ (radical_span_pair_eq_maximalIdeal (h.symm ▸ hϖ))]
  exact (iSup_subtype.trans iSup_pair).symm

/-- The global sections of a vector bundle on the punctured spectrum of `W(V)` form a finite free
`W(V)`-module, for a perfect valuation ring `V` of characteristic `p` whose maximal ideal is the
radical of a nonzero principal ideal. -/
theorem nonempty_basis_moduleSpecΓ_pushforward_puncturedSpectrum
    (hV : ∃ ϖ : V, ϖ ≠ 0 ∧ (Ideal.span {ϖ}).radical = maximalIdeal V)
    (E : FiniteLocallyFreeSheaf (puncturedSpectrum (𝕎 V))) :
    Nonempty (Basis
      (Fin (finrank (𝕎 V) (moduleSpecΓFunctor.obj
        ((pushforward (puncturedSpectrum (𝕎 V)).ι).obj E.obj))))
      (𝕎 V) (moduleSpecΓFunctor.obj ((pushforward (puncturedSpectrum (𝕎 V)).ι).obj E.obj))) :=
  have ⟨_, hx, hU⟩ := exists_basicOpen_sup_eq_puncturedSpectrum (p := p) hV
  nonempty_basis_moduleSpecΓ_pushforward hx hU E

/-- **Triviality of vector bundles on the punctured spectrum of `A_inf`** (Kedlaya;
Bhatt–Morrow–Scholze, Lemma 4.6). Let `V` be a perfect valuation ring of characteristic `p` whose
maximal ideal is the radical of a nonzero principal ideal, such as `𝒪_C^♭`. Restriction to the
complement of the closed point is an equivalence from vector bundles on `Spec W(V)` to vector
bundles on the punctured spectrum, with inverse the pushforward. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom]
noncomputable def restrictPuncturedSpectrumEquiv
    (hV : ∃ ϖ : V, ϖ ≠ 0 ∧ (Ideal.span {ϖ}).radical = maximalIdeal V) :
    FiniteLocallyFreeSheaf (Spec (.of (𝕎 V))) ≌ FiniteLocallyFreeSheaf (puncturedSpectrum (𝕎 V)) :=
  restrictEquiv (x := (exists_basicOpen_sup_eq_puncturedSpectrum (p := p) hV).choose)
    (exists_basicOpen_sup_eq_puncturedSpectrum hV).choose_spec.1
    (exists_basicOpen_sup_eq_puncturedSpectrum hV).choose_spec.2

/-- **Triviality of vector bundles on the punctured spectrum of `A_inf`**, in terms of modules
(Kedlaya; Bhatt–Morrow–Scholze, Lemma 4.6). Let `V` be a perfect valuation ring of characteristic
`p` whose maximal ideal is the radical of a nonzero principal ideal. Finite projective, equivalently
finite free, `W(V)`-modules `M` are equivalent to vector bundles on the punctured spectrum by `M ↦
M~|_U`, with inverse the module of global sections `E ↦ H⁰(U, E)`. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom]
noncomputable def finiteProjectiveEquivPuncturedSpectrum
    (hV : ∃ ϖ : V, ϖ ≠ 0 ∧ (Ideal.span {ϖ}).radical = maximalIdeal V) :
    (finiteProjectiveModules (𝕎 V)).FullSubcategory ≌
      FiniteLocallyFreeSheaf (puncturedSpectrum (𝕎 V)) :=
  (FiniteLocallyFreeSheaf.finiteProjectiveEquiv (.of (𝕎 V))).trans
    (restrictPuncturedSpectrumEquiv hV)

end PuncturedSpectrum

end TauCeti.WittVector

namespace PreTilt

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
  [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
  [TauCeti.Perfectoid.IsIntegralPerfectoid p O]

/-- **Triviality of vector bundles on the punctured spectrum of `A_inf`** (Kedlaya;
Bhatt–Morrow–Scholze, Lemma 4.6). Let `O` be an integral perfectoid valuation ring of rank one with
`p ≠ 0`, such as the ring of integers of a perfectoid field of characteristic zero, and let
`A_inf = W(O♭)`. Finite projective, equivalently finite free, `A_inf`-modules are equivalent to
vector bundles on `Spec A_inf` minus its closed point, with inverse the module of global sections.
The rank one condition is stated as: every nonzero element of `O` divides a power of every
nonunit. -/
@[expose, simps! functor_obj_obj functor_map_hom inverse_obj_obj inverse_map_hom]
noncomputable def finiteProjectiveEquivPuncturedSpectrum
    (hO : ∀ ⦃x d : O⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n) (hp : (p : O) ≠ 0) :
    (TauCeti.finiteProjectiveModules (WittVector p (PreTilt O p))).FullSubcategory ≌
      FiniteLocallyFreeSheaf (puncturedSpectrum (WittVector p (PreTilt O p))) :=
  TauCeti.WittVector.finiteProjectiveEquivPuncturedSpectrum
    (exists_radical_span_singleton_eq_maximalIdeal hO hp)

end PreTilt
