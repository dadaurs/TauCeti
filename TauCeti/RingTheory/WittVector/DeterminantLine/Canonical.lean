/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Algebra
public import TauCeti.RingTheory.RingHom.VCover
public import TauCeti.RingTheory.WittVector.Tensor.Product
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.Flat.Reduced.PerfectField
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RingHom.VCover.PerfectField
import TauCeti.RingTheory.RingHom.VCover.PerfectRefinement
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Canonical isomorphisms of determinant lines over Witt vectors

Let `A` be a ring, for a prime number `p`, and let `Q` be a module over `W(A)`. A Demazure
filtration of `Q` for the ideal `(p)` has a determinant line, an invertible module over `W(A) ⧸ p`
(`Ideal.DemazureFiltration.detLine`). For a perfect ring `A` in which `p = 0`, for instance a
perfect `𝔽_p`-algebra, `W(A) ⧸ p` is `A`. This file compares the determinant lines of two
filtrations `F` and `G` of the same module `Q`, possibly of different types.

For every homomorphism from `A` to a perfect field `K`, the determinant line of `F` over `K` is the
determinant of the `p`-adic graded module of `W(K) ⊗ Q`
(`Ideal.DemazureFiltration.detLineBaseChangeAdicEquiv`), which does not depend on `F`. An
isomorphism between the determinant lines of `F` and `G` is *canonical* if at every perfect field it
is the comparison through this determinant (`TauCeti.WittVector.IsCanonicalDetLineEquiv`). Over a
perfect ring in which `p = 0`, there is at most one canonical isomorphism. This file shows moreover
that canonical isomorphisms are stable under base change, that they exist if `F` and `G` refine a
common filtration, and that their existence is local for the v-topology. These are the tools for
comparing the determinant lines of the module `W(A)ⁿ ⧸ Λ`, for a lattice `Λ`, which are defined by
different Demazure filtrations. In
`TauCeti.RingTheory.WittVector.DeterminantLine.Existence` they are used to show that a canonical
isomorphism exists for all `F` and `G`.

The ideal is a variable `I` with a proof of `I = (p)`, since base change replaces `I` by its
extension.

## Main definitions

* `TauCeti.WittVector.IsCanonicalDetLineEquiv`: canonical isomorphisms of determinant lines.

## Main results

* `TauCeti.WittVector.IsCanonicalDetLineEquiv.eq`: uniqueness.
* `TauCeti.WittVector.IsCanonicalDetLineEquiv.baseChange`: stability under base change.
* `TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_refines`: existence for two filtrations
  which refine the same filtration.
* `TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_isVCover`: existence is local for finite
  v-covering families.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 6.11 and 8.8.
-/

public section

open Finset Function TensorProduct _root_.WittVector

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ### The ideal `(p)` -/

section Ideal

variable {A : Type*} [CommRing A] {I : Ideal (WittVector p A)}

/-- For a reduced ring `S` and the ideal `I = (p)` of `W(A)`, the map `W(S) ⊗ I → W(S) ⊗ W(A)` is
injective. This is `TauCeti.WittVector.lTensor_subtype_span_p_injective_of_isReduced` for a variable
ideal. -/
theorem lTensor_subtype_injective_of_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (S : Type*)
    [CommRing S] [IsReduced S] [Algebra (𝕎 A) (𝕎 S)] : Injective (I.subtype.lTensor (𝕎 S)) := by
  subst hI
  exact lTensor_subtype_span_p_injective_of_isReduced

private theorem map_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (S : Type*) [CommRing S]
    [Algebra (𝕎 A) (𝕎 S)] : I.map (algebraMap (𝕎 A) (𝕎 S)) = Ideal.span {(p : 𝕎 S)} := by
  rw [hI, Ideal.map_span_natCast]

/-- For a perfect ring `A` in which `p = 0`, the zeroth coordinate gives an isomorphism
`W(A) ⧸ p ≃ A`. -/
private theorem exists_quotientEquiv [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) :
    ∃ σ : 𝕎 A ⧸ I ≃+* A, ∀ a : 𝕎 A, σ (Ideal.Quotient.mk I a) = a.coeff 0 := by
  subst hI
  exact ⟨quotientPEquivOfNatCastEqZero hA, quotientPEquivOfNatCastEqZero_mk hA⟩

private theorem perfectRing_quotient [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) : PerfectRing (𝕎 A ⧸ I) p :=
  have ⟨σ, _⟩ := exists_quotientEquiv hA hI
  σ.symm.toMulEquiv.perfectRing p

private theorem natCast_quotient_eq_zero (hI : I = Ideal.span {(p : 𝕎 A)}) :
    (p : 𝕎 A ⧸ I) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, hI]
  exact Ideal.mem_span_singleton_self _

/-- For a perfect field `K` of characteristic `p` and the ideal `I = (p)` of `W(A)`, the ideal
`I W(K)` is the maximal ideal `(p)` of `W(K)`. -/
theorem isMaximal_map_of_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (K : Type*) [Field K]
    [CharP K p] [PerfectRing K p] [Algebra (𝕎 A) (𝕎 K)] :
    (I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal :=
  have ⟨σ, _⟩ := exists_quotientEquiv (CharP.cast_eq_zero K p) (map_eq_span_p hI K)
  Ideal.Quotient.maximal_of_isField _ (σ.toMulEquiv.isField (Field.toIsField K))

end Ideal

/-! ### Canonical isomorphisms -/

variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q]
  [Module (WittVector p A) Q]
  {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ''] {μ : κ → ℕ} {ν : κ' → ℕ} {ξ : κ'' → ℕ}

section Value

variable (hI : I = Ideal.span {(p : WittVector p A)}) (F : I.DemazureFiltration μ Q)
  (G : I.DemazureFiltration ν Q)

/-- The element `y` of the determinant line of `G` corresponds to the element `x` of the determinant
line of `F` under the comparisons of the determinant lines of `F` and `G` at all perfect fields. -/
private def IsCanonicalValue (x : F.detLine) (y : G.detLine) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra (𝕎 A) (𝕎 K)] (φ : A →+* K)
    (_ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ),
    haveI := isMaximal_map_of_eq_span_p hI K
    G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ y) =
      F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ x)

/-- Let `F` and `G` be Demazure filtrations, of any types, of a `W(A)`-module `Q` for the ideal
`(p)`. An isomorphism of their determinant lines is *canonical* if at every perfect field `K` under
`A` it is compatible with the isomorphisms of the determinant lines of `F` and `G` over `K` with the
determinant of the `p`-adic graded module of `W(K) ⊗ Q`; see
`TauCeti.WittVector.isCanonicalDetLineEquiv_iff`. The ideal is a variable, equal to `(p)`, because
base change replaces it by its extension. -/
def IsCanonicalDetLineEquiv (e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine) : Prop :=
  ∀ x, IsCanonicalValue hI F G x (e x)

variable {F G} in
/-- The definition of canonical isomorphisms. The comparisons with the determinant of the `p`-adic
graded module are `Ideal.DemazureFiltration.detLineAdicEquiv` for the base changes of `F` and `G`,
by `Ideal.DemazureFiltration.detLineAdicEquiv_detLineBaseChangeEquiv`. -/
theorem isCanonicalDetLineEquiv_iff {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} :
    IsCanonicalDetLineEquiv hI F G e ↔ ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p]
      [Algebra (𝕎 A) (𝕎 K)] (φ : A →+* K) (_ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ),
      haveI := isMaximal_map_of_eq_span_p hI K
      ∀ x, G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ e x) =
        F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ x) :=
  ⟨fun h K _ _ _ _ φ hφ x ↦ h x K φ hφ, fun h x K _ _ _ _ φ hφ ↦ h K φ hφ x⟩

end Value

namespace IsCanonicalDetLineEquiv

variable {hI : I = Ideal.span {(p : WittVector p A)}} {F : I.DemazureFiltration μ Q}
  {G : I.DemazureFiltration ν Q} {H : I.DemazureFiltration ξ Q}
  {e : F.detLine ≃ₗ[WittVector p A ⧸ I] G.detLine}

variable (hI F) in
/-- The identity is canonical. -/
protected theorem refl : IsCanonicalDetLineEquiv hI F F (.refl _ _) :=
  fun _ _ _ _ _ _ _ _ ↦ rfl

/-- The inverse of a canonical isomorphism is canonical. -/
protected theorem symm (he : IsCanonicalDetLineEquiv hI F G e) :
    IsCanonicalDetLineEquiv hI G F e.symm :=
  fun y K _ _ _ _ φ hφ ↦ by simpa using (he (e.symm y) K φ hφ).symm

/-- The composite of canonical isomorphisms is canonical. -/
protected theorem trans (he : IsCanonicalDetLineEquiv hI F G e)
    {e' : G.detLine ≃ₗ[𝕎 A ⧸ I] H.detLine} (he' : IsCanonicalDetLineEquiv hI G H e') :
    IsCanonicalDetLineEquiv hI F H (e ≪≫ₗ e') :=
  fun x K _ _ _ _ φ hφ ↦ (he' (e x) K φ hφ).trans (he x K φ hφ)

end IsCanonicalDetLineEquiv

/-! ### Refinement -/

section Refinement

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  (F : I.DemazureFiltration μ M) {H : I.Filtration M} {h : ℕ}

/-- If the steps of a filtration `H`, from `H.N 0 = M` to `H.N h = 0`, are steps of a Demazure
filtration `F`, they can be indexed increasingly, from `0` to the last index `univ.sup μ` of `F`.
The index of `H.N h` can be smaller than `univ.sup μ`, if `F` has several zero steps; so this last
index is assigned to the step `h + 1`, which is zero as well. -/
private theorem exists_index_of_refinement (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥)
    (hF : ∀ i < h, ∃ j, H.N i = F.N j) :
    ∃ s : ℕ → ℕ, (∀ i < h + 1, s i ≤ s (i + 1)) ∧ s 0 = 0 ∧ s (h + 1) = univ.sup μ ∧
      ∀ i ≤ h + 1, H.N i = F.N (s i) := by
  classical
  have hex (i : ℕ) : ∃ j, F.N j ≤ H.N i := ⟨_, F.N_sup_eq_bot.trans_le bot_le⟩
  -- The index of the step `i ≤ h` is the least `j` with `F.N j ≤ H.N i`.
  refine ⟨fun i ↦ if i ≤ h then Nat.find (hex i) else univ.sup μ, fun i hi ↦ ?_, ?_, by simp,
    fun i hi ↦ ?_⟩
  · simp only [Nat.lt_succ_iff.1 hi, ite_true]
    split_ifs
    · exact Nat.find_min' _ ((Nat.find_spec (hex (i + 1))).trans (H.mono i))
    · exact Nat.find_min' _ (F.N_sup_eq_bot.trans_le bot_le)
  · simp [h₀]
  · beta_reduce
    split_ifs with hi'
    · refine le_antisymm ?_ (Nat.find_spec (hex i))
      obtain rfl | hi' := hi'.eq_or_lt
      · exact hh.trans_le bot_le
      · obtain ⟨j, hj⟩ := hF i hi'
        exact hj.trans_le (F.antitone (Nat.find_min' _ hj.ge))
    · rw [F.N_sup_eq_bot, eq_bot_iff, ← hh]
      exact H.antitone (by omega)

/-- If the steps of a filtration `H`, from `H.N 0 = M` to `H.N h = 0`, are steps of a Demazure
filtration `F`, the graded pieces of `H` are finite projective. -/
private theorem hasFiniteProjectiveGradedPieces_of_refinement (hh : H.N h = ⊥)
    (hF : ∀ i < h, ∃ j, H.N i = F.N j) : H.HasFiniteProjectiveGradedPieces := by
  have hF' (i : ℕ) : ∃ j, H.N i = F.N j := by
    obtain hi | hi := lt_or_ge i h
    · exact hF i hi
    · exact ⟨_, (eq_bot_iff.2 (hh ▸ H.antitone hi)).trans F.N_sup_eq_bot.symm⟩
  choose s hs using hF'
  exact .of_refinement (G := F.toFiltration) hs

/-- If the steps of a filtration `H`, from `H.N 0 = M` to `H.N h = 0`, are steps of a Demazure
filtration `F`, the determinant lines of `H` and `F` are isomorphic, compatibly with the
determinants of the adic graded modules. The determinant line of `H` is formed with `h + 1` steps,
as in `exists_index_of_refinement`. -/
private theorem exists_detLineEquiv_of_refinement [H.HasFiniteProjectiveGradedPieces]
    (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) (hF : ∀ i < h, ∃ j, H.N i = F.N j) :
    ∃ e : H.detLine (h + 1) ≃ₗ[A ⧸ I] F.detLine, ∀ (A' : Type u) [CommRing A'] [Algebra A A']
      [(I.map (algebraMap A A')).IsMaximal] (hI : Injective (I.subtype.lTensor A')) (x),
        F.detLineBaseChangeAdicEquiv hI (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv (h := h + 1) hI h₀
            (eq_bot_iff.2 (hh ▸ H.mono h)) (1 ⊗ₜ x) := by
  have hh' : H.N (h + 1) = ⊥ := eq_bot_iff.2 (hh ▸ H.mono h)
  obtain ⟨s, hs, hs₀, hsh, hF⟩ := exists_index_of_refinement F h₀ hh hF
  -- Replace the number of steps `univ.sup μ` of `F` by a variable `k`.
  suffices h : ∀ k (_ : s (h + 1) = k) (hk : F.N k = ⊥),
      ∃ e : H.detLine (h + 1) ≃ₗ[A ⧸ I] F.toFiltration.detLine k, ∀ (A' : Type u) [CommRing A']
        [Algebra A A'] [(I.map (algebraMap A A')).IsMaximal]
        (hI : Injective (I.subtype.lTensor A')) (x),
        Ideal.Filtration.detLineBaseChangeAdicEquiv hI F.N_zero hk (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh' (1 ⊗ₜ x) from
    h _ hsh F.N_sup_eq_bot
  rintro _ rfl _
  exact ⟨Ideal.Filtration.detLineRefineOfEqZero hs hF hs₀, fun A' _ _ _ hI x ↦
    Ideal.Filtration.detLineBaseChangeAdicEquiv_detLineRefineOfEqZero hI h₀ hh' hs hs₀ hF x⟩

end Refinement

/-- **Common coarsening.** Let `F` and `G` be Demazure filtrations of `Q`, of any types, which
refine the same filtration `H`: the filtration `H` goes from `H.N 0 = Q` to `H.N h = 0`, and its
steps before the step `h` are steps of `F` and steps of `G`. Then there is a canonical isomorphism
of the determinant lines of `F` and `G`. The filtration `H` need not be a Demazure filtration. -/
theorem exists_isCanonicalDetLineEquiv_of_refines (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q) {h : ℕ}
    (h₀ : H.N 0 = ⊤) (hh : H.N h = ⊥) (hF : ∀ i < h, ∃ j, H.N i = F.N j)
    (hG : ∀ i < h, ∃ j, H.N i = G.N j) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  have := hasFiniteProjectiveGradedPieces_of_refinement F hh hF
  obtain ⟨e, he⟩ := exists_detLineEquiv_of_refinement F h₀ hh hF
  obtain ⟨e', he'⟩ := exists_detLineEquiv_of_refinement G h₀ hh hG
  refine ⟨e.symm ≪≫ₗ e', fun x K _ _ _ _ φ _ ↦ ?_⟩
  have := isMaximal_map_of_eq_span_p hI K
  refine (he' (𝕎 K) _ (e.symm x)).trans ((he (𝕎 K) _ (e.symm x)).symm.trans ?_)
  rw [LinearEquiv.apply_symm_apply]

/-! ### Change of rings -/

section Tower

variable {B : Type u} [CommRing B] [Algebra (WittVector p A) (WittVector p B)]
  {J : Ideal (WittVector p B)}
  [Algebra (WittVector p A ⧸ I) (WittVector p B ⧸ J)]
  [IsScalarTower (WittVector p A) (WittVector p A ⧸ I) (WittVector p B ⧸ J)]
  {Q' : Type*} [AddCommGroup Q'] [Module (WittVector p B) Q']
  {f : A →+* B} (hf : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  (hI : I = Ideal.span {(p : WittVector p A)}) (hJ : J = Ideal.span {(p : WittVector p B)})
  (hB : Injective (I.subtype.lTensor (WittVector p B)))
  {F : I.DemazureFiltration μ Q} {G : I.DemazureFiltration ν Q}
  {ε : WittVector p B ⊗[WittVector p A] Q ≃ₗ[WittVector p B] Q'} {F' : J.DemazureFiltration μ Q'}
  {G' : J.DemazureFiltration ν Q'}
  (hF' : ∀ i ≤ univ.sup μ, ((F.N i).baseChange (WittVector p B)).map ε.toLinearMap = F'.N i)
  (hG' : ∀ i ≤ univ.sup ν, ((G.N i).baseChange (WittVector p B)).map ε.toLinearMap = G'.N i)

include hf hI hJ in
/-- Let `K → L` be a homomorphism of fields, with `K` perfect, compatible with `A → B`. There is an
injective semilinear map `Φ` which describes the determinant lines at `L` of the base changes of `F`
and `G` to `W(B)` by the determinant lines at `K` of `F` and `G`. -/
private theorem exists_adicDet_map {K L : Type u} [Field K] [CharP K p] [PerfectRing K p] [Field L]
    [CharP L p] [Algebra (𝕎 A) (𝕎 K)] [Algebra (𝕎 B) (𝕎 L)] {φ : A →+* K} {ψ : B →+* L}
    (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    (hψ : algebraMap (𝕎 B) (𝕎 L) = WittVector.map ψ) (i : K →+* L) (hi : ψ.comp f = i.comp φ)
    [(I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal] [(J.map (algebraMap (𝕎 B) (𝕎 L))).IsMaximal] :
    ∃ (θ : 𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K)) →+* 𝕎 L ⧸ J.map (algebraMap (𝕎 B) (𝕎 L)))
      (Φ : (I.map (algebraMap (𝕎 A) (𝕎 K))).AdicDet (𝕎 K ⊗[𝕎 A] Q) →ₛₗ[θ]
        (J.map (algebraMap (𝕎 B) (𝕎 L))).AdicDet (𝕎 L ⊗[𝕎 B] Q')),
      (∀ a, θ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (WittVector.map i a)) ∧ Injective Φ ∧
      (∀ x, F'.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hJ L)
          (1 ⊗ₜ Ideal.Filtration.detLineBaseChangeEquiv ε hF'
            (fun i _ ↦ F.lTensor_subtype_N_injective hB i) (1 ⊗ₜ x)) =
        Φ (F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ x))) ∧
      ∀ y, G'.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hJ L)
          (1 ⊗ₜ Ideal.Filtration.detLineBaseChangeEquiv ε hG'
            (fun i _ ↦ G.lTensor_subtype_N_injective hB i) (1 ⊗ₜ y)) =
        Φ (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ y)) := by
  let := (WittVector.map (p := p) i).toAlgebra
  let := (WittVector.map (p := p) (i.comp φ)).toAlgebra
  have : IsScalarTower (𝕎 A) (𝕎 K) (𝕎 L) := .of_algebraMap_eq fun a ↦ by
    ext n
    simp [RingHom.algebraMap_toAlgebra, hφ, map_coeff]
  have : IsScalarTower (𝕎 A) (𝕎 B) (𝕎 L) := .of_algebraMap_eq fun a ↦ by
    ext n
    simp [RingHom.algebraMap_toAlgebra, hf, hψ, ← hi, map_coeff]
  -- `W(L)` is flat over the discrete valuation ring `W(K)`, as it has no torsion.
  have : FaithfulSMul (𝕎 K) (𝕎 L) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (map_injective i i.injective)
  let θ := Ideal.quotientMap (I := I.map (algebraMap (𝕎 A) (𝕎 K)))
    (J.map (algebraMap (𝕎 B) (𝕎 L))) (WittVector.map i) (by
      rw [← Ideal.map_le_iff_le_comap, map_eq_span_p hI, map_eq_span_p hJ,
        Ideal.map_span_natCast])
  let := θ.toAlgebra
  have : IsScalarTower (𝕎 K) (𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K)))
      (𝕎 L ⧸ J.map (algebraMap (𝕎 B) (𝕎 L))) := .of_algebraMap_eq' rfl
  obtain ⟨Φ, hΦ, h⟩ := Ideal.Filtration.exists_adicDet_semilinearMap (D := 𝕎 L)
    (lTensor_subtype_injective_of_eq_span_p hI K) (hJ.trans (map_eq_span_p hI B).symm) ε
    (lTensor_subtype_injective_of_eq_span_p hJ L)
  exact ⟨θ, Φ, fun _ ↦ rfl, hΦ, h F.N_zero F.N_sup_eq_bot _ hF',
    h G.N_zero G.N_sup_eq_bot _ hG'⟩

variable {hI hJ}

include hf in
/-- Corresponding elements of the determinant lines of `F` and `G` have corresponding images in the
determinant lines of the base changes. -/
private theorem IsCanonicalValue.baseChange {x : F.detLine} {y : G.detLine}
    (h : IsCanonicalValue hI F G x y) :
    IsCanonicalValue hJ F' G'
      (Ideal.Filtration.detLineBaseChangeEquiv ε hF'
        (fun i _ ↦ F.lTensor_subtype_N_injective hB i) (1 ⊗ₜ x))
      (Ideal.Filtration.detLineBaseChangeEquiv ε hG'
        (fun i _ ↦ G.lTensor_subtype_N_injective hB i) (1 ⊗ₜ y)) := by
  intro K _ _ _ _ ψ hψ
  let := (WittVector.map (p := p) (ψ.comp f)).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  have := isMaximal_map_of_eq_span_p hJ K
  obtain ⟨θ, Φ, -, -, hF, hG⟩ :=
    exists_adicDet_map hf hI hJ hB hF' hG' (φ := ψ.comp f) rfl hψ (.id K) rfl
  exact (hG y).trans ((congrArg Φ (h K _ rfl)).trans (hF x).symm)

include hf in
/-- **Canonical isomorphisms are stable under base change.** Let `A → B` be a ring homomorphism, and
`F'` and `G'` Demazure filtrations of `Q' ≃ W(B) ⊗ Q` whose steps are the base changes of those of
`F` and `G`. If `e` is the canonical isomorphism of the determinant lines of `F` and `G`, an
isomorphism of the determinant lines of `F'` and `G'` which extends `e` is canonical. For
`Q' = W(B) ⊗ Q` see `TauCeti.WittVector.IsCanonicalDetLineEquiv.baseChange`. -/
theorem IsCanonicalDetLineEquiv.of_forall_detLineBaseChangeEquiv
    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    {e' : F'.detLine ≃ₗ[𝕎 B ⧸ J] G'.detLine}
    (he' : ∀ x, e' (Ideal.Filtration.detLineBaseChangeEquiv ε hF'
        (fun i _ ↦ F.lTensor_subtype_N_injective hB i) (1 ⊗ₜ x)) =
      Ideal.Filtration.detLineBaseChangeEquiv ε hG'
        (fun i _ ↦ G.lTensor_subtype_N_injective hB i) (1 ⊗ₜ e x)) :
    IsCanonicalDetLineEquiv hJ F' G' e' := by
  intro x' K _ _ _ _ ψ hψ
  obtain ⟨z, rfl⟩ := (Ideal.Filtration.detLineBaseChangeEquiv ε hF' fun i _ ↦
    F.lTensor_subtype_N_injective hB i).surjective x'
  have := isMaximal_map_of_eq_span_p hJ K
  -- The condition on `x'` is additive and semilinear, so it suffices to consider `x' = 1 ⊗ x`.
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
  | tmul b x =>
    have h := (he x).baseChange hf (hJ := hJ) hB hF' hG' K ψ hψ
    rw [← he'] at h
    rw [tmul_eq_smul_one_tmul b x]
    simp only [map_smul, Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul]
    exact congrArg _ h

end Tower

/-- `exists_adicDet_map` for the base changes of `F` and `G` to `W(B) ⊗ Q`. -/
private theorem exists_adicDet_map_baseChange (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {B : Type u} [CommRing B] [Algebra (𝕎 A) (𝕎 B)] {f : A →+* B}
    (hf : algebraMap (𝕎 A) (𝕎 B) = WittVector.map f) (hI : I = Ideal.span {(p : 𝕎 A)})
    (hB : Injective (I.subtype.lTensor (𝕎 B))) {K L : Type u} [Field K] [CharP K p]
    [PerfectRing K p] [Field L] [CharP L p] [Algebra (𝕎 A) (𝕎 K)] [Algebra (𝕎 B) (𝕎 L)]
    {φ : A →+* K} {ψ : B →+* L} (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    (hψ : algebraMap (𝕎 B) (𝕎 L) = WittVector.map ψ) (i : K →+* L) (hi : ψ.comp f = i.comp φ)
    [(I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal]
    [((I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 L))).IsMaximal] :
    ∃ (θ : 𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K)) →+*
        𝕎 L ⧸ (I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 L)))
      (Φ : (I.map (algebraMap (𝕎 A) (𝕎 K))).AdicDet (𝕎 K ⊗[𝕎 A] Q) →ₛₗ[θ]
        ((I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 L))).AdicDet
          (𝕎 L ⊗[𝕎 B] (𝕎 B ⊗[𝕎 A] Q))),
      (∀ a, θ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (WittVector.map i a)) ∧ Injective Φ ∧
      (∀ x, (F.baseChange (𝕎 B) hB).detLineBaseChangeAdicEquiv
          (lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) L)
          (1 ⊗ₜ F.detLineBaseChangeEquiv (𝕎 B) hB (1 ⊗ₜ x)) =
        Φ (F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ x))) ∧
      ∀ y, (G.baseChange (𝕎 B) hB).detLineBaseChangeAdicEquiv
          (lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) L)
          (1 ⊗ₜ G.detLineBaseChangeEquiv (𝕎 B) hB (1 ⊗ₜ y)) =
        Φ (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (1 ⊗ₜ y)) := by
  simp only [Ideal.DemazureFiltration.detLineBaseChangeEquiv_apply]
  exact exists_adicDet_map hf hI (map_eq_span_p hI B) hB (ε := .refl _ _) (by simp) (by simp) hφ hψ
    i hi

/-- **Canonical isomorphisms are stable under base change** along a ring homomorphism `A → B` for
which the base changes of the filtrations are defined, for instance for `B` reduced
(`TauCeti.WittVector.lTensor_subtype_injective_of_eq_span_p`). -/
theorem IsCanonicalDetLineEquiv.baseChange {hI : I = Ideal.span {(p : 𝕎 A)}}
    {F : I.DemazureFiltration μ Q} {G : I.DemazureFiltration ν Q}
    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    {B : Type u} [CommRing B] [Algebra (𝕎 A) (𝕎 B)] {f : A →+* B}
    (hf : algebraMap (𝕎 A) (𝕎 B) = WittVector.map f)
    (hB : Injective (I.subtype.lTensor (𝕎 B))) :
    IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast]) (F.baseChange (𝕎 B) hB)
      (G.baseChange (𝕎 B) hB)
      ((F.detLineBaseChangeEquiv (𝕎 B) hB).symm ≪≫ₗ
        e.baseChange (𝕎 A ⧸ I) (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) _ _ ≪≫ₗ
          G.detLineBaseChangeEquiv (𝕎 B) hB) := by
  refine he.of_forall_detLineBaseChangeEquiv hf hB (ε := .refl _ _) (F' := F.baseChange (𝕎 B) hB)
    (G' := G.baseChange (𝕎 B) hB) (by simp) (by simp) fun x ↦ ?_
  rw [← F.detLineBaseChangeEquiv_apply, ← G.detLineBaseChangeEquiv_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul]

/-! ### Uniqueness -/

section Points

variable [PerfectRing A p] {K : Type u} [Field K] [CharP K p] [PerfectRing K p]

omit [CharP K p] [PerfectRing K p] in
/-- For a perfect ring `A` in which `p = 0`, a homomorphism from `W(A) ⧸ p` to `K` is the zeroth
coordinate followed by a homomorphism from `A`. -/
private theorem exists_ringHom_forall_apply_mk (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (ψ : 𝕎 A ⧸ I →+* K) :
    ∃ φ : A →+* K, ∀ a, ψ (Ideal.Quotient.mk I a) = φ (a.coeff 0) := by
  obtain ⟨σ, hσ⟩ := exists_quotientEquiv hA hI
  exact ⟨ψ.comp σ.symm, fun a ↦ by simp [← hσ]⟩

omit [PerfectRing A p] in
/-- If `K` is an algebra over `W(A) ⧸ p` through `φ : A →+* K`, and `W(K)` is an algebra over `W(A)`
through `W(φ)`, then `W(K) ⧸ p ≃ K` is an isomorphism of algebras over `W(A) ⧸ p`. -/
private theorem exists_algEquiv [Algebra (𝕎 A) (𝕎 K)]
    [Algebra (𝕎 A ⧸ I) K] (hI : I = Ideal.span {(p : 𝕎 A)}) {φ : A →+* K}
    (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    (hK : ∀ a, algebraMap (𝕎 A ⧸ I) K (Ideal.Quotient.mk I a) = φ (a.coeff 0)) :
    ∃ ρ : (𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K))) ≃ₐ[𝕎 A ⧸ I] K,
      ∀ a, ρ (Ideal.Quotient.mk _ a) = a.coeff 0 := by
  obtain ⟨ρ, hρ⟩ := exists_quotientEquiv (CharP.cast_eq_zero K p) (map_eq_span_p hI K)
  refine ⟨AlgEquiv.ofCommutes ρ fun a ↦ ?_, hρ⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [hK, Ideal.Quotient.algebraMap_quotient_map_quotient, hρ, hφ, map_coeff]

end Points

section Unique

variable {hI : I = Ideal.span {(p : WittVector p A)}} {F : I.DemazureFiltration μ Q}
  {G : I.DemazureFiltration ν Q}

/-- Over a perfect ring in which `p = 0`, an element of the determinant line of `F` corresponds to
at most one element of the determinant line of `G`, since perfect fields detect elements. -/
private theorem IsCanonicalValue.unique [PerfectRing A p] (hA : (p : A) = 0) {x : F.detLine}
    {y y' : G.detLine} (h : IsCanonicalValue hI F G x y) (h' : IsCanonicalValue hI F G x y') :
    y = y' := by
  have hA' := natCast_quotient_eq_zero hI
  have := perfectRing_quotient hA hI
  have := isReduced_of_perfectRing_of_natCast_eq_zero (p := p) hA'
  refine Module.Flat.eq_of_forall_perfectField_one_tmul_eq p hA' fun K _ _ _ _ ↦ ?_
  obtain ⟨φ, hφ⟩ := exists_ringHom_forall_apply_mk hA hI (algebraMap (𝕎 A ⧸ I) K)
  let := (WittVector.map (p := p) φ).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  obtain ⟨ρ, -⟩ := exists_algEquiv hI rfl hφ
  simpa using congrArg (ρ.toLinearMap.rTensor G.detLine) <|
    (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)).injective
      ((h K φ rfl).trans (h' K φ rfl).symm)

/-- **Canonical isomorphisms are unique** over a perfect ring in which `p = 0`. -/
theorem IsCanonicalDetLineEquiv.eq [PerfectRing A p] (hA : (p : A) = 0)
    {e e' : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    (he' : IsCanonicalDetLineEquiv hI F G e') : e = e' :=
  LinearEquiv.ext fun x ↦ (he x).unique hA (he' x)

/-- Over a perfect ring in which `p = 0`, there is a canonical isomorphism if every element of
either determinant line corresponds to an element of the other one. -/
private theorem exists_isCanonicalDetLineEquiv_of_forall_exists [PerfectRing A p]
    (hA : (p : A) = 0) (h : ∀ x, ∃ y, IsCanonicalValue hI F G x y)
    (h' : ∀ y, ∃ x, IsCanonicalValue hI G F y x) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  choose g hg using h
  choose g' hg' using h'
  refine ⟨
    { toFun := g
      map_add' x y := (hg (x + y)).unique hA fun K _ _ _ _ φ hφ ↦ by
        simp only [tmul_add, map_add, hg x K φ hφ, hg y K φ hφ]
      map_smul' c x := (hg (c • x)).unique hA fun K _ _ _ _ φ hφ ↦ by
        have := isMaximal_map_of_eq_span_p hI K
        simp only [Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul, RingHom.id_apply]
        exact congrArg _ (hg x K φ hφ)
      invFun := g'
      left_inv x := (hg' (g x)).unique hA fun K _ _ _ _ φ hφ ↦ (hg x K φ hφ).symm
      right_inv y := (hg (g' y)).unique hA fun K _ _ _ _ φ hφ ↦ (hg' y K φ hφ).symm }, hg⟩

end Unique

/-! ### Descent -/

section Descent

variable {B : Type u} [CommRing B] [PerfectRing B p] [Algebra (WittVector p A) (WittVector p B)]
  {f : A →+* B} (hf : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  (hB : (p : B) = 0) {hI : I = Ideal.span {(p : WittVector p A)}} {F : I.DemazureFiltration μ Q}
  {G : I.DemazureFiltration ν Q}

omit [PerfectRing B p] in
include hf in
/-- Homomorphisms `A → K` and `B → K` are compatible if they induce homomorphisms from `W(A) ⧸ p`
and `W(B) ⧸ p` which are. -/
private theorem comp_eq_of_forall_apply_mk {K : Type*} [CommRing K] [Algebra (𝕎 A ⧸ I) K]
    {φ : A →+* K}
    (hφ : ∀ a, algebraMap (𝕎 A ⧸ I) K (Ideal.Quotient.mk I a) = φ (a.coeff 0))
    (ψ : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) →ₐ[𝕎 A ⧸ I] K) {φ' : B →+* K}
    (hφ' : ∀ b, ψ (Ideal.Quotient.mk _ b) = φ' (b.coeff 0)) : φ'.comp f = φ := by
  ext a
  have h := (hφ' (algebraMap (𝕎 A) (𝕎 B) (teichmuller p a))).symm
  rw [← Ideal.Quotient.algebraMap_quotient_map_quotient, ψ.commutes, hφ, hf, map_teichmuller,
    teichmuller_coeff_zero, teichmuller_coeff_zero] at h
  exact h

include hf hB in
/-- Let `z` be the element corresponding to the image of `x` in the determinant line of the base
change of `F` to `W(B)`, and let `ψ` be a homomorphism from `W(B) ⧸ p` to a perfect field `K`. The
image of `z` over `K` depends only on `x` and the composite `W(A) ⧸ p → K`. -/
private theorem rTensor_eq_of_isCanonicalValue {hinj : Injective (I.subtype.lTensor (𝕎 B))}
    {K : Type u} [Field K] [CharP K p]
    [PerfectRing K p] [Algebra (𝕎 A ⧸ I) K] [Algebra (𝕎 A) (𝕎 K)] {φ : A →+* K}
    (hK : ∀ a, algebraMap (𝕎 A ⧸ I) K (Ideal.Quotient.mk I a) = φ (a.coeff 0))
    (hφ : algebraMap (𝕎 A) (𝕎 K) = WittVector.map φ)
    [(I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal]
    {ρ : (𝕎 K ⧸ I.map (algebraMap (𝕎 A) (𝕎 K))) ≃ₐ[𝕎 A ⧸ I] K}
    (hρ : ∀ a, ρ (Ideal.Quotient.mk _ a) = a.coeff 0)
    (ψ : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) →ₐ[𝕎 A ⧸ I] K) {x : F.detLine}
    {z : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) ⊗[𝕎 A ⧸ I] G.detLine}
    (h : IsCanonicalValue (map_eq_span_p hI B) (F.baseChange (𝕎 B) hinj) (G.baseChange (𝕎 B) hinj)
      (F.detLineBaseChangeEquiv (𝕎 B) hinj (1 ⊗ₜ x)) (G.detLineBaseChangeEquiv (𝕎 B) hinj z)) :
    ψ.toLinearMap.rTensor _ z = ρ.toLinearMap.rTensor _
      ((G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)).symm
        (F.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K) (1 ⊗ₜ x))) := by
  obtain ⟨φ', hφ'⟩ := exists_ringHom_forall_apply_mk hB (map_eq_span_p hI B) ψ.toRingHom
  let := (WittVector.map (p := p) φ').toAlgebra
  have := isMaximal_map_of_eq_span_p (map_eq_span_p hI B) K
  have hcomp : φ'.comp f = (RingHom.id K).comp φ := comp_eq_of_forall_apply_mk hf hK ψ hφ'
  obtain ⟨θ, Φ, hθ, hΦ, hF, hG⟩ :=
    exists_adicDet_map_baseChange F G hf hI hinj hφ rfl (.id K) hcomp
  -- The two maps from `W(B) ⧸ p` to `W(K) ⧸ p`, by the algebra structure and through `K`, agree.
  have hθ' (b : 𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) :
      algebraMap _ (𝕎 K ⧸ (I.map (algebraMap (𝕎 A) (𝕎 B))).map (algebraMap (𝕎 B) (𝕎 K))) b =
        θ (ρ.symm (ψ b)) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hb : ρ.symm (ψ (Ideal.Quotient.mk _ b)) =
        Ideal.Quotient.mk _ (WittVector.map φ' b) := by
      rw [AlgEquiv.symm_apply_eq, hρ, map_coeff]
      exact hφ' b
    rw [hb, hθ, Ideal.Quotient.algebraMap_quotient_map_quotient, WittVector.map_id,
      RingHom.algebraMap_toAlgebra, RingHom.id_apply]
  -- So the element attached to `z` at `K` is given by the image of `z` over `K`.
  have hz (z : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) ⊗[𝕎 A ⧸ I] G.detLine) :
      (G.baseChange (𝕎 B) hinj).detLineBaseChangeAdicEquiv
          (lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) K)
          (1 ⊗ₜ G.detLineBaseChangeEquiv (𝕎 B) hinj z) =
        Φ (G.detLineBaseChangeAdicEquiv (lTensor_subtype_injective_of_eq_span_p hI K)
          (ρ.symm.toLinearMap.rTensor _ (ψ.toLinearMap.rTensor _ z))) := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
    | tmul b y =>
      have hy : ρ.symm.toLinearMap.rTensor G.detLine (ψ.toLinearMap.rTensor _ (b ⊗ₜ y)) =
          ρ.symm (ψ b) • (1 ⊗ₜ y) := by simp [smul_tmul']
      rw [hy, tmul_eq_smul_one_tmul b y, map_smul,
        Ideal.Filtration.detLineBaseChangeAdicEquiv_one_tmul_smul, map_smul, Φ.map_smulₛₗ, hG, hθ']
  have h' := (hz z).symm.trans ((h K φ' rfl).trans (hF x))
  rw [← hΦ h', LinearEquiv.symm_apply_apply, ← LinearMap.rTensor_comp_apply]
  simp

/-- If `A → B k` is a family of homomorphisms of perfect rings in which `p = 0`, which is jointly a
v-cover, then so is the family of the homomorphisms `W(A) ⧸ p → W(B k) ⧸ p`. -/
private theorem isVCover_pi_algebraMap_quotient [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) {ι : Type} {B : ι → Type u} [∀ k, CommRing (B k)]
    [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)
    [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k)) :
    (RingHom.pi fun k ↦ algebraMap (𝕎 A ⧸ I)
      (𝕎 (B k) ⧸ I.map (algebraMap (𝕎 A) (𝕎 (B k))))).IsVCover := by
  have hB (k : ι) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  obtain ⟨σ, hσ⟩ := exists_quotientEquiv hA hI
  choose τ hτ using fun k ↦ exists_quotientEquiv (hB k) (map_eq_span_p hI (B k))
  have h : (RingHom.pi fun k ↦ algebraMap (𝕎 A ⧸ I)
      (𝕎 (B k) ⧸ I.map (algebraMap (𝕎 A) (𝕎 (B k))))) =
      ((RingEquiv.piCongrRight τ).symm.toRingHom.comp (RingHom.pi f)).comp σ.toRingHom := by
    refine RingHom.ext fun a ↦ funext fun k ↦ (τ k).injective ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp [hσ, hτ, Ideal.Quotient.algebraMap_quotient_map_quotient, halg, map_coeff]
  rw [h]
  exact (RingHom.IsVCover.of_bijective σ.bijective).comp
    (hf.comp (.of_bijective (RingEquiv.bijective _)))

/-- If the image of `x` over every member of a finite v-covering family corresponds to some element
of the determinant line of the base change of `G`, then `x` corresponds to some element of the
determinant line of `G`. -/
private theorem exists_isCanonicalValue_of_isVCover [PerfectRing A p] (hA : (p : A) = 0)
    {ι : Type} [_root_.Finite ι] {B : ι → Type u} [∀ k, CommRing (B k)]
    [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)
    [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k))
    (hinj : ∀ k, Injective (I.subtype.lTensor (𝕎 (B k)))) {x : F.detLine}
    (h : ∀ k, ∃ y, IsCanonicalValue (map_eq_span_p hI (B k)) (F.baseChange (𝕎 (B k)) (hinj k))
      (G.baseChange (𝕎 (B k)) (hinj k))
      (F.detLineBaseChangeEquiv (𝕎 (B k)) (hinj k) (1 ⊗ₜ x)) y) :
    ∃ y, IsCanonicalValue hI F G x y := by
  have hB (k : ι) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  have := perfectRing_quotient hA hI
  have (k : ι) : IsReduced (𝕎 (B k) ⧸ I.map (algebraMap (𝕎 A) (𝕎 (B k)))) :=
    have := perfectRing_quotient (hB k) (map_eq_span_p hI (B k))
    isReduced_of_perfectRing_of_natCast_eq_zero (p := p)
      (natCast_quotient_eq_zero (map_eq_span_p hI (B k)))
  choose y hy using h
  choose z hz using fun k ↦ (G.detLineBaseChangeEquiv (𝕎 (B k)) (hinj k)).surjective (y k)
  -- By descent of elements, the `z k` come from an element `y₀` of the determinant line of `G`.
  obtain ⟨y₀, hy₀, -⟩ := (isVCover_pi_algebraMap_quotient hA hI hf halg)
    |>.existsUnique_forall_tmul_one_eq_of_perfectField p (natCast_quotient_eq_zero hI)
      (P := G.detLine) (fun k ↦ TensorProduct.comm _ _ _ (z k)) fun k l K _ _ _ _ g g' ↦ by
    obtain ⟨φ, hφ⟩ := exists_ringHom_forall_apply_mk hA hI (algebraMap (𝕎 A ⧸ I) K)
    let := (WittVector.map (p := p) φ).toAlgebra
    have := isMaximal_map_of_eq_span_p hI K
    obtain ⟨ρ, hρ⟩ := exists_algEquiv hI rfl hφ
    have hk := rTensor_eq_of_isCanonicalValue (hI := hI) (halg k) (hB k) hφ rfl hρ g (hz k ▸ hy k)
    have hl := rTensor_eq_of_isCanonicalValue (hI := hI) (halg l) (hB l) hφ rfl hρ g' (hz l ▸ hy l)
    rw [LinearMap.lTensor_comm, LinearMap.lTensor_comm, hk, hl]
  refine ⟨y₀, fun K _ _ _ _ φ hφ ↦ ?_⟩
  -- After an extension `K → L`, the homomorphism `A → K` extends to some `B k`.
  obtain ⟨k, L, _, _, _, i, ψ, hi⟩ := RingHom.exists_perfectField_comp_eq p hf.comap_surjective φ
  let := (WittVector.map (p := p) ψ).toAlgebra
  have := isMaximal_map_of_eq_span_p hI K
  have := isMaximal_map_of_eq_span_p (map_eq_span_p hI (B k)) L
  obtain ⟨θ, Φ, -, hΦ, hF, hG⟩ :=
    exists_adicDet_map_baseChange F G (halg k) hI (hinj k) hφ rfl i hi
  have hk : 1 ⊗ₜ y₀ = z k := (TensorProduct.comm _ _ _).injective (hy₀ k)
  have := hy k L ψ rfl
  rw [← hz k, ← hk] at this
  exact hΦ ((hG y₀).symm.trans (this.trans (hF x)))

end Descent

/-- `TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_isVCover` for perfect rings `B k`. -/
private theorem exists_isCanonicalDetLineEquiv_of_isVCover_of_perfectRing [PerfectRing A p]
    (hA : (p : A) = 0) (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k))
    (hinj : ∀ k, Injective (I.subtype.lTensor (𝕎 (B k))))
    (h : ∀ k, ∃ e, IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast])
      (F.baseChange (𝕎 (B k)) (hinj k)) (G.baseChange (𝕎 (B k)) (hinj k)) e) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  choose e he using h
  exact exists_isCanonicalDetLineEquiv_of_forall_exists hA
    (fun x ↦ exists_isCanonicalValue_of_isVCover hA hf halg hinj fun k ↦ ⟨_, he k _⟩)
    fun y ↦ exists_isCanonicalValue_of_isVCover hA hf halg hinj fun k ↦ ⟨_, (he k).symm _⟩

/-- Let `A → B → C` be ring homomorphisms, with `C` reduced. If there is a canonical isomorphism of
the determinant lines of the base changes of `F` and `G` to `W(B)`, there is one for their base
changes to `W(C)`. -/
private theorem exists_isCanonicalDetLineEquiv_baseChange_of_comp
    (hI : I = Ideal.span {(p : 𝕎 A)}) {F : I.DemazureFiltration μ Q}
    {G : I.DemazureFiltration ν Q} {B C : Type u} [CommRing B] [CommRing C] [IsReduced C]
    [Algebra (𝕎 A) (𝕎 B)] [Algebra (𝕎 A) (𝕎 C)] {f : A →+* B} (g : B →+* C)
    (hf : algebraMap (𝕎 A) (𝕎 B) = WittVector.map f)
    (hg : algebraMap (𝕎 A) (𝕎 C) = WittVector.map (g.comp f))
    (hB : Injective (I.subtype.lTensor (𝕎 B))) (hC : Injective (I.subtype.lTensor (𝕎 C)))
    (h : ∃ e, IsCanonicalDetLineEquiv (map_eq_span_p hI B) (F.baseChange (𝕎 B) hB)
      (G.baseChange (𝕎 B) hB) e) :
    ∃ e, IsCanonicalDetLineEquiv (map_eq_span_p hI C) (F.baseChange (𝕎 C) hC)
      (G.baseChange (𝕎 C) hC) e := by
  obtain ⟨e, he⟩ := h
  let := (WittVector.map (p := p) g).toAlgebra
  have : IsScalarTower (𝕎 A) (𝕎 B) (𝕎 C) := .of_algebraMap_eq fun a ↦ by
    ext n
    simp [RingHom.algebraMap_toAlgebra, hf, hg, map_coeff]
  let := (Ideal.quotientMap (I := I.map (algebraMap (𝕎 A) (𝕎 B)))
    (I.map (algebraMap (𝕎 A) (𝕎 C))) (algebraMap (𝕎 B) (𝕎 C)) (by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_map, ← IsScalarTower.algebraMap_eq])).toAlgebra
  have : IsScalarTower (𝕎 B) (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B)))
      (𝕎 C ⧸ I.map (algebraMap (𝕎 A) (𝕎 C))) := .of_algebraMap_eq' rfl
  have hBC := lTensor_subtype_injective_of_eq_span_p (map_eq_span_p hI B) C
  let ε := AlgebraTensorModule.cancelBaseChange (𝕎 A) (𝕎 B) (𝕎 C) (𝕎 C) Q
  -- The steps over `W(C)` are the base changes of those over `W(B)`.
  have hε (N : Submodule (𝕎 A) Q) :
      ((N.baseChange (𝕎 B)).baseChange (𝕎 C)).map ε.toLinearMap = N.baseChange (𝕎 C) := by
    simpa using Submodule.map_baseChange_baseChange (LinearEquiv.refl _ _).toLinearMap
      ε.toLinearMap (LinearEquiv.refl _ _).toLinearMap (by simp [ε]) N
  let bF := Ideal.Filtration.detLineBaseChangeEquiv (F := (F.baseChange (𝕎 B) hB).toFiltration)
    (G := (F.baseChange (𝕎 C) hC).toFiltration) (h := univ.sup μ) ε (fun i _ ↦ by simp [hε])
    fun i _ ↦ (F.baseChange (𝕎 B) hB).lTensor_subtype_N_injective hBC i
  let bG := Ideal.Filtration.detLineBaseChangeEquiv (F := (G.baseChange (𝕎 B) hB).toFiltration)
    (G := (G.baseChange (𝕎 C) hC).toFiltration) (h := univ.sup ν) ε (fun i _ ↦ by simp [hε])
    fun i _ ↦ (G.baseChange (𝕎 B) hB).lTensor_subtype_N_injective hBC i
  exact ⟨bF.symm ≪≫ₗ e.baseChange _ _ _ _ ≪≫ₗ bG, he.of_forall_detLineBaseChangeEquiv (f := g) rfl
    hBC _ _ fun x ↦ (congrArg (bG ∘ e.baseChange _ _ _ _) (bF.symm_apply_apply _)).trans
      (congrArg bG (LinearEquiv.baseChange_tmul ..))⟩

/-- **Existence of canonical isomorphisms is local for the v-topology.** Let `A` be a perfect ring
in which `p = 0`, and `A → B k` a finite family of ring homomorphisms which is jointly a v-cover. If
there are canonical isomorphisms of the determinant lines of the base changes of `F` and `G` to all
`W(B k)`, there is a canonical isomorphism of the determinant lines of `F` and `G`. The rings `B k`
need not be perfect, only the base changes of the filtrations have to be defined; this holds for
`B k` reduced, by `TauCeti.WittVector.lTensor_subtype_injective_of_eq_span_p`. -/
theorem exists_isCanonicalDetLineEquiv_of_isVCover [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)
    [∀ k, Algebra (𝕎 A) (𝕎 (B k))]
    (halg : ∀ k, algebraMap (𝕎 A) (𝕎 (B k)) = WittVector.map (f k))
    (hinj : ∀ k, Injective (I.subtype.lTensor (𝕎 (B k))))
    (h : ∀ k, ∃ e, IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast])
      (F.baseChange (𝕎 (B k)) (hinj k)) (G.baseChange (𝕎 (B k)) (hinj k)) e) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  have hB (k : ι) : (p : B k) = 0 := by rw [← map_natCast (f k), hA, map_zero]
  -- Pass to the perfections `C k` of the `B k`.
  obtain ⟨C, _, _, j, _, hC⟩ := hf.exists_perfectRing_isPRadical p hB
  have (k : ι) : IsReduced (C k) := isReduced_of_perfectRing_of_natCast_eq_zero (p := p) <| by
    rw [← map_natCast (j k), hB, map_zero]
  let (k : ι) : Algebra (𝕎 A) (𝕎 (C k)) := (WittVector.map ((j k).comp (f k))).toAlgebra
  exact exists_isCanonicalDetLineEquiv_of_isVCover_of_perfectRing hA hI F G hC (fun _ ↦ rfl)
    (fun k ↦ lTensor_subtype_injective_of_eq_span_p hI (C k)) fun k ↦
      exists_isCanonicalDetLineEquiv_baseChange_of_comp hI (j k) (halg k) rfl (hinj k) _ (h k)

end TauCeti.WittVector
