/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Basic

import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.BaseChange
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.RingHom.VCover.ValuationRing
import TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Local existence of Demazure chains

Let `Λ₀` and `Λ` be Witt vector lattices of rank `n` over a perfect ring `A` with `p = 0`, and let
`S` be a set of types `μ : Fin n → ℕ`. Suppose that over every perfect field over `A` there is a
Demazure chain from `Λ₀` to `Λ` whose type lies in `S`; the type may depend on the field. This file
shows that such chains then exist locally for the v-topology: there are perfect rings `B μ` over
`A`, one for each `μ ∈ S`, such that `A → ∏ μ, B μ` is a v-cover and there is a chain of type `μ`
from `Λ₀` to `Λ` over `B μ`. If `S` is finite, the maps `A → B μ` form a covering for the
v-topology.

The proof is by the valuative criterion. The ring `A` has a v-cover by a product of perfect
valuation rings `V i`. A chain over the fraction field of `V i` has some type `m i ∈ S`, and `B μ`
is the product of the `V i` with `m i = μ`. Demazure filtrations over the fraction fields extend to
such a product, and chains from `Λ₀` to `Λ` are Demazure filtrations of `Λ₀ ⧸ Λ`.

For the standard lattice `Λ₀ = W(A)ⁿ` this says that the Demazure resolutions of type `μ ∈ S`
together cover the union `Gr_S` of the Schubert bounds `Gr_{≤μ}`. So constructions on `Gr_S` which
are local for the v-topology, such as that of its determinant line bundle, can be made on the
resolutions.

## Main results

* `TauCeti.AffineGrassmannian.exists_isVCover_and_isDemazureChain`: Demazure chains between two
  lattices exist locally for the v-topology if they exist at all perfect fields.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq`: the
  points of `Gr_S` over a perfect field are the images of the Demazure resolutions of type `μ ∈ S`.
* `TauCeti.AffineGrassmannian.exists_isVCover_and_demazureResolutionEnd_eq`: every point of `Gr_S`
  lifts to the Demazure resolutions of type `μ ∈ S` locally for the v-topology.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Lemma 6.2, §7 (7.10–7.13) and Proposition 8.6.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe w u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

/-- **Demazure chains extend over products of valuation rings.** Let `V i` be perfect valuation
rings of characteristic `p` with fields of fractions `K i`, and let `Λ ⊆ Λ₀` be lattices over
`W(∏ i, V i)`. If there is a Demazure chain of type `μ` from `Λ₀` to `Λ` over each `W(K i)`, then
there is one over `W(∏ i, V i)`. -/
private theorem exists_isDemazureChain_pi_valuationRing {ι : Type*} {V : ι → Type w}
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CharP (V i) p]
    [∀ i, PerfectRing (V i) p] (K : ι → Type w) [∀ i, Field (K i)] [∀ i, Algebra (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)] {κ : Type*} [Finite κ] {κ' : Type*} [Fintype κ']
    {μ : κ' → ℕ} {Λ₀ Λ : ProjectiveLattice (𝕎 (∀ i, V i)) (Localization.Away (p : 𝕎 (∀ i, V i)))
      (κ → Localization.Away (p : 𝕎 (∀ i, V i)))} (hle : Λ ≤ Λ₀)
    (h : ∀ i, ∃ c : ℕ → ProjectiveLattice (𝕎 (K i)) (Localization.Away (p : 𝕎 (K i)))
        (κ → Localization.Away (p : 𝕎 (K i))),
      c 0 = Λ₀.awayNatCastBaseChange
          (WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i))) ∧
        IsDemazureChain (p : 𝕎 (K i)) μ c ∧
          c (univ.sup μ) = Λ.awayNatCastBaseChange
            (WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))) :
    ∃ c, c 0 = Λ₀ ∧ IsDemazureChain (p : 𝕎 (∀ i, V i)) μ c ∧ c (univ.sup μ) = Λ := by
  let (i : ι) : Algebra (𝕎 (∀ i, V i)) (𝕎 (K i)) :=
    (WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i))).toAlgebra
  -- The quotient `Λ₀ ⧸ Λ` is the cokernel of an isogeny of finite projective modules.
  have hfpd : Module.IsFPD (𝕎 (∀ i, V i)) (RelQuotient Λ₀ Λ) 1 := by
    rw [Module.IsFPD.succ_iff_ker (Submodule.mkQ_surjective _), Module.IsFPD.zero_iff,
      Submodule.ker_mkQ]
    let e := Submodule.comapSubtypeEquivOfLe (toSubmodule_le_toSubmodule.mpr hle)
    exact ⟨.equiv e.symm, .of_equiv e.symm⟩
  have htors : Module.IsTorsion' (RelQuotient Λ₀ Λ) (Submonoid.powers (p : 𝕎 (∀ i, V i))) := by
    obtain ⟨s, hs, h⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 (∀ i, V i))) Λ₀ Λ
    refine fun x ↦ ⟨⟨s, hs⟩, ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h x x.property)
  choose c hc using h
  choose e _ using fun i ↦ exists_isRelQuotientBaseChange
    (f := WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i))) rfl hle rfl rfl
  have hp (i : ι) : Ideal.span {(p : 𝕎 (K i))} =
      (Ideal.span {(p : 𝕎 (∀ i, V i))}).map (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i))) := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨G, -⟩ := WittVector.existsUnique_demazureFiltration_pi_valuationRing (fun _ ↦ rfl) hfpd
    htors fun i ↦ .congr (hp i) (e i).symm <|
      demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ
        (awayNatCastBaseChange_mono _ hle) ⟨c i, hc i⟩
  let C := (demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ hle).symm G
  exact ⟨C.val, C.property⟩

variable {S : Set (Fin n → ℕ)} {A : PerfAlg.{u} p}

/-- Two lattices satisfy `Λ ⊆ Λ₀` if there is a Demazure chain from `Λ₀` to `Λ` over every perfect
field over `A`. -/
private theorem le_of_forall_isDemazureChain {Λ₀ Λ : WittLattice n A}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), ∃ (μ : Fin n → ℕ)
      (c : ℕ → WittLattice n K), c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ ∧
        IsDemazureChain (p : 𝕎 K.obj) μ c ∧
          c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) : Λ ≤ Λ₀ := by
  have : PerfectRing ((ObjectProperty.ιOfLE
      isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A).obj p := A.perfectRing
  refine (le_iff_forall_perfectField (A := (ObjectProperty.ιOfLE
    isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A)).mpr fun K _ _ _ φ ↦ ?_
  obtain ⟨μ, c, h₀, hc, h₁⟩ := h ⟨.of K, isPerfectFpAlgebra_iff.mpr
    ⟨‹_›, CharP.cast_eq_zero K p⟩⟩ (Field.toIsField K) (ObjectProperty.homMk (CommRingCat.ofHom φ))
  exact h₁.ge.trans ((hc.antitone (Nat.zero_le _)).trans h₀.le)

/-- **Demazure chains exist locally for the v-topology.** Let `Λ₀` and `Λ` be Witt vector lattices
over a perfect ring `A` with `p = 0`. Suppose that over every perfect field over `A` there is a
Demazure chain from `Λ₀` to `Λ` of some type in `S`, which may depend on the field. Then there is a
family of perfect rings `B μ` over `A`, for `μ ∈ S`, such that `A → ∏ μ, B μ` is a v-cover and there
is a chain of type `μ` from `Λ₀` to `Λ` over `B μ`. The ring `B μ` may be zero. -/
theorem exists_isVCover_and_isDemazureChain {Λ₀ Λ : WittLattice n A}
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), ∃ μ ∈ S,
      ∃ c : ℕ → WittLattice n K, c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ ∧
        IsDemazureChain (p : 𝕎 K.obj) μ c ∧
          c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) :
    ∃ (B : S → PerfAlg.{u} p) (f : ∀ μ, A ⟶ B μ),
      (RingHom.pi fun μ ↦ (f μ).hom.hom).IsVCover ∧
        ∀ μ : S, ∃ c : ℕ → WittLattice n (B μ),
          c 0 = (perfectWittLatticeFunctor p n).map (f μ) Λ₀ ∧
            IsDemazureChain (p : 𝕎 (B μ).obj) μ.val c ∧
              c (univ.sup μ.val) = (perfectWittLatticeFunctor p n).map (f μ) Λ := by
  have hle := le_of_forall_isDemazureChain fun K hK φ ↦
    have ⟨μ, _, c, hc⟩ := h K hK φ
    ⟨μ, c, hc⟩
  obtain ⟨ι, V, _, _, _, _, _, f, hf⟩ :=
    exists_isVCover_pi_valuationRing A.obj A.natCast_eq_zero
  -- Choose a chain over the fraction field of each `V i`, of type `m i`.
  have hK (i : ι) : isPerfectFpAlgebra p (.of (FractionRing (V i))) := isPerfectFpAlgebra_iff.mpr
    ⟨IsFractionRing.perfectRing (V i) p, by
      rw [← map_natCast (algebraMap (V i) _), CharP.cast_eq_zero, map_zero]⟩
  choose m hm c hc using fun i ↦ h ⟨_, hK i⟩ (Field.toIsField (FractionRing (V i)))
    (ObjectProperty.homMk (CommRingCat.ofHom
      (((algebraMap (V i) (FractionRing (V i))).comp (Pi.evalRingHom V i)).comp f)))
  let B (μ : S) : PerfAlg.{u} p := ⟨.of (∀ i : {i // m i = μ}, V i),
    isPerfectFpAlgebra_pi (B := fun i : {i // m i = μ} ↦ .of (V i)) fun i ↦
      isPerfectFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero (V i) p⟩⟩
  let g (μ : S) : A ⟶ B μ := ObjectProperty.homMk
    (CommRingCat.ofHom (RingHom.pi fun i ↦ (Pi.evalRingHom V i).comp f))
  refine ⟨B, g, ?_, fun μ ↦ ?_⟩
  · -- The product of the `V i` is an algebra over the product of the `B μ`.
    let e : (∀ μ, (B μ).obj) →+* ∀ i, V i :=
      RingHom.pi fun i ↦ (Pi.evalRingHom (fun j : {j // m j = m i} ↦ V j) ⟨i, rfl⟩).comp
        (Pi.evalRingHom (fun μ ↦ (B μ).obj) ⟨m i, hm i⟩)
    exact .of_comp (g := e) hf
  · refine exists_isDemazureChain_pi_valuationRing (fun i : {i // m i = μ} ↦ FractionRing (V i))
      (awayNatCastBaseChange_mono _ hle) fun i ↦ ⟨c i, ?_⟩
    obtain ⟨h₀, h, h₁⟩ := hc i
    rw [i.property] at h h₁
    rw [perfectWittLatticeFunctor_map_apply, perfectWittLatticeFunctor_map_apply,
      ← awayNatCastBaseChange_comp, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact ⟨h₀, h, h₁⟩

/-- **The points of `Gr_S` over a perfect field.** Over a perfect field, a lattice lies in `Gr_S`
exactly when it is the last lattice of a point of the Demazure resolution of some type `μ ∈ S`. -/
theorem mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq {K : PerfAlg.{u} p}
    (hK : IsField K.obj) {Λ : WittLattice n K} :
    Λ ∈ (wittTypeSubfunctor p n S).obj K ↔
      ∃ μ ∈ S, ∃ c : (demazureResolution p n μ).obj K, (demazureResolutionEnd μ).app K c = Λ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · let := hK.toField
    have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr K.natCast_eq_zero
    obtain ⟨μ, hμ, hΛ⟩ := (mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE K.property).mp h
    obtain ⟨hle, ⟨F⟩⟩ := hasQuotientTypeLE_iff_nonempty_demazureFiltration.mp hΛ
    rw [(WittVector.irreducible p).maximalIdeal_eq] at F
    let c := (demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit _) μ hle).symm F
    exact ⟨μ, hμ, ⟨c.val, c.property.1, c.property.2.1⟩,
      (demazureResolutionStep_app_apply _ _ _).trans c.property.2.2⟩
  · rintro ⟨μ, hμ, c, rfl⟩
    exact wittTypeSubfunctor_mono (Set.singleton_subset_iff.mpr hμ) _ (demazureResolutionEnd_mem c)

/-- **The Demazure resolutions cover `Gr_S` for the v-topology.** For a point `Λ` of `Gr_S` over a
perfect ring `A` with `p = 0` there is a family of perfect rings `B μ` over `A`, for `μ ∈ S`, such
that `A → ∏ μ, B μ` is a v-cover and the base change of `Λ` to `B μ` is the last lattice of a point
of the Demazure resolution of type `μ`. The ring `B μ` may be zero. -/
theorem exists_isVCover_and_demazureResolutionEnd_eq {Λ : WittLattice n A}
    (h : Λ ∈ (wittTypeSubfunctor p n S).obj A) :
    ∃ (B : S → PerfAlg.{u} p) (f : ∀ μ, A ⟶ B μ),
      (RingHom.pi fun μ ↦ (f μ).hom.hom).IsVCover ∧
        ∀ μ : S, ∃ c : (demazureResolution p n μ.val).obj (B μ),
          (demazureResolutionEnd μ.val).app (B μ) c =
            (perfectWittLatticeFunctor p n).map (f μ) Λ := by
  -- Base change preserves the standard lattice, from which the points of the resolutions start.
  have hstd {B : PerfAlg.{u} p} (f : A ⟶ B) : (perfectWittLatticeFunctor p n).map f
      (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) = standard _ _ _ :=
    (perfectWittLatticeFunctor_map_apply f _).trans (awayNatCastBaseChange_standard _)
  obtain ⟨B, f, hf, hc⟩ := exists_isVCover_and_isDemazureChain (S := S) fun K hK φ ↦
    have ⟨μ, hμ, c, hc⟩ := (mem_wittTypeSubfunctor_iff_exists_demazureResolutionEnd_eq hK).mp
      ((wittTypeSubfunctor p n S).map φ h)
    ⟨μ, hμ, c.val, c.property.1.trans (hstd φ).symm, c.property.2,
      (demazureResolutionStep_app_apply _ _ _).symm.trans hc⟩
  refine ⟨B, f, hf, fun μ ↦ ?_⟩
  obtain ⟨c, h₀, hc, h₁⟩ := hc μ
  exact ⟨⟨c, h₀.trans (hstd _), hc⟩, (demazureResolutionStep_app_apply _ _ _).trans h₁⟩

end TauCeti.AffineGrassmannian
