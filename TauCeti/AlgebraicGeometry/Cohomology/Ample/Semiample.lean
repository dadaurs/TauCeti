/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
import TauCeti.AlgebraicGeometry.Cohomology.AmpleUniform
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Finite
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-!
# Uniform Serre vanishing for semiample twists

Let `X` be proper over a Noetherian ring, `A` an ample and `B` a semiample line bundle on `X`, and
`F` a quasi-coherent `𝒪_X`-module of finite type. Serre vanishing gives, for each `c`, a bound
`k(c)` with `H^q(X, F ⊗ Aᵏ ⊗ Bᶜ) = 0` for `q > 0` and `k ≥ k(c)`. This file shows that the bound
can be chosen independently of `c`
(`LineBundleClass.IsAmple.eventually_subsingleton_cohomology_tensor_of_isSemiample`).

The proof is a descending induction on the degree, starting from the vanishing of quasi-coherent
cohomology in large degrees. Suppose first that `B` is globally generated. There is an exact
sequence `0 → G → (F ⊗ B⁻¹)^I → F → 0` with `I` finite and `G` coherent. After twisting,
`H^q(F ⊗ Aᵏ ⊗ Bᶜ)` lies between a finite sum of copies of `H^q(F ⊗ Aᵏ ⊗ Bᶜ⁻¹)` and
`H^{q+1}(G ⊗ Aᵏ ⊗ Bᶜ)`. The latter vanishes for `k` large, uniformly in `c`, by the induction
hypothesis, and an induction on `c` reduces the vanishing to the case `c = 0`, which is Serre
vanishing for `F`. If only `Bʳ` is globally generated, apply this to `Bʳ` and to the sheaves
`F ⊗ Bʲ` for `0 ≤ j < r`.

Semiample line bundles are nef. For `X` projective, the same uniform bound holds for all nef twists:
this is Fujita's vanishing theorem over an algebraically closed field, and Keeler's theorem over a
Noetherian ring. The semiample case has the elementary proof given here.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.2 and
  Proposition III.5.3, for Serre vanishing.
* D. S. Keeler, *Ample filters of invertible sheaves*, J. Algebra 259 (2003), 243–283, Theorem 1.5,
  with a corrigendum in J. Algebra 507 (2018), 592–598, for uniform vanishing for nef twists over a
  Noetherian ring.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Theorem 1.4.35, for Fujita's vanishing theorem.
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}}

namespace InvertibleSheaf

/-- A factorization of the class of a line bundle `P` as the product of the classes of `K` and `Q`
gives `F ⊗ P ≅ (F ⊗ K) ⊗ Q` for every sheaf of modules `F`. -/
private theorem nonempty_tensor_iso_of_mk_eq_mul {P K Q : InvertibleSheaf X}
    (h : LineBundleClass.mk P = LineBundleClass.mk K * LineBundleClass.mk Q) (F : X.Modules) :
    Nonempty (F ⊗ P.obj ≅ (F ⊗ K.obj) ⊗ Q.obj) := by
  rw [← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff] at h
  exact h.map fun e ↦ whiskerLeftIso F (e ≪≫ tensorProductObjIso K Q) ≪≫ (α_ _ _ _).symm

/-- **The inductive step of uniform vanishing.** Let `B` be a globally generated line bundle on a
quasi-compact locally Noetherian scheme and `F` a coherent sheaf. There is a coherent sheaf `G` such
that `H^q(X, F ⊗ Q) = 0` and `H^{q+1}(X, G ⊗ P) = 0` imply `H^q(X, F ⊗ P) = 0` whenever `P` is
isomorphic to `B ⊗ Q`. -/
private theorem IsGloballyGenerated.exists_forall_subsingleton_cohomology_tensor
    [CompactSpace X] [IsLocallyNoetherian X] {B : InvertibleSheaf X} (hB : B.IsGloballyGenerated)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∃ G : X.Modules, G.IsFinitePresentation ∧ ∀ (P Q : InvertibleSheaf X) (q : ℕ),
      LineBundleClass.mk P = LineBundleClass.mk B * LineBundleClass.mk Q →
      Subsingleton (Cohomology (F ⊗ Q.obj) q) → Subsingleton (Cohomology (G ⊗ P.obj) (q + 1)) →
      Subsingleton (Cohomology (F ⊗ P.obj) q) := by
  obtain ⟨I, _, π, _⟩ := hB.exists_epi_tensor_dual_tensor_free F
  -- `G` is the kernel of a surjection from a finite sum of copies of `F ⊗ B⁻¹` onto `F`.
  refine ⟨kernel π, isFinitePresentation_kernel π, fun P Q q hP hF hG ↦ ?_⟩
  -- The middle term is a finite direct sum of copies of `F ⊗ Q`.
  let E := (FiniteLocallyFreeSheaf.free X I).obj
  obtain ⟨e⟩ := nonempty_tensor_iso_of_mk_eq_mul (P := Q) (K := B.dual) (Q := P)
    (by rw [hP, ← LineBundleClass.inv_mk, inv_mul_cancel_left]) F
  let e' : (F ⊗ Q.obj) ⊗ E ≅ P.obj ⊗ (F ⊗ B.dual.obj) ⊗ E :=
    whiskerRightIso (e ≪≫ β_ _ _) E ≪≫ α_ _ _ _
  have hE := (subsingleton_cohomology_congr e' q).mp (subsingleton_cohomology_tensor_free _ I q hF)
  exact (subsingleton_cohomology_congr (β_ F P.obj) q).mpr
    (subsingleton_cohomology_X₃
      (shortExact_map_tensorLeft P.obj (TauCeti.kernelSequence_shortExact π)) q (q + 1) rfl hE
      ((subsingleton_cohomology_congr (β_ (kernel π) P.obj) (q + 1)).mp hG))

end InvertibleSheaf

namespace LineBundleClass

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]
  {a b : LineBundleClass X} (ha : a.IsAmple)

include f ha

/-- Uniform vanishing in degrees `≥ n`, by descending induction on `n`, for a globally generated
class `b`. -/
private theorem IsAmple.eventually_subsingleton_cohomology_tensor_of_isGloballyGenerated
    (hb : b.IsGloballyGenerated) (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∀ᶠ k in Filter.atTop, ∀ (c : ℕ) (P : InvertibleSheaf X), LineBundleClass.mk P = a ^ k * b ^ c →
      ∀ q > 0, Subsingleton (Cohomology (F ⊗ P.obj) q) := by
  have : CompactSpace X := ha.compactSpace
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨A, rfl⟩ := mk_surjective a
  obtain ⟨B, rfl, hB⟩ := isGloballyGenerated_iff.mp hb
  obtain ⟨N, hN⟩ := exists_subsingleton_cohomology X
  -- Descending induction on a lower bound `n` for the degree, for all coherent sheaves.
  suffices h : ∀ n ≤ N, ∀ (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType],
      ∀ᶠ k in Filter.atTop, ∀ (c : ℕ) (P : InvertibleSheaf X),
        LineBundleClass.mk P = LineBundleClass.mk A ^ k * LineBundleClass.mk B ^ c →
        ∀ q > 0, n ≤ q → Subsingleton (Cohomology (F ⊗ P.obj) q) from
    (h 0 N.zero_le F).mono fun k hk c P hP q hq ↦ hk c P hP q hq q.zero_le
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    refine fun F _ _ ↦ .of_forall fun k c P _ q _ hq ↦ ?_
    have := P.isQuasicoherent_obj
    exact hN (F ⊗ P.obj) q hq
  | of_succ n _ ih =>
    intro F _ _
    obtain ⟨G, _, hG⟩ := hB.exists_forall_subsingleton_cohomology_tensor F
    have := isQuasicoherent_of_isFinitePresentation G
    have := isFiniteType_of_isFinitePresentation G
    filter_upwards [ih F, ih G,
      A.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple ha f F] with k hkF hkG hkA c
    -- Above degree `n` this is the induction hypothesis; in degree `n`, induct on `c`.
    induction c with
    | zero =>
      intro P hP q hq _
      rw [pow_zero, mul_one, ← mk_objTensorPow, mk_eq_mk_iff] at hP
      obtain ⟨e⟩ := hP
      exact (subsingleton_cohomology_congr (whiskerLeftIso F e) q).mpr (hkA q hq)
    | succ c ihc =>
      intro P hP q hq hnq
      obtain rfl | hnq := hnq.eq_or_lt
      · refine hG P (B.dual ⊗ P) n ?_ (ihc _ ?_ n hq le_rfl)
          (hkG (c + 1) P hP (n + 1) n.succ_pos le_rfl)
        · rw [mk_tensorObj, ← inv_mk, mul_inv_cancel_left]
        · rw [mk_tensorObj, ← inv_mk, hP, pow_succ', mul_left_comm, inv_mul_cancel_left]
      · exact hkF (c + 1) P hP q hq hnq

/-- **Uniform Serre vanishing for semiample twists.** Let `X` be proper over a Noetherian ring,
`a` an ample and `b` a semiample line-bundle class on `X`, and `F` a quasi-coherent sheaf of finite
type. For all sufficiently large `k`, `H^q(X, F ⊗ P) = 0` for all `q > 0`, all `c ≥ 0` and all line
bundles `P` of class `aᵏ * bᶜ`: the bound on `k` does not depend on `c`. -/
theorem IsAmple.eventually_subsingleton_cohomology_tensor_of_isSemiample (hb : b.IsSemiample)
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    ∀ᶠ k in Filter.atTop, ∀ (c : ℕ) (P : InvertibleSheaf X), LineBundleClass.mk P = a ^ k * b ^ c →
      ∀ q > 0, Subsingleton (Cohomology (F ⊗ P.obj) q) := by
  obtain ⟨r, hr, hgen⟩ := isSemiample_iff.mp hb
  obtain ⟨B, rfl⟩ := mk_surjective b
  -- Apply the globally generated case to `bʳ` and to the sheaves `F ⊗ Bʲ` for `j < r`.
  have h (j : Fin r) := by
    have := (B.objTensorPow j).isQuasicoherent_obj
    have := (B.objTensorPow j).isFiniteType_obj
    exact ha.eventually_subsingleton_cohomology_tensor_of_isGloballyGenerated f hgen
      (F ⊗ (B.objTensorPow j).obj)
  filter_upwards [Filter.eventually_all.mpr h] with k hk c P hP q hq
  let K := B.objTensorPow (c % r)
  have hK : LineBundleClass.mk (K.dual ⊗ P) =
      a ^ k * (LineBundleClass.mk B ^ r) ^ (c / r) := by
    rw [mk_tensorObj, ← inv_mk, inv_mul_eq_iff_eq_mul, hP, mk_objTensorPow, mul_left_comm,
      ← pow_mul, ← pow_add, Nat.mod_add_div]
  obtain ⟨e⟩ := InvertibleSheaf.nonempty_tensor_iso_of_mk_eq_mul (P := P) (K := K)
    (Q := K.dual ⊗ P) (by rw [mk_tensorObj, ← inv_mk, mul_inv_cancel_left]) F
  exact (subsingleton_cohomology_congr e q).mpr (hk ⟨c % r, c.mod_lt hr⟩ (c / r) _ hK q hq)

end LineBundleClass

end TauCeti.AlgebraicGeometry
