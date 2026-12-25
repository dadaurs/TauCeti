module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Algebra.Pi
import TauCeti.RingTheory.Flat.BaseChangeSubmodule
import TauCeti.RingTheory.Flat.Reduced.PrimeDetection
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.Perfect.TensorProduct
import TauCeti.RingTheory.RingHom.VCover.Equalizer
import TauCeti.RingTheory.RingHom.VCover.FiniteFamily

public section

open TensorProduct

universe u v

variable (p : ℕ) [Fact p.Prime]

theorem Module.Flat.eq_of_forall_perfectField_one_tmul_eq {A : Type u} [CommRing A] [IsReduced A]
    (hA : (p : A) = 0) {P : Type*} [AddCommGroup P] [Module A P] [Module.Flat A P] {x y : P}
    (h : ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra A K],
      (1 : K) ⊗ₜ[A] x = 1 ⊗ₜ y) : x = y := by
  by_contra hxy
  obtain ⟨𝔭, _, hx⟩ := exists_isPrime_notMem_smul_top (A := A) (sub_ne_zero.2 hxy)
  obtain ⟨K, _, _, _, φ, rfl⟩ := 𝔭.exists_ringHom_perfectField_ker_eq hA
  let := φ.toAlgebra
  refine hx (mem_smul_top_of_one_tmul_mem (S := K)
    (Ideal.comap_mono ((Ideal.map_eq_bot_iff_le_ker _).2 le_rfl).le) ?_)
  rw [tmul_sub, h K, sub_self]
  exact zero_mem _

namespace RingHom.IsVCover

theorem exists_perfectField_comp_eq {A : Type u} [CommRing A] {ι : Type} [_root_.Finite ι]
    {B : ι → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k} (hf : (RingHom.pi f).IsVCover)
    {K : Type u} [Field K] [CharP K p] (φ : A →+* K) :
    ∃ (k : ι) (L : Type u) (_ : Field L) (_ : CharP L p) (_ : PerfectRing L p) (i : K →+* L)
      (ψ : B k →+* L), ψ.comp (f k) = i.comp φ := by
  obtain ⟨𝔮, h𝔮⟩ := hf.comap_surjective ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  obtain ⟨Ω, _, i, j, hij⟩ := RingHom.exists_field_comp_eq_comp_of_ker_eq φ
    ((algebraMap _ 𝔮.asIdeal.ResidueField).comp (RingHom.pi f)) <| by
      rw [← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
      exact congrArg PrimeSpectrum.asIdeal h𝔮.symm
  have : CharP Ω p := charP_of_injective_ringHom i.injective p
  obtain ⟨L, _, _, _, l, -⟩ :=
    (⊥ : Ideal Ω).exists_ringHom_perfectField_ker_eq (CharP.cast_eq_zero Ω p)
  obtain ⟨k, ψ, hψ⟩ := AlgHom.exists_eq_comp_piEvalAlgHom
    ((l.comp j).comp (algebraMap _ 𝔮.asIdeal.ResidueField)).toNatAlgHom
  refine ⟨k, L, ‹_›, ‹_›, ‹_›, l.comp i, ψ, ?_⟩
  rw [RingHom.comp_assoc, hij]
  ext a
  exact congr($hψ fun k ↦ f k a).symm

theorem existsUnique_forall_tmul_one_eq_of_perfectField {A : Type u}
    [CommRing A] [PerfectRing A p] (hA : (p : A) = 0) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] [∀ k, Algebra A (B k)]
    (hB : (RingHom.pi fun k ↦ algebraMap A (B k)).IsVCover) {P : Type*} [AddCommGroup P]
    [Module A P] [Module.Flat A P] (t : ∀ k, P ⊗[A] B k)
    (ht : ∀ (k l : ι) (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra A K]
      (g : B k →ₐ[A] K) (g' : B l →ₐ[A] K),
      g.toLinearMap.lTensor P (t k) = g'.toLinearMap.lTensor P (t l)) :
    ∃! x : P, ∀ k, x ⊗ₜ[A] (1 : B k) = t k := by
  have hB' {S : Type u} [CommRing S] [Algebra A S] : (p : S) = 0 := by
    rw [← map_natCast (algebraMap A S), hA, map_zero]
  have (k : ι) : IsReduced (B k) := TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero hB'
  refine hB.existsUnique_forall_tmul_one_eq p hA t fun k l ↦ ?_
  have : IsReduced (B k ⊗[A] B l) := by
    cases subsingleton_or_nontrivial A
    · have := RingHom.codomain_trivial (algebraMap A (B k ⊗[A] B l))
      infer_instance
    · have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hA
      exact TauCeti.isReduced_of_perfectRing_of_natCast_eq_zero (p := p) hB'
  refine (TensorProduct.comm A P (B k ⊗[A] B l)).injective <|
    Module.Flat.eq_of_forall_perfectField_one_tmul_eq p (A := B k ⊗[A] B l) hB' fun K _ _ _ _ ↦ ?_
  let := Algebra.compHom K (algebraMap A (B k ⊗[A] B l))
  have : IsScalarTower A (B k ⊗[A] B l) K := .of_algebraMap_eq' rfl
  let q : B k ⊗[A] B l →ₐ[A] K := IsScalarTower.toAlgHom A _ K
  have hq (z : P ⊗[A] (B k ⊗[A] B l)) : AlgebraTensorModule.cancelBaseChange A (B k ⊗[A] B l) K K P
      (1 ⊗ₜ TensorProduct.comm A P _ z) = TensorProduct.comm A P K (q.toLinearMap.lTensor P z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x b => simp [q, Algebra.smul_def]
    | add z w hz hw => simp only [map_add, tmul_add, hz, hw]
  refine (AlgebraTensorModule.cancelBaseChange A (B k ⊗[A] B l) K K P).injective ?_
  rw [hq, hq, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  exact congrArg _ (ht k l K (q.comp Algebra.TensorProduct.includeLeft)
    (q.comp Algebra.TensorProduct.includeRight))

end RingHom.IsVCover
