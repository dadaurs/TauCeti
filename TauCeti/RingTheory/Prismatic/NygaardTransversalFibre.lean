/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardRegularReduction
public import TauCeti.RingTheory.Prismatic.NygaardDenseSaturation
import TauCeti.Algebra.Homology.BalancedTor.Commutative

/-!
# Tor independence of the transversal fibre

Along a morphism of transversal prisms with a Frobenius preimage
`e` of the source generator, the sequence `p,e` is weakly regular on
both rings. This verifies the first Tor calculation for the common
fibre test. No flatness of the morphism is required.
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory DerivedCategory.TStructure RingTheory.Sequence Ideal
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : A →+* B) (rs : List A) (hx : IsWeaklyRegular A rs) (hy : IsWeaklyRegular B (rs.map f))

include hx hy in
/-- Forget completion in the regular sequence calculation by taking
the ideal of completion to be zero. -/
theorem isGE_extend_regular :
    ((transport (derivedExtendScalars f)).obj (.of A (A ⧸ Ideal.ofList rs))).IsGE 0 := by
  let hI : (⊥ : Ideal B).FG := Submodule.fg_bot
  let X := (transport (derivedExtendScalars f)).obj (.of A (A ⧸ Ideal.ofList rs))
  have := (isIso_derivedCompletionUnit_app_iff _ hI X).mpr (derivedComplete_bot X)
  exact t.isGE_of_iso ((completedRegularQuotientIso f hI (by simp) rs hx hy).symm ≪≫
    (asIso ((derivedCompletionUnit _ hI).app X)).symm) 0

include hx hy in
theorem tor_regular (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (viaRing f)).obj
      (viaRing (Ideal.Quotient.mk (Ideal.ofList rs)))) := by
  let I := Ideal.ofList rs
  let l : (A ⧸ I) ≃ₗ[A] viaRing (Ideal.Quotient.mk I) :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro a x
        change a • x = Ideal.Quotient.mk I a * x
        rw [Algebra.smul_def]
        rfl }
  have : ((derivedExtendScalars f).obj ((singleFunctor _ 0).obj
      (ModuleCat.of A (A ⧸ I)))).IsGE 0 := isGE_extend_regular f rs hx hy
  have h := (isZero_homology_derivedExtendScalars_single_iff f (.of A (A ⧸ I)) n).mp
    (isZero_of_isGE _ 0 _ (by omega))
  exact h.of_iso ((((Tor (ModuleCat.{u} A) n).obj (viaRing f)).mapIso l.toModuleIso.symm) ≪≫
    ((torSwapIso A n).app _).app _)

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism.Orientation

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} (d : P.Orientation) (ht : P.IsTransversal)
  {e : A} (he : DeltaRing.frobenius p A e = d.gen)

include ht he in
theorem weaklyRegular_preimage : IsWeaklyRegular A [(p : A), e] := by
  have hp : IsSMulRegular (QuotSMulTop d.gen A) (p : A) := by
    apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
    rintro x ⟨y, _, hy⟩
    obtain ⟨z, hz⟩ := d.dvd_of_transversal ht x ⟨y, hy.symm⟩
    exact ⟨z, Submodule.mem_top, hz.symm⟩
  refine (isWeaklyRegular_cons_iff _ _ _).mpr ⟨ht.isLeftRegular_natCast,
    (isWeaklyRegular_cons_iff _ _ _).mpr ⟨?_, by simp⟩⟩
  have hd := regular_mod_of_regular_mod (X := A)
    (show IsSMulRegular A d.gen from d.isRegular.left) hp
  apply (IsSMulRegular.pow_iff (Fact.out : p.Prime).pos).mp
  obtain ⟨b, hb⟩ := (DeltaRing.isFrobeniusLift_frobenius p A).dvd_sub_pow e
  rw [he] at hb
  have h (x : QuotSMulTop (p : A) A) : d.gen • x = e ^ p • x := by
    rw [← sub_eq_zero, ← sub_smul, hb, mul_smul]
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ (b • x)
    rw [← hy, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, Submodule.mem_top, rfl⟩
  intro x y hxy
  apply hd
  exact (h x).trans (hxy.trans (h y).symm)

end TauCeti.Prism.Orientation

namespace TauCeti.Prism.Hom

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (f : Hom P Q) (d : P.Orientation) (hP : P.IsTransversal) (hQ : Q.IsTransversal)
  {e : A} (he : DeltaRing.frobenius p A e = d.gen)

include hP hQ he in
theorem tor_preimage (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (viaRing f.toRingHom)).obj
      (viaRing (Ideal.Quotient.mk (span {(p : A)} ⊔ span {e})))) := by
  have hy : IsWeaklyRegular B ([(p : A), e].map f.toRingHom) := by
    simp only [List.map_cons, List.map_nil, map_natCast]
    exact (d.map f).weaklyRegular_preimage hQ
      (show DeltaRing.frobenius p B (f e) = (d.map f).gen from
        (f.map_frobenius e).symm.trans (congrArg f he))
  have h := tor_regular f.toRingHom _ (d.weaklyRegular_preimage hP he) hy n hn
  have heq : Ideal.ofList [(p : A), e] = span {(p : A)} ⊔ span {e} := by simp
  rwa [heq] at h

end TauCeti.Prism.Hom
