/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransversalFibre
public import TauCeti.RingTheory.Prismatic.NygaardTorChange
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.ExtendScalarsComp
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic
import TauCeti.Algebra.Homology.BalancedTor.Commutative

/-!
# The two Tor calculations for a square of transversal prisms

The target ring has discrete derived reduction by regularity of
the pair of generators. For the other tensor, factor the reduction
through the residue of the base prism and use flatness there.
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory DerivedCategory.TStructure RingTheory.Sequence Ideal

universe w w' v u

namespace TauCeti.Prismatic.Nygaard

variable {R A K C : Type u} [CommRing R] [CommRing A] [CommRing K] [CommRing C]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{v} (ModuleCat.{u} C)]

omit [HasDerivedCategory (ModuleCat A)] in
theorem isGE_viaRing_of_tor (q : R →+* C) (X : ModuleCat.{u} R)
    (ht : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} R) n).obj X).obj (viaRing q))) :
    ((derivedExtendScalars q).obj ((singleFunctor _ 0).obj X)).IsGE 0 := by
  refine (isGE_iff _ _).mpr fun m hm ↦ ?_
  let n := (-m).toNat
  have hn : 0 < n := by omega
  rw [show m = -(n : ℤ) by omega]
  exact (isZero_homology_derivedExtendScalars_single_iff q X n).mpr (ht n hn)

/-- The second map need only be flat over the intermediate ring. -/
theorem isGE_reduction_of_flat_factor (i : R →+* A) (q : A →+* C)
    (r : R →+* K) (l : K →+* C) (h : q.comp i = l.comp r)
    (X : ModuleCat.{u} R)
    (ht : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} R) n).obj X).obj (viaRing r)))
    (hf : Module.Flat K (viaRing l)) :
    ((derivedExtendScalars q).obj ((transport (derivedExtendScalars i)).obj X)).IsGE 0 := by
  suffices ((derivedExtendScalars (q.comp i)).obj ((singleFunctor _ 0).obj X)).IsGE 0 from
    t.isGE_of_iso ((derivedExtendScalarsComp i q).app ((singleFunctor _ 0).obj X)) 0
  apply isGE_viaRing_of_tor
  intro n hn
  have he := ModuleCat.restrictScalarsComp'App r l (q.comp i) h (.of C C)
  refine IsZero.of_iso ?_ (((Tor (ModuleCat.{u} R) n).obj X).mapIso he ≪≫
    ((torSwapIso R n).app _).app _)
  apply (isZero_torChange_iff r X (viaRing l) ht n).mpr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ModuleCat.isZero_Tor_succ_of_flat _ _ m

end TauCeti.Prismatic.Nygaard

namespace TauCeti.Prism

open Prismatic.Nygaard

variable {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
  [DeltaRing p A] [DeltaRing p B] {P : Prism p A} {Q : Prism p B}
  (f : Hom P Q) (d : P.Orientation) (hP : P.IsTransversal) (hQ : Q.IsTransversal)

include hP in
theorem Orientation.weaklyRegular_gen_natCast : IsWeaklyRegular A [d.gen, (p : A)] := by
  refine (isWeaklyRegular_cons_iff _ _ _).mpr ⟨d.isRegular.left,
    (isWeaklyRegular_cons_iff _ _ _).mpr ⟨?_, by simp⟩⟩
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr
  rintro x ⟨y, _, hy⟩
  obtain ⟨z, hz⟩ := d.dvd_of_transversal hP x ⟨y, hy.symm⟩
  exact ⟨z, Submodule.mem_top, hz.symm⟩

include d hP hQ in
theorem Hom.tor_reduction (n : ℕ) (hn : 0 < n) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj (viaRing f.toRingHom)).obj
      (viaRing (Ideal.Quotient.mk (span {(p : A)} ⊔ P.ideal)))) := by
  have hy : IsWeaklyRegular B ([d.gen, (p : A)].map f.toRingHom) := by
    simp only [List.map_cons, List.map_nil, map_natCast]
    exact (d.map f).weaklyRegular_gen_natCast hQ
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  let := HasDerivedCategory.standard (ModuleCat.{u} B)
  have h := tor_regular f.toRingHom _ (d.weaklyRegular_gen_natCast hP) hy n hn
  have he : Ideal.ofList [d.gen, (p : A)] = span {(p : A)} ⊔ P.ideal := by
    rw [d.ideal_eq, sup_comm]
    simp
  rwa [he] at h

end TauCeti.Prism
