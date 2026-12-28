/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleDescent
public import TauCeti.Algebra.Category.BKFModule.EtaleBasis
public import TauCeti.RingTheory.Perfectoid.BDeRham.IntegralIntertwiner

/-!
# A period criterion for lifting BKF morphisms

After Witt specialization, a morphism lifts precisely when its matrix entries
admit μ-localized representatives integral at the zeroth de Rham period map.
-/

public section

open CategoryTheory ModuleCat Module
open Ideal (span)
open scoped BDeRham

universe u

namespace TauCeti.Perfectoid

open BKFModule

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {ε : PreTilt R p} (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
  (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] (f : PreTilt R p →+* k)
  (hf : Function.Injective f) (hne : f ε ≠ 1)
  {M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p (PreTilt R p))} [Module.Free (WittVector p (PreTilt R p)) N.carrier]

include hf hR in
/-- The Frobenius equation propagates integrality from the zeroth period to all
forward periods and hence to the original module. -/
theorem exists_etaleModule_map_iff_period {ι κ : Type*} [Finite ι] [Finite κ]
    (b : Basis ι (WittVector p (PreTilt R p)) M.carrier)
    (d : Basis κ (WittVector p (PreTilt R p)) N.carrier) :
    let j := xiTildeWittMap p f hne
    let hj := xiTildeWittMap_frobenius p f hne
    let c := j.comp (algebraMap _ (Localization.Away (xiTilde p ε)))
    ∀ w : (etaleModule j hj).obj M ⟶ (etaleModule j hj).obj N,
      (∃ a : M ⟶ N, (etaleModule j hj).map a = w) ↔
        ∀ i l, ∃ z, muWittMap p f hne z =
          (ExtendScalars.basis c d).repr (w.hom.f.hom (ExtendScalars.basis c b i)) l ∧
          muPeriodMap (ε.untilt_eq_one_of_isPrimitiveRoot hζ) hker 0 z ∈
            Set.range (algebraMap (BDeRhamPlus R p) (BDeRham R p)) := by
  intro j hj c w
  refine (exists_etaleModule_map_iff_repr j hj (xiTildeWittMap_injective p f hne hf) b d w).trans ?_
  let σ := WittVector.frobeniusEquiv p k
  let F := FrobeniusModuleCat.frobeniusEquiv (σ := σ) ((etaleModule j hj).obj M)
  let G := FrobeniusModuleCat.frobeniusEquiv (σ := σ) ((etaleModule j hj).obj N)
  have hw (x) : G (w.hom.f.hom x) = w.hom.f.hom (F x) := by
    exact (FrobeniusModuleCat.frobeniusEquiv_apply (σ := σ) ((etaleModule j hj).obj N) _).trans
      ((FrobeniusModuleCat.map_frobenius w x).symm.trans (congrArg w.hom.f.hom
        (FrobeniusModuleCat.frobeniusEquiv_apply (σ := σ) ((etaleModule j hj).obj M) x).symm))
  have hc : c = WittVector.map f := xiTildeWittMap_comp p f hne
  have he := intertwiner_mem_range_iff hker hR hζ f hf hne
    (ExtendScalars.basis c b) (ExtendScalars.basis c d) F G
    (etaleModule_basis_transition (ψ := σ) j hj M b).1
    (etaleModule_basis_transition (ψ := σ) j hj N d).2 w.hom.f.hom hw
  rw [← hc] at he
  exact he

end TauCeti.Perfectoid
