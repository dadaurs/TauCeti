/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleEquiv

/-!
# Naturality of the μ-inverted comparison

The original map and the realized map agree after transporting by the comparison.
This follows by evaluating both in the common Witt module.
-/

public section

noncomputable section

open CategoryTheory ModuleCat

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

private theorem map_span_equiv {R : Type*} {D B Y Z : Type u} [CommRing R] [CommRing D]
    [CommRing B] [AddCommGroup Y] [Module B Y] [AddCommGroup Z] [Module B Z]
    (a : R →+* D) (r : D →+* B) {M N : ModuleCat.{u} R}
    (u : M ⟶ N) (w : Y →ₗ[B] Z) :
    letI := Module.compHom Y r
    letI := Module.compHom Z r
    ∀ {P : Submodule D Y} {Q : Submodule D Z}
      (e : ((extendScalars a).obj M) ≃ₗ[D] P) (d : ((extendScalars a).obj N) ≃ₗ[D] Q),
    (∀ m, (d (ExtendScalars.oneTmul a N (u m))).val = w (e (ExtendScalars.oneTmul a M m)).val) →
    ∀ x, (d ((extendScalars a).map u x)).val = w (e x).val := by
  let := Module.compHom Y r
  let := Module.compHom Z r
  intro P Q e d h x
  have hx : x ∈ Submodule.span D (Set.range (ExtendScalars.oneTmul a M)) := by
    rw [ExtendScalars.span_range_oneTmul]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [ExtendScalars.map_oneTmul]
    exact h m
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, hx, hy]
  | smul d x _ hx =>
    rw [map_smul, map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, hx]
    exact (map_smul w (r d) _).symm

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  {M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)} [Module.Free (WittVector p S) M.carrier]
  [Module.Free (WittVector p S) N.carrier] (u : M ⟶ N)

include hf in
theorem muOriginalSpanEquiv_map :
    let j := xiTildeWittMap p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    ∀ x, (muOriginalSpanEquiv f hf hε N ((extendScalars a).map u.hom.hom x)).val =
      (extendScalars c).map u.hom.hom (muOriginalSpanEquiv f hf hε M x).val := by
  intro j c a
  refine map_span_equiv a (muWittMap p f hε) u.hom.hom
    ((extendScalars c).map u.hom.hom).hom (muOriginalSpanEquiv f hf hε M)
    (muOriginalSpanEquiv f hf hε N) ?_
  intro m
  erw [muOriginalSpanEquiv_oneTmul, muOriginalSpanEquiv_oneTmul]
  exact (ExtendScalars.map_oneTmul c u.hom.hom m).symm

include hf in
/-- Specialization alone suffices for compatibility on the étale side of the comparison. -/
theorem muEtaleSpanEquiv_map_fixedVectors :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := (algebraMap (WittVector p S) (Localization.Away (mu p ε))).comp (padicConstants p S)
    let T := FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants
    ∀ w : (etaleModule j hj).obj M ⟶ (etaleModule j hj).obj N, ∀ x,
      (muEtaleSpanEquiv f hf hε N ((extendScalars a).map (T.map w) x)).val =
        w.hom.f (muEtaleSpanEquiv f hf hε M x).val := by
  intro j hj a T w
  refine map_span_equiv a (muWittMap p f hε) (T.map w) w.hom.f.hom
    (muEtaleSpanEquiv f hf hε M) (muEtaleSpanEquiv f hf hε N) ?_
  intro m
  erw [muEtaleSpanEquiv_oneTmul, muEtaleSpanEquiv_oneTmul]
  exact FrobeniusModuleCat.fixedVectorsι_map (padicConstants p k) frobenius_padicConstants w m

/-- Every specialized intertwiner admits a μ-localized matrix whose entries recover
its Witt matrix and whose columns compute its action on the étale comparison. -/
theorem exists_muEtaleEquiv_sum {ι : Type*} [Fintype ι]
    (m : M.carrier) (d : Module.Basis ι (WittVector p S) N.carrier) :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let T := FrobeniusModuleCat.fixedVectors (padicConstants p k) frobenius_padicConstants
    ∀ w : (etaleModule j hj).obj M ⟶ (etaleModule j hj).obj N,
      ∃ z : ι → Localization.Away (mu p ε),
        (∀ i, muWittMap p f hε (z i) = (ExtendScalars.basis c d).repr
          (w.hom.f.hom (ExtendScalars.oneTmul c M.carrier m)) i) ∧
        (extendScalars (a.comp (padicConstants p S))).map (T.map w)
          (muEtaleEquiv f hf v hv hε M (ExtendScalars.oneTmul a M.carrier m)) =
        ∑ i, z i • muEtaleEquiv f hf v hv hε N (ExtendScalars.oneTmul a N.carrier (d i)) := by
  intro j hj c a T w
  let y := (extendScalars (a.comp (padicConstants p S))).map (T.map w)
    (muEtaleEquiv f hf v hv hε M (ExtendScalars.oneTmul a M.carrier m))
  let e := muEtaleEquiv f hf v hv hε N
  let z := fun i ↦ (ExtendScalars.basis a d).repr (e.symm y) i
  have hz : y = ∑ i, z i • e (ExtendScalars.oneTmul a N.carrier (d i)) := by
    have h := congrArg e ((ExtendScalars.basis a d).sum_repr (e.symm y))
    simp only [map_sum, map_smul, ExtendScalars.basis_apply] at h
    exact (e.apply_symm_apply y).symm.trans h.symm
  refine ⟨z, ?_, hz⟩
  have hy : (muEtaleSpanEquiv f hf hε N y).val =
      w.hom.f.hom (ExtendScalars.oneTmul c M.carrier m) := by
    unfold y
    erw [muEtaleSpanEquiv_map_fixedVectors f hf hε (M := M) (N := N) w,
      muEtaleEquiv_commutes, muOriginalSpanEquiv_oneTmul]
  let := Module.compHom ((extendScalars c).obj N.carrier) (muWittMap p f hε)
  have he : w.hom.f.hom (ExtendScalars.oneTmul c M.carrier m) =
      ∑ i, muWittMap p f hε (z i) • ExtendScalars.basis c d i := by
    rw [← hy, hz, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold e
    erw [map_smul, SetLike.val_smul, muEtaleEquiv_commutes, muOriginalSpanEquiv_oneTmul,
      ExtendScalars.basis_apply]
    rfl
  intro i
  rw [he]
  exact (congrFun ((ExtendScalars.basis c d).repr_sum_self (fun i ↦ muWittMap p f hε (z i))) i).symm

include hf in
theorem muEtaleSpanEquiv_map :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    let a := (algebraMap (WittVector p S) (Localization.Away (mu p ε))).comp (padicConstants p S)
    ∀ x, (muEtaleSpanEquiv f hf hε N ((extendScalars a).map ((etaleRealization j hj).map u) x)).val =
      (extendScalars c).map u.hom.hom (muEtaleSpanEquiv f hf hε M x).val := by
  intro j hj _ _ x
  have h := muEtaleSpanEquiv_map_fixedVectors f hf hε (M := M) (N := N)
    ((etaleModule j hj).map u) x
  erw [etaleModule_map_hom_f] at h
  exact h

/-- The μ-inverted comparison intertwines every morphism of finite free BKF modules. -/
theorem muEtaleEquiv_naturality :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    ∀ x, muEtaleEquiv f hf v hv hε N ((extendScalars a).map u.hom.hom x) =
      (extendScalars (a.comp (padicConstants p S))).map ((etaleRealization j hj).map u)
        (muEtaleEquiv f hf v hv hε M x) := by
  intro j hj a x
  apply (muEtaleSpanEquiv f hf hε N).injective
  apply Subtype.ext
  rw [muEtaleEquiv_commutes, muOriginalSpanEquiv_map]
  erw [muEtaleSpanEquiv_map, muEtaleEquiv_commutes]

end TauCeti.Perfectoid
