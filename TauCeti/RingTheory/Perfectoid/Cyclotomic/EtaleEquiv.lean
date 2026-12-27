/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleComparison
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.SpanEquiv

/-!
# The étale comparison isomorphism after inverting μ

Both scalar extensions are identified with their images in the common Witt module.
The comparison is the unique isomorphism respecting these embeddings.
-/

public section

noncomputable section

open Module ModuleCat

universe u

namespace TauCeti.Perfectoid

open BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]

include hf in
omit [CharP S p] [PerfectRing S p] [IsAlgClosed k] in
theorem muWittMap_injective : Function.Injective (muWittMap p f hε) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (mu p ε))]
  refine fun x y ↦ ⟨fun h ↦ congrArg _ h, fun h ↦ ?_⟩
  have hi : Function.Injective ((muWittMap p f hε).comp
      (algebraMap (WittVector p S) (Localization.Away (mu p ε)))) := by
    rw [muWittMap_comp]
    exact WittVector.map_injective f hf
  exact congrArg _ (hi h)

/-- The original μ-localization, viewed in the common specialization. -/
def muOriginalSpanEquiv :
    let j := xiTildeWittMap p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    letI := Module.compHom ((ModuleCat.extendScalars c).obj M.carrier) (muWittMap p f hε)
    ((ModuleCat.extendScalars (algebraMap (WittVector p S) (Localization.Away (mu p ε)))).obj
      M.carrier) ≃ₗ[Localization.Away (mu p ε)]
      Submodule.span (Localization.Away (mu p ε)) (Set.range (ExtendScalars.oneTmul c M.carrier)) := by
  intro j c
  let b := Module.Free.chooseBasis (WittVector p S) M.carrier
  refine ExtendScalars.spanRangeEquiv _ _ (muWittMap_injective f hf hε)
    ((xiTildeWittMap_comp p f hε).trans (muWittMap_comp p f hε).symm) _ b ?_
  have he : ExtendScalars.oneTmul c M.carrier ∘ b = ExtendScalars.basis c b :=
    funext fun i ↦ (ExtendScalars.basis_apply c b i).symm
  rw [he]
  exact (ExtendScalars.basis c b).linearIndependent

/-- The integral realization after μ-localization, viewed in the same specialization. -/
def muEtaleSpanEquiv :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    letI := Module.compHom ((ModuleCat.extendScalars c).obj M.carrier) (muWittMap p f hε)
    ((ModuleCat.extendScalars.{0,u,u} ((algebraMap (WittVector p S)
        (Localization.Away (mu p ε))).comp (padicConstants p S))).obj
      ((etaleRealization j hj).obj M)) ≃ₗ[Localization.Away (mu p ε)]
      Submodule.span (Localization.Away (mu p ε)) (Set.range (etaleRealizationι j hj M)) := by
  intro j hj _
  let t := Module.Free.chooseBasis ℤ_[p] ((etaleRealization j hj).obj M)
  refine ExtendScalars.spanRangeEquiv _ _ (muWittMap_injective f hf hε)
    (ringHom_eq_padicConstants _).symm (etaleRealizationι j hj M) t ?_
  have he : etaleRealizationι j hj M ∘ t = etaleRealizationBasis M j hj t :=
    funext fun i ↦ (etaleRealizationBasis_apply M j hj t i).symm
  rw [he]
  exact (etaleRealizationBasis M j hj t).linearIndependent

/-- The μ-inverted comparison from the original BKF module to the étale realization. -/
def muEtaleEquiv :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    ((ModuleCat.extendScalars a).obj M.carrier) ≃ₗ[Localization.Away (mu p ε)]
      ((ModuleCat.extendScalars.{0,u,u} (a.comp (padicConstants p S))).obj
        ((etaleRealization j hj).obj M)) :=
  (muOriginalSpanEquiv f hf hε M).trans
    ((LinearEquiv.ofEq _ _ (span_muWittMap_eq_span_etaleRealization f hf v hv hε M)).trans
      (muEtaleSpanEquiv f hf hε M).symm)

include hv in
/-- The μ-inverted comparison preserves the images in the common Witt module. -/
theorem muEtaleEquiv_commutes (x : (ModuleCat.extendScalars
    (algebraMap (WittVector p S) (Localization.Away (mu p ε)))).obj M.carrier) :
    (muEtaleSpanEquiv f hf hε M (muEtaleEquiv f hf v hv hε M x)).val =
      (muOriginalSpanEquiv f hf hε M x).val := by
  rw [muEtaleEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

include hv in
/-- A linear map with the same image on each element must be the comparison. -/
theorem muEtaleEquiv_unique :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    ∀ e : ((ModuleCat.extendScalars a).obj M.carrier) →ₗ[Localization.Away (mu p ε)]
      ((ModuleCat.extendScalars.{0,u,u} (a.comp (padicConstants p S))).obj
        ((etaleRealization j hj).obj M)),
    (∀ x, (muEtaleSpanEquiv f hf hε M (e x)).val = (muOriginalSpanEquiv f hf hε M x).val) →
      e = (muEtaleEquiv f hf v hv hε M).toLinearMap := by
  intro j hj a e he
  apply LinearMap.ext
  intro x
  apply (muEtaleSpanEquiv f hf hε M).injective
  exact Subtype.ext ((he x).trans (muEtaleEquiv_commutes f hf v hv hε M x).symm)

@[simp]
theorem muOriginalSpanEquiv_oneTmul (x : M.carrier) :
    let j := xiTildeWittMap p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    (muOriginalSpanEquiv f hf hε M (ExtendScalars.oneTmul a M.carrier x)).val =
      ExtendScalars.oneTmul c M.carrier x := by
  simp only [muOriginalSpanEquiv, ExtendScalars.spanRangeEquiv_oneTmul]

@[simp]
theorem muEtaleSpanEquiv_oneTmul :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    ∀ x, (muEtaleSpanEquiv f hf hε M (ExtendScalars.oneTmul
      (a.comp (padicConstants p S)) ((etaleRealization j hj).obj M) x)).val =
      etaleRealizationι j hj M x := by
  intro j hj a x
  unfold muEtaleSpanEquiv
  erw [ExtendScalars.spanRangeEquiv_oneTmul]

end TauCeti.Perfectoid
