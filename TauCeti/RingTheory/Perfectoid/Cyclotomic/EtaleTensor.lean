/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleTensor
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Bilinear
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.EtaleEquiv

/-!
# Tensor compatibility of the μ-localized étale comparison

Both sides of the tensor square have the same image in the common Witt
specialization. On invariant vectors this follows from the integral tensor
comparison, which computes their product using extension of scalars.
-/

public section

noncomputable section

open CategoryTheory ModuleCat ModuleCat.ExtendScalars
open scoped ChangeOfRings MonoidalCategory TensorProduct

universe u

namespace TauCeti

instance BKFModule.free_tensorObj {A L : Type u} [CommRing A] [CommRing L] [Algebra A L]
    {φ : A →+* A} {ϖ : A} (M N : BKFModule φ L ϖ)
    [Module.Free A M.carrier] [Module.Free A N.carrier] :
    Module.Free A (M ⊗ N).carrier :=
  inferInstanceAs (Module.Free A (M.carrier ⊗[A] N.carrier))

namespace Perfectoid

open BKFModule TauCeti.WittVector

private def spanMap {D W P V : Type*} [CommRing D] [CommRing W] [AddCommGroup P] [Module D P]
    [AddCommGroup V] [Module W V] (j : D →+* W) :
    letI := Module.compHom V j
    ∀ {S : Submodule D V}, (P ≃ₗ[D] S) → P →ₛₗ[j] V := by
  let := Module.compHom V j
  intro S e
  exact
    { toFun x := (e x).val
      map_add' x y := by rw [map_add]; rfl
      map_smul' r x := by rw [map_smul]; rfl }

variable {p : ℕ} [Fact p.Prime] {S k : Type u} [CommRing S] [CharP S p] [PerfectRing S p]
  [Field k] [CharP k p] [IsAlgClosed k] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  (f : S →+* k) (hf : Function.Injective f) (v : Valuation k Γ)
  (hv : ∀ z, z ∈ Set.range f ↔ v z ≤ 1) {ε : S} (hε : f ε ≠ 1)
  (M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
    (p : WittVector p S)) [Module.Free (WittVector p S) M.carrier]
  [Module.Free (WittVector p S) N.carrier]

include hf in
/-- The inclusion of the localized original module into its Witt specialization is multiplicative. -/
theorem muOriginalSpanEquiv_tensor :
    let j := xiTildeWittMap p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    ∀ (x : (extendScalars a).obj M.carrier) (y : (extendScalars a).obj N.carrier),
      (muOriginalSpanEquiv f hf hε (M ⊗ N) (bilinear a (X := M.carrier) (Y := N.carrier)
        (Z := (M ⊗ N).carrier) LinearMap.id x y)).val =
      Functor.LaxMonoidal.μ (extendScalars c) M.carrier N.carrier
        ((muOriginalSpanEquiv f hf hε M x).val ⊗ₜ[WittVector p k]
          (muOriginalSpanEquiv f hf hε N y).val) := by
  intro j c a x y
  refine map_bilinear a (X := M.carrier) (Y := N.carrier) (Z := (M ⊗ N).carrier)
    LinearMap.id (muWittMap p f hε)
    (TensorProduct.curry (Functor.LaxMonoidal.μ (extendScalars c) M.carrier N.carrier).hom)
    (spanMap _ (muOriginalSpanEquiv f hf hε M))
    (spanMap _ (muOriginalSpanEquiv f hf hε N))
    (spanMap _ (muOriginalSpanEquiv f hf hε (M ⊗ N))) ?_ x y
  intro m n
  simp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, TensorProduct.curry_apply]
  erw [muOriginalSpanEquiv_oneTmul, muOriginalSpanEquiv_oneTmul, muOriginalSpanEquiv_oneTmul]
  have h := extendScalars_μ_tmul c M.carrier N.carrier 1 1 m n
  rw [one_mul] at h
  erw [oneTmul_apply, oneTmul_apply, oneTmul_apply]
  exact h.symm

include hf in
/-- The inclusion from the localized étale realization uses the tensor product of fixed vectors. -/
theorem muEtaleSpanEquiv_tensor :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let c := j.comp (algebraMap (WittVector p S) (Localization.Away (xiTilde p ε)))
    let a := (algebraMap (WittVector p S) (Localization.Away (mu p ε))).comp (padicConstants p S)
    let T := etaleRealization j hj
    ∀ (x : (extendScalars a).obj (T.obj M)) (y : (extendScalars a).obj (T.obj N)),
      (muEtaleSpanEquiv f hf hε (M ⊗ N)
        (bilinear a (X := T.obj M) (Y := T.obj N) (Z := T.obj (M ⊗ N))
          (etaleRealizationTensorIso j hj M N).hom.hom x y)).val =
      Functor.LaxMonoidal.μ (extendScalars c) M.carrier N.carrier
        ((muEtaleSpanEquiv f hf hε M x).val ⊗ₜ[WittVector p k]
          (muEtaleSpanEquiv f hf hε N y).val) := by
  intro j hj c a T x y
  refine map_bilinear a (X := T.obj M) (Y := T.obj N) (Z := T.obj (M ⊗ N))
    (etaleRealizationTensorIso j hj M N).hom.hom (muWittMap p f hε)
    (TensorProduct.curry (Functor.LaxMonoidal.μ (extendScalars c) M.carrier N.carrier).hom)
    (spanMap _ (muEtaleSpanEquiv f hf hε M))
    (spanMap _ (muEtaleSpanEquiv f hf hε N))
    (spanMap _ (muEtaleSpanEquiv f hf hε (M ⊗ N))) ?_ x y
  intro m n
  simp only [spanMap, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.curry_apply]
  erw [muEtaleSpanEquiv_oneTmul, muEtaleSpanEquiv_oneTmul, muEtaleSpanEquiv_oneTmul]
  exact fixedVectorsι_etaleRealizationTensorIso_hom j hj M N m n

/-- The μ-localized comparison intertwines tensor products on the original and
étale modules, via the canonical integral tensor comparison on fixed vectors. -/
theorem muEtaleEquiv_tensor :
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    let a := algebraMap (WittVector p S) (Localization.Away (mu p ε))
    let T := etaleRealization j hj
    ∀ (x : (extendScalars a).obj M.carrier) (y : (extendScalars a).obj N.carrier),
      muEtaleEquiv f hf v hv hε (M ⊗ N)
        (bilinear a (X := M.carrier) (Y := N.carrier) (Z := (M ⊗ N).carrier) LinearMap.id x y) =
      bilinear (a.comp (padicConstants p S)) (X := T.obj M) (Y := T.obj N) (Z := T.obj (M ⊗ N))
        (etaleRealizationTensorIso j hj M N).hom.hom
        (muEtaleEquiv f hf v hv hε M x) (muEtaleEquiv f hf v hv hε N y) := by
  intro j hj a T x y
  apply (muEtaleSpanEquiv f hf hε (M ⊗ N)).injective
  apply Subtype.ext
  erw [muEtaleEquiv_commutes, muOriginalSpanEquiv_tensor, muEtaleSpanEquiv_tensor,
    muEtaleEquiv_commutes, muEtaleEquiv_commutes]

end Perfectoid
end TauCeti
