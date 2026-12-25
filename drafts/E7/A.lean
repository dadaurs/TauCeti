module

public import TauCeti.AlgebraicGeometry.Cohomology.Excision.Basic
public import TauCeti.Topology.Sheaves.Cech.AlgComplex
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated.AffineIntersection
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.Algebra.Category.ModuleCat.Kernels
import TauCeti.Topology.Sheaves.Leray.Opens
import TauCeti.CategoryTheory.Thin
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti TauCeti.Topology TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {T Y : Scheme.{u}} (g : T ⟶ Y) (P : Y.Modules) {V : Y.Opens} {S B : Type*} [CommRing B]
  [Algebra Γ(Y, V) B] {W : S → T.Opens} (hW : ∀ s, W s ≤ g ⁻¹ᵁ V) (ρ : ∀ s, B →+* Γ(T, W s))
  (hρ : ∀ s a, ρ s (algebraMap _ B a) = g.appLE V (W s) (hW s) a)

private def tensorSections :
    Γ(P, V) ⊗[Γ(Y, V)] B →+ ∀ s, Γ((Modules.pullback g).obj P, W s) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk'
      (fun b s ↦ ρ s b • g.pullbackSectionsLE P V (W s) (hW s) m)
      fun b b' ↦ funext fun s ↦ by rw [map_add, add_smul, Pi.add_apply])
      fun m m' ↦ AddMonoidHom.ext fun b ↦ funext fun s ↦ by
        rw [add_apply, Pi.add_apply]
        exact (congrArg _ (map_add _ m m')).trans (smul_add _ _ _))
    fun a m b ↦ funext fun s ↦ by
      have h : ρ s b • g.pullbackSectionsLE P V (W s) (hW s) (a • m) =
          ρ s (a • b) • g.pullbackSectionsLE P V (W s) (hW s) m := by
        rw [map_smulₛₗ, smul_smul, mul_comm, Algebra.smul_def, map_mul, hρ]
      exact h

private theorem tensorSections_tmul (m : Γ(P, V)) (b : B) (s : S) :
    g.tensorSections P hW ρ hρ (m ⊗ₜ b) s = ρ s b • g.pullbackSectionsLE P V (W s) (hW s) m :=
  rfl

private theorem tensorSections_bijective [P.IsQuasicoherent] [Finite S] (hV : IsAffineOpen V)
    (hWa : ∀ s, IsAffineOpen (W s)) (hb : Function.Bijective (RingHom.pi ρ)) :
    Function.Bijective (g.tensorSections P hW ρ hρ) := by
  classical
  have := Fintype.ofFinite S
  let := fun s : S ↦ (g.appLE V (W s) (hW s)).hom.toAlgebra
  let := fun s : S ↦ Module.compHom Γ((Modules.pullback g).obj P, W s)
    (g.appLE V (W s) (hW s)).hom
  have : ∀ s, IsScalarTower Γ(Y, V) Γ(T, W s) Γ((Modules.pullback g).obj P, W s) := fun s ↦
    IsScalarTower.of_compHom _ _ _
  let e (s) := (TensorProduct.comm Γ(Y, V) Γ(P, V) Γ(T, W s)).toAddEquiv.trans
    (g.isBaseChange_pullbackSectionsLE_appLE P hV (hWa s) (hW s)).equiv.toAddEquiv
  let b : B ≃ₐ[Γ(Y, V)] ∀ s, Γ(T, W s) :=
    AlgEquiv.ofBijective { RingHom.pi ρ with commutes' := fun a ↦ funext fun s ↦ hρ s a } hb
  let E := ((TensorProduct.congr (.refl _ Γ(P, V)) b.toLinearEquiv).trans
    (TensorProduct.piRight Γ(Y, V) Γ(Y, V) Γ(P, V) fun s ↦ Γ(T, W s))).toAddEquiv.trans
      (AddEquiv.piCongrRight e)
  have hE : g.tensorSections P hW ρ hρ = E.toAddMonoidHom := by
    refine AddMonoidHom.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a =>
      refine funext fun s ↦ Eq.trans ?_ (IsBaseChange.equiv_tmul
        (g.isBaseChange_pullbackSectionsLE_appLE P hV (hWa s) (hW s)) (ρ s a) m).symm
      rw [LinearMap.coe_toLinearMapOfCompHom, tensorSections_tmul]
  rw [hE]
  exact E.bijective

variable {E X : Scheme.{u}} (e : E ⟶ X) (f : X ⟶ Y) {W : S → X.Opens} (hW : ∀ s, W s ≤ f ⁻¹ᵁ V)
  (ρ : ∀ s, B →+* Γ(X, W s)) (hρ : ∀ s a, ρ s (algebraMap _ B a) = f.appLE V (W s) (hW s) a)

private theorem pullbackSections_tensorSections {C : Type*} [CommRing C] [Algebra Γ(Y, V) C]
    (hW' : ∀ s, e ⁻¹ᵁ W s ≤ (e ≫ f) ⁻¹ᵁ V) (ρ' : ∀ s, C →+* Γ(E, e ⁻¹ᵁ W s))
    (hρ' : ∀ s a, ρ' s (algebraMap _ C a) = (e ≫ f).appLE V _ (hW' s) a)
    (ε : B →ₗ[Γ(Y, V)] C) (hε : ∀ s b, ρ' s (ε b) = e.app (W s) (ρ s b))
    (t : Γ(P, V) ⊗[Γ(Y, V)] B) (s : S) :
    ((Modules.pullbackComp e f).hom.app P).app (e ⁻¹ᵁ W s)
        (e.pullbackSections _ (W s) (f.tensorSections P hW ρ hρ t s)) =
      (e ≫ f).tensorSections P hW' ρ' hρ' (ε.lTensor Γ(P, V) t) s := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul m b =>
    rw [LinearMap.lTensor_tmul, tensorSections_tmul, tensorSections_tmul, map_smulₛₗ,
      Modules.Hom.app_smul, hε, ← pullbackSectionsLE_self,
      f.pullbackSectionsLE_comp_hom]

private theorem mem_range_lTensor_subtype_iff [IsAffineHom e] [P.IsQuasicoherent]
    (hV : IsAffineOpen V) [Module.Flat Γ(Y, V) Γ(P, V)] [Finite S] (hWa : ∀ s, IsAffineOpen (W s))
    {J : Submodule Γ(Y, V) B} (hJ : ∀ b, b ∈ J ↔ ∀ s, e.app (W s) (ρ s b) = 0)
    (t : Γ(P, V) ⊗[Γ(Y, V)] B) :
    t ∈ LinearMap.range (J.subtype.lTensor Γ(P, V)) ↔
      ∀ s, e.pullbackSections _ (W s) (f.tensorSections P hW ρ hρ t s) = 0 := by
  have hW' (s) : e ⁻¹ᵁ W s ≤ (e ≫ f) ⁻¹ᵁ V := e.preimage_mono (hW s)
  let := fun s ↦ ((e ≫ f).appLE V (e ⁻¹ᵁ W s) (hW' s)).hom.toAlgebra
  let ε : B →ₐ[Γ(Y, V)] ∀ s, Γ(E, e ⁻¹ᵁ W s) :=
    { RingHom.pi fun s ↦ (e.app (W s)).hom.comp (ρ s) with
      commutes' := fun a ↦ funext fun s ↦ by
        have h : f.appLE V (W s) (hW s) ≫ e.app (W s) = (e ≫ f).appLE V _ (hW' s) := by
          rw [← e.appLE_eq_app, appLE_comp_appLE]
        exact (congrArg (e.app (W s)) (hρ s a)).trans (congr($h a)) }
  have hεJ : J = LinearMap.ker ε.toLinearMap :=
    Submodule.ext fun b ↦ (hJ b).trans funext_iff.symm
  have hΦ := (e ≫ f).tensorSections_bijective P hW' (fun s ↦ Pi.evalRingHom _ s)
    (fun _ _ ↦ rfl) hV (fun s ↦ (hWa s).preimage e) Function.bijective_id
  have h := pullbackSections_tensorSections P e f hW ρ hρ hW' (fun s ↦ Pi.evalRingHom _ s)
    (fun _ _ ↦ rfl) ε.toLinearMap (fun _ _ ↦ rfl) t
  rw [hεJ]
  refine (Module.Flat.lTensor_exact _ (LinearMap.exact_subtype_ker_map _) t).symm.trans ?_
  rw [← hΦ.injective.eq_iff, map_zero, funext_iff]
  refine forall_congr' fun s ↦ ?_
  rw [← h]
  exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).injective

section Cech

variable {ι : Type u} {U : ι → X.Opens} (hU : ∀ j, U j ≤ f ⁻¹ᵁ V)

private def cechSections (m : ℕ) : Γ(P, V) ⊗[Γ(Y, V)] CechCochain (f.app V).hom U hU m →+
    ∀ σ : Fin (m + 1) → ι, Γ((Modules.pullback f).obj P, ⨅ k, U (σ k)) :=
  f.tensorSections P (fun σ ↦ (iInf_le (fun k ↦ U (σ k)) 0).trans (hU _))
    (fun σ ↦ (Pi.evalRingHom _ σ).comp (CechCochain.equivPi (f.app V).hom U hU m).toRingHom)
    fun σ a ↦ CechCochain.equivPi_algebraMap _ _ hU m a σ

private theorem cechSections_tmul (m : ℕ) (s : Γ(P, V)) (x : CechCochain (f.app V).hom U hU m)
    (σ : Fin (m + 1) → ι) : f.cechSections P hU m (s ⊗ₜ x) σ =
      (CechCochain.equivPi _ U hU m x σ : Γ(X, ⨅ k, U (σ k))) • f.pullbackSectionsLE P V _
        ((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _)) s :=
  tensorSections_tmul ..

private theorem cechSections_d (m : ℕ)
    (t : Γ(P, V) ⊗[Γ(Y, V)] CechCochain (f.app V).hom U hU m) :
    f.cechSections P hU (m + 1) ((CechCochain.d _ U hU m).lTensor Γ(P, V) t) =
      cechDifferential ((Modules.pullback f).obj P).presheaf U m (f.cechSections P hU m t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    funext τ
    rw [LinearMap.lTensor_tmul, cechSections_tmul, CechCochain.equivPi_d_apply,
      cechDifferential_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cechSections_tmul, Modules.map_smul]
    exact (smul_assoc _ _ _).trans (congrArg _ (congrArg _
      (f.presheaf_map_pullbackSectionsLE P V _ _ (homOfLE _) s).symm))

private theorem cechSections_algebraMap (t : Γ(P, V) ⊗[Γ(Y, V)] Γ(Y, V)) (σ : Fin 1 → ι) :
    f.cechSections P hU 0 ((Algebra.linearMap Γ(Y, V)
        (CechCochain (f.app V).hom U hU 0)).lTensor Γ(P, V) t) σ =
      f.pullbackSectionsLE P V _ ((iInf_le (fun k ↦ U (σ k)) 0).trans (hU _))
        (TensorProduct.rid _ _ t) := by
  obtain ⟨s, rfl⟩ := (TensorProduct.rid Γ(Y, V) Γ(P, V)).symm.surjective t
  rw [LinearEquiv.apply_symm_apply, TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
    cechSections_tmul, Algebra.linearMap_apply, map_one, map_one, Pi.one_apply, one_smul]

end Cech

private theorem mem_range_lTensor_subtype_ker_iff {Z : Scheme.{u}} (i : Z ⟶ Y) [IsAffineHom i]
    [P.IsQuasicoherent] (hV : IsAffineOpen V) [Module.Flat Γ(Y, V) Γ(P, V)]
    {I : Submodule Γ(Y, V) Γ(Y, V)} (hI : ∀ a, a ∈ I ↔ i.app V a = 0)
    (t : Γ(P, V) ⊗[Γ(Y, V)] Γ(Y, V)) :
    t ∈ LinearMap.range (I.subtype.lTensor Γ(P, V)) ↔
      i.pullbackSections P V (TensorProduct.rid _ _ t) = 0 := by
  let := (i.app V).hom.toAlgebra
  have hΦ := i.tensorSections_bijective P (S := Unit) (W := fun _ ↦ i ⁻¹ᵁ V) (fun _ ↦ le_rfl)
    (fun _ ↦ RingHom.id Γ(Z, i ⁻¹ᵁ V)) (fun _ _ ↦ congr($(i.appLE_eq_app) _).symm) hV
    (fun _ ↦ hV.preimage i) (Equiv.funUnique Unit _).symm.bijective
  have hεI : I = LinearMap.ker (Algebra.linearMap Γ(Y, V) Γ(Z, i ⁻¹ᵁ V)) :=
    Submodule.ext hI
  obtain ⟨s, rfl⟩ := (TensorProduct.rid Γ(Y, V) Γ(P, V)).symm.surjective t
  rw [hεI]
  refine (Module.Flat.lTensor_exact _ (LinearMap.exact_subtype_ker_map _) _).symm.trans ?_
  rw [← hΦ.injective.eq_iff, map_zero, funext_iff, Unique.forall_iff, LinearEquiv.apply_symm_apply,
    TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, tensorSections_tmul,
    pullbackSectionsLE_self, Algebra.linearMap_apply, map_one, map_one, one_smul, Pi.zero_apply]

end AlgebraicGeometry.Scheme.Hom
