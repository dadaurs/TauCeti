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
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.LinearAlgebra.TensorProduct.Pi

public section

noncomputable section

open CategoryTheory Limits Opposite TauCeti TauCeti.Topology TensorProduct
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u


namespace Module.Flat

variable {A M L L' L'' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module.Flat A M] [AddCommGroup L] [Module A L] [AddCommGroup L'] [Module A L']
  [AddCommGroup L''] [Module A L'']

theorem exists_lTensor_eq_of_mem_range {d : L →ₗ[A] L'} {d' : L' →ₗ[A] L''}
    (hd : ∀ y, d' (d y) = 0) {J : Submodule A L} {J' : Submodule A L'}
    (h : ∀ x ∈ J', d' x = 0 → ∃ y ∈ J, d y = x) {t : M ⊗[A] L'}
    (ht : t ∈ LinearMap.range (J'.subtype.lTensor M)) (hdt : d'.lTensor M t = 0) :
    ∃ s ∈ LinearMap.range (J.subtype.lTensor M), d.lTensor M s = t := by
  let J₀ := J ⊓ J'.comap d
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : J₀ →ₗ[A] J', J'.subtype.comp d₀ = d.comp J₀.subtype :=
    ⟨(d.comp J₀.subtype).codRestrict J' fun y ↦ y.2.2, LinearMap.subtype_comp_codRestrict ..⟩
  have hd₀' (y : J₀) : (d₀ y : L') = d y := LinearMap.congr_fun hd₀ y
  have hex : Function.Exact d₀ (d'.comp J'.subtype) := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := h x x.2 hx
      exact ⟨⟨y, hy, by simp [hyx]⟩, Subtype.ext ((hd₀' _).trans hyx)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg d' (hd₀' y)).trans (hd y)
  obtain ⟨t, rfl⟩ := ht
  rw [← LinearMap.lTensor_comp_apply] at hdt
  obtain ⟨s, rfl⟩ := (lTensor_exact M hex t).1 hdt
  refine ⟨J₀.subtype.lTensor M s, ⟨(Submodule.inclusion inf_le_left).lTensor M s, ?_⟩, ?_⟩
  · rw [← LinearMap.lTensor_comp_apply, Submodule.subtype_comp_inclusion]
  · rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hd₀]

end Module.Flat
namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {P M N L : X.Modules} {a : P ⟶ M} {b : P ⟶ N} {c : M ⟶ L} {d : N ⟶ L}

theorem isPullback_of_isBasis (h : a ≫ c = b ≫ d) {κ : Type*} {V : κ → X.Opens}
    (hV : TopologicalSpace.Opens.IsBasis (Set.range V))
    (H : ∀ (k : κ) (x : Γ(M, V k)) (z : Γ(N, V k)), c.app (V k) x = d.app (V k) z →
      ∃! s : Γ(P, V k), a.app (V k) s = x ∧ b.app (V k) s = z) : IsPullback a b c d := by
  let φ : P ⟶ Limits.pullback c d := Limits.pullback.lift a b h
  have hφ (k : κ) (s : Γ(P, V k)) : (Limits.pullback.fst c d).app (V k) (φ.app (V k) s) = a.app (V k) s ∧
      (Limits.pullback.snd c d).app (V k) (φ.app (V k) s) = b.app (V k) s := by
    simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, φ, Limits.pullback.lift_fst,
      Limits.pullback.lift_snd, and_self]
  have hφ' (k : κ) (t : Γ(Limits.pullback c d, V k)) : c.app (V k) ((Limits.pullback.fst c d).app (V k) t) =
      d.app (V k) ((Limits.pullback.snd c d).app (V k) t) := by
    simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Limits.pullback.condition]
  have : IsIso φ := by
    refine Hom.isIso_of_isBasis φ hV fun k ↦ (ConcreteCategory.isIso_iff_bijective _).2
      ⟨fun s s' hs ↦ ?_, fun t ↦ ?_⟩
    · exact (H k _ _ ((hφ' k (φ.app (V k) s)))).unique (by simp [hφ]) (by simp [hs, hφ])
    · obtain ⟨s, ⟨h₁, h₂⟩, -⟩ := H k _ _ (hφ' k t)
      -- Sections over an open preserve limits, so a section of the fibre product is determined by
      -- its two components.
      exact ⟨s, Types.ext_of_isPullback ((IsPullback.of_hasPullback c d).map
        (sectionsFunctor (V k) ⋙ CategoryTheory.forget _))
        ((hφ k s).1.trans h₁) ((hφ k s).2.trans h₂)⟩
  exact .of_iso_pullback ⟨h⟩ (asIso φ) (Limits.pullback.lift_fst ..) (Limits.pullback.lift_snd ..)

end AlgebraicGeometry.Scheme.Modules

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

namespace AlgebraicGeometry.Scheme.Modules

variable {E X Z Y : Scheme.{u}}

structure IsCechExcisive (e : E ⟶ X) (f : X ⟶ Y) (i : Z ⟶ Y) (V : Y.Opens) {ι : Type u}
    (U : ι → X.Opens) : Prop where
  iSup_eq : ⨆ j, U j = f ⁻¹ᵁ V
  isAffineOpen : ∀ j, IsAffineOpen (U j)
  exists_d_eq : ∀ (n : ℕ), ∀ x ∈ cechIdeal (f.app V).hom U (fun j ↦ iSup_eq ▸ le_iSup U j)
      (RingHom.ker (i.app V).hom) (fun W ↦ RingHom.ker (e.app W).hom) (n + 1),
    (cechAlgComplex (f.app V).hom U _).d (n + 1) x = 0 →
      ∃ y ∈ cechIdeal (f.app V).hom U (fun j ↦ iSup_eq ▸ le_iSup U j)
        (RingHom.ker (i.app V).hom) (fun W ↦ RingHom.ker (e.app W).hom) n,
        (cechAlgComplex (f.app V).hom U _).d n y = x

namespace IsCechExcisive

variable {e : E ⟶ X} {f : X ⟶ Y} {i : Z ⟶ Y} {V : Y.Opens} {ι : Type u} {U : ι → X.Opens}
  (h : IsCechExcisive e f i V U)

include h in
private theorem le (j : ι) : U j ≤ f ⁻¹ᵁ V :=
  h.iSup_eq ▸ le_iSup U j

private abbrev ideal (n : ℕ) :
    Submodule Γ(Y, V) ((cechAlgComplex (f.app V).hom U h.le).K n) :=
  (cechIdeal (f.app V).hom U h.le (RingHom.ker (i.app V).hom)
    (fun W ↦ RingHom.ker (e.app W).hom) n).restrictScalars Γ(Y, V)

private theorem mem_ideal_one (a : Γ(Y, V)) : a ∈ h.ideal 1 ↔ i.app V a = 0 :=
  iff_of_eq (congrArg (a ∈ ·) (cechIdeal_one ..))

variable (P : Y.Modules)

private theorem exists_lTensor_d_eq [Module.Flat Γ(Y, V) Γ(P, V)] (n : ℕ)
    {t : Γ(P, V) ⊗[Γ(Y, V)] (cechAlgComplex (f.app V).hom U h.le).K (n + 1)}
    (ht : t ∈ LinearMap.range ((h.ideal (n + 1)).subtype.lTensor Γ(P, V)))
    (hdt : ((cechAlgComplex (f.app V).hom U h.le).d (n + 1)).lTensor Γ(P, V) t = 0) :
    ∃ s ∈ LinearMap.range ((h.ideal n).subtype.lTensor Γ(P, V)),
      ((cechAlgComplex (f.app V).hom U h.le).d n).lTensor Γ(P, V) s = t :=
  Module.Flat.exists_lTensor_eq_of_mem_range ((cechAlgComplex (f.app V).hom U h.le).d_d n)
    (h.exists_d_eq n) ht hdt

variable [P.IsQuasicoherent] (hV : IsAffineOpen V) [Finite ι] [IsAffineHom (Limits.pullback.diagonal f)]

omit [Finite ι] in
include h hV in
private theorem isAffineOpen_iInf {κ : Type*} [Finite κ] [Nonempty κ] (σ : κ → ι) :
    IsAffineOpen (⨅ k, U (σ k)) :=
  hV.iInf_of_le_preimage f (fun _ ↦ h.isAffineOpen _) fun _ ↦ h.le _

include h hV in
private theorem cechSections_bijective (m : ℕ) :
    Function.Bijective (f.cechSections P h.le m) :=
  f.tensorSections_bijective P _ _ _ hV (h.isAffineOpen_iInf hV)
    (CechCochain.equivPi (f.app V).hom U h.le m).bijective

variable [Module.Flat Γ(Y, V) Γ(P, V)]

include hV in
private theorem mem_range_ideal_iff [IsAffineHom e] (m : ℕ)
    (t : Γ(P, V) ⊗[Γ(Y, V)] CechCochain (f.app V).hom U h.le m) :
    t ∈ LinearMap.range ((h.ideal (m + 2)).subtype.lTensor Γ(P, V)) ↔
      ∀ σ, e.pullbackSections _ (⨅ k, U (σ k)) (f.cechSections P h.le m t σ) = 0 :=
  Scheme.Hom.mem_range_lTensor_subtype_iff P e f _ _ _ hV (h.isAffineOpen_iInf hV)
    (fun b ↦ mem_cechIdeal_add_two _ _ _ _ _ m b) t

include h hV in
private theorem exists_cechDifferential_eq [IsAffineHom e] (m : ℕ)
    {x : ∀ σ : Fin (m + 2) → ι, Γ((pullback f).obj P, ⨅ k, U (σ k))}
    (hx : ∀ σ, e.pullbackSections _ _ (x σ) = 0)
    (hdx : cechDifferential ((pullback f).obj P).presheaf U (m + 1) x = 0) :
    ∃ y : ∀ σ : Fin (m + 1) → ι, Γ((pullback f).obj P, ⨅ k, U (σ k)),
      (∀ σ, e.pullbackSections _ _ (y σ) = 0) ∧
        cechDifferential ((pullback f).obj P).presheaf U m y = x := by
  obtain ⟨t, rfl⟩ := (h.cechSections_bijective P hV (m + 1)).surjective x
  rw [← Scheme.Hom.cechSections_d] at hdx
  obtain ⟨s, hs, rfl⟩ := h.exists_lTensor_d_eq P (m + 2) ((h.mem_range_ideal_iff P hV _ _).2 hx)
    ((h.cechSections_bijective P hV (m + 2)).injective (hdx.trans (map_zero _).symm))
  exact ⟨_, (h.mem_range_ideal_iff P hV _ _).1 hs, (f.cechSections_d P h.le m s).symm⟩

include h hV in
private theorem exists_pullbackSectionsLE_eq [IsAffineHom e] [IsAffineHom i]
    {x : ∀ σ : Fin 1 → ι, Γ((pullback f).obj P, ⨅ k, U (σ k))}
    (hx : ∀ σ, e.pullbackSections _ _ (x σ) = 0)
    (hdx : cechDifferential ((pullback f).obj P).presheaf U 0 x = 0) :
    ∃ a : Γ(P, V), i.pullbackSections P V a = 0 ∧ ∀ σ : Fin 1 → ι,
      f.pullbackSectionsLE P V _ ((iInf_le (fun k ↦ U (σ k)) 0).trans (h.le _)) a = x σ := by
  obtain ⟨t, rfl⟩ := (h.cechSections_bijective P hV 0).surjective x
  rw [← Scheme.Hom.cechSections_d] at hdx
  obtain ⟨s, hs, rfl⟩ := h.exists_lTensor_d_eq P 1 ((h.mem_range_ideal_iff P hV _ _).2 hx)
    ((h.cechSections_bijective P hV 1).injective (hdx.trans (map_zero _).symm))
  exact ⟨TensorProduct.rid _ _ s, (Scheme.Hom.mem_range_lTensor_subtype_ker_iff P i hV
    h.mem_ideal_one s).1 hs, fun σ ↦ (f.cechSections_algebraMap P h.le s σ).symm⟩

include h hV in
private theorem eq_zero_of_pullbackSections_eq_zero [IsAffineHom i] {a : Γ(P, V)}
    (hf : f.pullbackSections P V a = 0) (hi : i.pullbackSections P V a = 0) : a = 0 := by
  have ht : (TensorProduct.rid _ _).symm a ∈
      LinearMap.range ((h.ideal 1).subtype.lTensor Γ(P, V)) :=
    (Scheme.Hom.mem_range_lTensor_subtype_ker_iff P i hV h.mem_ideal_one _).2
      (by rwa [LinearEquiv.apply_symm_apply])
  obtain ⟨s, -, hs⟩ := h.exists_lTensor_d_eq P 0 ht
    ((h.cechSections_bijective P hV 0).injective (funext fun σ ↦
      (f.cechSections_algebraMap P h.le _ σ).trans (by
        rw [LinearEquiv.apply_symm_apply, Scheme.Hom.pullbackSectionsLE_apply, hf, map_zero, map_zero,
          Pi.zero_apply])))
  refine (TensorProduct.rid Γ(Y, V) Γ(P, V)).symm.injective (hs.symm.trans ?_)
  rw [map_zero]
  exact congr($(LinearMap.lTensor_zero _) s)

include h hV in
theorem subsingleton_cohomologyOn_kernel [IsAffineHom e] (n : ℕ) :
    Subsingleton (cohomologyOn (kernel (res e ((pullback f).obj P))) (n + 1) (f ⁻¹ᵁ V)) := by
  let M := (pullback f).obj P
  let κ := kernel.ι (res e M)
  have hinj (W : X.Opens) : Function.Injective (κ.app W) :=
    (ModuleCat.mono_iff_injective ((sectionsFunctor W).map κ)).1 inferInstance
  have hU (s : Finset ι) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
    have := hs.to_subtype
    rw [Finset.inf_eq_iInf, iInf_subtype']
    exact h.isAffineOpen_iInf hV Subtype.val
  refine (exact_cechDifferential_iff_subsingleton_H' ((toSheaf X).obj (kernel (res e M)))
    h.iSup_eq (fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen _
      (hU s hs) k) n).1 fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy, hyx⟩ := h.exists_cechDifferential_eq P hV n (x := fun σ ↦ κ.app _ (x σ))
      (fun σ ↦ ?_) ?_
    · choose z hz using fun σ : Fin (n + 1) → ι ↦
        (sectionsFunctor (⨅ k, U (σ k))).exists_map_kernel_ι_eq (res e M) (y σ)
          ((res_app_apply e M _ _).trans (hy σ))
      refine ⟨z, funext fun σ ↦ hinj _ ?_⟩
      have hz' : (fun σ ↦ κ.app _ (z σ)) = y := funext hz
      exact (congrFun (cechDifferential_naturality U κ.mapPresheaf n z) σ).symm.trans
        (congrFun ((congrArg _ hz').trans hyx) σ)
    · rw [← res_app_apply, ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition,
        Hom.zero_app, AddCommGrpCat.zero_apply]
    · refine (cechDifferential_naturality U κ.mapPresheaf (n + 1) x).trans (funext fun τ ↦ ?_)
      exact (congrArg (κ.app _) (congrFun hx τ)).trans (map_zero _)
  · rintro ⟨y, rfl⟩
    exact cechDifferential_cechDifferential _ _ n y

include h hV in
private theorem exists_pullbackSections_eq [IsAffineHom e] [IsAffineHom i]
    {x : Γ((pullback f).obj P, f ⁻¹ᵁ V)} (hx : e.pullbackSections _ _ x = 0) :
    ∃ a : Γ(P, V), i.pullbackSections P V a = 0 ∧ f.pullbackSections P V a = x := by
  let M := (pullback f).obj P
  have hU (σ : Fin 1 → ι) : ⨅ k, U (σ k) ≤ f ⁻¹ᵁ V := (iInf_le _ 0).trans (h.le _)
  obtain ⟨a, ha, hax⟩ := h.exists_pullbackSectionsLE_eq P hV
    (x := fun σ ↦ M.presheaf.map (homOfLE (hU σ)).op x) (fun σ ↦ ?_) ?_
  · refine ⟨a, ha, TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun y hy ↦ ?_⟩
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.iSup_eq.ge hy)
    exact ⟨⨅ k : Fin 1, U ((fun _ ↦ j) k), hU _, by simpa using hj,
      (f.pullbackSectionsLE_apply P V _ _ a).symm.trans (hax fun _ ↦ j)⟩
  · exact (e.pullbackSections_restrict M _ (homOfLE (hU σ)) x).symm.trans
      ((congrArg _ hx).trans (map_zero _))
  · funext τ
    rw [cechDifferential_apply, Fin.sum_univ_two]
    simp
    sorry

include h hV in
theorem existsUnique_section [IsAffineHom e] [IsClosedImmersion i] {q : E ⟶ Z}
    (w : e ≫ f = q ≫ i) (x : Γ((pullback f).obj P, f ⁻¹ᵁ V)) (z : Γ((pullback i).obj P, i ⁻¹ᵁ V))
    (hxz : e.pullbackSections _ _ x = (resSquare w P).app V z) :
    ∃! s : Γ(P, V), f.pullbackSections P V s = x ∧ i.pullbackSections P V s = z := by
  refine existsUnique_of_exists_of_unique ?_ fun s s' hs hs' ↦ sub_eq_zero.1
    (h.eq_zero_of_pullbackSections_eq_zero P hV ?_ ?_)
  · obtain ⟨a, rfl⟩ := (res i P).app_surjective_of_epi_of_isAffineOpen V hV z
    have ha : e.pullbackSections _ _ (f.pullbackSections P V a) =
        (resSquare w P).app V ((res i P).app V a) := by
      have := congr($(res_comp_map_res w P).app V a)
      sorry
    obtain ⟨b, hb, hbx⟩ := h.exists_pullbackSections_eq P hV
      (x := x - f.pullbackSections P V a) ((map_sub _ _ _).trans (sub_eq_zero.2 (hxz.trans ha.symm)))
    exact ⟨a + b, by rw [map_add, hbx, add_sub_cancel],
      (map_add _ a b).trans (by rw [hb, add_zero, res_app_apply])⟩
  · rw [map_sub, hs.1, hs'.1, sub_self]
  · rw [map_sub, hs.2, hs'.2, sub_self]

end IsCechExcisive

theorem isExcisive_of_isCechExcisive {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
    [IsAffineHom e] [IsClosedImmersion i] [IsAffineHom (Limits.pullback.diagonal f)]
    (w : e ≫ f = q ≫ i) {κ : Type*} {V : κ → Y.Opens}
    (hV : TopologicalSpace.Opens.IsBasis (Set.range V)) (hVa : ∀ k, IsAffineOpen (V k))
    (h : ∀ k, ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens), IsCechExcisive e f i (V k) U)
    (P : Y.Modules) [P.IsQuasicoherent] (hP : ∀ k, Module.Flat Γ(Y, V k) Γ(P, V k)) :
    IsExcisive w P where
  isPullback := isPullback_of_isBasis (res_comp_map_res w P) hV fun k x z hxz ↦ by
    obtain ⟨ι, _, U, h⟩ := h k
    simp only [res_app_apply]
    exact h.existsUnique_section P (hVa k) w x z ((res_app_apply e _ _ _).symm.trans hxz)
  isZero_higherDirectImage n := f.isZero_higherDirectImage_succ_of_isBasis _ n hV <| by
    rintro _ ⟨k, rfl⟩
    obtain ⟨ι, _, U, h⟩ := h k
    exact h.subsingleton_cohomologyOn_kernel P (hVa k) n

end AlgebraicGeometry.Scheme.Modules
