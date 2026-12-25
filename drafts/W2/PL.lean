module

public import PK
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.FullSubcategory

public section

open CategoryTheory Opposite Limits AlgebraicGeometry Bicategory

universe u v w

namespace TauCeti

namespace PerfAlg

variable {p : ℕ}

theorem isQCQSCharP_Spec (A : PerfAlg.{u} p) : Scheme.isQCQSCharP p (Spec A.obj) := by
  refine Scheme.isQCQSCharP_iff.mpr ⟨inferInstance, inferInstance, ?_⟩
  rw [← map_natCast (Scheme.ΓSpecIso A.obj).inv.hom, A.natCast_eq_zero, map_zero]

variable (p) in
/-- Spec -/
@[expose, simps!]
noncomputable def specFunctor : (PerfAlg.{u} p)ᵒᵖ ⥤ QCQSCharPScheme.{u} p :=
  (Scheme.isQCQSCharP p).lift ((isPerfectFpAlgebra p).ι.op ⋙ Scheme.Spec) fun A ↦
    A.unop.isQCQSCharP_Spec

instance [Fact p.Prime] : PreservesLimitsOfShape WalkingCospan (specFunctor.{u} p) := by
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ (isPerfectFpAlgebra.{u} p).ι :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm _
  have := preservesLimitsOfShape_op WalkingCospan (isPerfectFpAlgebra.{u} p).ι
  have : PreservesLimitsOfShape WalkingCospan (specFunctor p ⋙ (Scheme.isQCQSCharP p).ι) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((isPerfectFpAlgebra.{u} p).ι.op ⋙ Scheme.Spec))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.isQCQSCharP p).ι

variable (p) in
/-- v -/
noncomputable def vPrecoverage : Precoverage (PerfAlg.{u} p)ᵒᵖ :=
  (QCQSCharPScheme.vPrecoverage p).comap (specFunctor p)

instance : (vPrecoverage.{u} p).HasIsos := by unfold vPrecoverage; infer_instance

instance : (vPrecoverage.{u} p).IsStableUnderComposition := by unfold vPrecoverage; infer_instance

instance [Fact p.Prime] : (vPrecoverage.{u} p).IsStableUnderBaseChange := by
  unfold vPrecoverage; infer_instance

theorem ofArrows_mem_vPrecoverage_iff {κ : Type} [Finite κ] {A : PerfAlg.{u} p}
    {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k) :
    Presieve.ofArrows (fun k ↦ op (B k)) (fun k ↦ (f k).op) ∈ vPrecoverage p (op A) ↔
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover := by
  rw [vPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff]
  exact isVSurjective_specMap_iff_isVCover_pi fun k ↦ (f k).hom

theorem mem_vPrecoverage_iff {A : (PerfAlg.{u} p)ᵒᵖ} {R : Presieve A} :
    R ∈ vPrecoverage p A ↔ ∃ (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A.unop ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover ∧ ∀ i, R (f i).op := by
  refine ⟨fun h ↦ ?_, fun ⟨n, B, f, hf, hR⟩ ↦ ?_⟩
  swap
  · have hle : Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ≤ R := by
      rintro _ _ ⟨i⟩
      exact hR i
    exact QCQSCharPScheme.mem_vPrecoverage_of_le (Presieve.map_monotone hle)
      ((ofArrows_mem_vPrecoverage_iff f).mpr hf)
  obtain ⟨ι, Y, g, rfl⟩ := R.exists_eq_ofArrows
  rw [vPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff_exists] at h
  obtain ⟨n, i, hi⟩ := h
  exact ⟨n, _, fun k ↦ (g (i k)).unop,
    (isVSurjective_specMap_iff_isVCover_pi fun k ↦ (g (i k)).unop.hom).mp hi, fun k ↦ ⟨i k⟩⟩

variable (p) in
/-- top -/
noncomputable def vTopology : GrothendieckTopology (PerfAlg.{u} p)ᵒᵖ :=
  (vPrecoverage p).toGrothendieck

theorem mem_vTopology_iff [Fact p.Prime] {A : (PerfAlg.{u} p)ᵒᵖ} {S : Sieve A} :
    S ∈ vTopology p A ↔ ∃ (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A.unop ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover ∧ ∀ i, S (f i).op := by
  rw [vTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  refine ⟨fun ⟨R, hR, hle⟩ ↦ ?_, fun h ↦ ⟨S.arrows, mem_vPrecoverage_iff.mpr h, le_rfl⟩⟩
  obtain ⟨n, B, f, hf, h⟩ := mem_vPrecoverage_iff.mp hR
  exact ⟨n, B, f, hf, fun i ↦ hle _ _ (h i)⟩

theorem generate_mem_vTopology {A : (PerfAlg.{u} p)ᵒᵖ} {R : Presieve A}
    (hR : R ∈ vPrecoverage p A) : Sieve.generate R ∈ vTopology p A :=
  Precoverage.generate_mem_toGrothendieck hR

theorem isStack_vTopology_iff [Fact p.Prime]
    (F : LocallyDiscrete (PerfAlg.{u} p)ᵒᵖᵒᵖ ⥤ᵖ Cat.{v, w}) :
    F.IsStack (vTopology p) ↔
      ∀ (A : PerfAlg.{u} p) (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A ⟶ B i),
        (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover →
          (F.toDescentData fun i ↦ (f i).op).IsEquivalence := by
  simp_rw [← Pseudofunctor.isStackFor_ofArrows_iff]
  refine ⟨fun _ A n B f hf ↦ F.isStackFor _ (generate_mem_vTopology
    ((ofArrows_mem_vPrecoverage_iff f).mpr hf)), fun hF ↦ ?_⟩
  have : F.IsPrestack (vTopology p) := .of_precoverage fun S R hR ↦ by
    obtain ⟨n, B, f, hf, hfR⟩ := mem_vPrecoverage_iff.mp hR
    refine (hF _ n B f hf).isPrestackFor.of_le (by rintro _ _ ⟨i⟩; exact hfR i)
      fun T g _ M N φ ψ h ↦ ?_
    -- Morphisms over `T` are determined by their restrictions to the base change of the family.
    have hmem : Presieve.ofArrows _ (fun i ↦ pullback.snd (f i).op g) ∈ vPrecoverage p T := by
      rw [Presieve.ofArrows_pullback]
      exact Precoverage.pullbackArrows_mem g ((ofArrows_mem_vPrecoverage_iff f).mpr hf)
    refine (hF T.unop n _ (fun i ↦ (pullback.snd (f i).op g).unop) ?_).isPrestackFor.hom_ext
      fun Z r hr ↦ ?_
    · exact (ofArrows_mem_vPrecoverage_iff fun i ↦ (pullback.snd (f i).op g).unop).mp hmem
    · obtain ⟨i⟩ := hr
      exact h _ ⟨_, pullback.fst (f i).op g, (f i).op, .mk i, pullback.condition⟩
  refine .of_precoverage fun S R hR ↦ ?_
  obtain ⟨n, B, f, hf, hfR⟩ := mem_vPrecoverage_iff.mp hR
  exact (hF _ n B f hf).of_le (J := vTopology p) F
    (generate_mem_vTopology ((ofArrows_mem_vPrecoverage_iff f).mpr hf))
    (by rintro _ _ ⟨i⟩; exact hfR i)

end PerfAlg

namespace vect

variable {p : ℕ} [Fact p.Prime]

instance : (vect (perfRing.{u} p ⋙ CommRingCat.wittVector p)).IsStack (PerfAlg.vTopology p) :=
  (PerfAlg.isStack_vTopology_iff _).mpr fun _ _ _ _ hf ↦ isEquivalence_toDescentData_wittVector hf

end vect

end TauCeti
