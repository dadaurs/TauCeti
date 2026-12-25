module

public import PJ
public import PH
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.FullSubcategory

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

theorem AlgebraicGeometry.isVSurjective_specMap_iff_isVCover_pi {κ : Type} [Finite κ]
    {A : CommRingCat.{u}} {B : κ → CommRingCat.{u}} (f : ∀ k, A ⟶ B k) :
    IsVSurjective (fun k ↦ Spec.map (f k)) ↔ (RingHom.pi fun k ↦ (f k).hom).IsVCover := by
  simp only [isVSurjective_iff, RingHom.isVCover_iff_forall_hasValuativeLift,
    RingHom.hasValuativeLift_pi_iff]
  simp only [RingHom.hasValuativeLift_iff]
  refine ⟨fun H V _ _ _ φ ↦ ?_, fun H V _ _ _ g ↦ ?_⟩
  · obtain ⟨k, W, i₁, i₂, i₃, e, h, he, he', hh⟩ := H V (Spec.map (CommRingCat.ofHom φ))
    refine ⟨k, W, i₁, i₂, i₃, e, (Spec.preimage h).hom, he, he', ?_⟩
    have : Spec.map (f k ≫ Spec.preimage h) =
        Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom e) := by
      rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hh]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  · obtain ⟨k, W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := H V (Spec.preimage g).hom
    refine ⟨k, W, i₁, i₂, i₃, e, Spec.map (CommRingCat.ofHom ψ), he, he', ?_⟩
    have : f k ≫ CommRingCat.ofHom ψ = Spec.preimage g ≫ CommRingCat.ofHom e :=
      CommRingCat.hom_ext hψ
    rw [← Spec.map_comp, this, Spec.map_comp, Spec.map_preimage]

theorem RingHom.IsVCover.eq_top_of_forall_map_eq_top {κ : Type} [_root_.Finite κ] {A : Type u}
    [CommRing A] {B : κ → Type u} [∀ k, CommRing (B k)] {f : ∀ k, A →+* B k}
    (hf : (RingHom.pi f).IsVCover) {I : Ideal A} (hI : ∀ k, I.map (f k) = ⊤) : I = ⊤ := by
  by_contra h
  obtain ⟨m, hm, hIm⟩ := I.exists_le_maximal h
  let _ := Ideal.Quotient.field m
  obtain ⟨k, h⟩ := RingHom.hasValuativeLift_pi_iff.mp
    ((RingHom.isVCover_iff_forall_hasValuativeLift _).mp hf (A ⧸ m) (Ideal.Quotient.mk m))
  obtain ⟨W, _, _, _, e, ψ, -, -, hψ⟩ := (RingHom.hasValuativeLift_iff _ _).mp h
  refine RingHom.ker_ne_top ψ (top_le_iff.mp ((hI k).ge.trans (Ideal.map_le_iff_le_comap.mpr ?_)))
  intro a ha
  exact congr($hψ a).trans (by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hIm ha), map_zero])

namespace TauCeti.vect

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Finite κ] {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p}
  {f : ∀ k, A ⟶ B k}

instance : PreservesLimitsOfShape WalkingCospan ((perfRing.{u} p).rightOp ⋙ Scheme.Spec) := by
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ (isPerfectFpAlgebra.{u} p).ι :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm _
  have : PreservesLimitsOfShape WalkingCospan (isPerfectFpAlgebra.{u} p).ι.op :=
    preservesLimitsOfShape_op WalkingCospan (isPerfectFpAlgebra.{u} p).ι
  exact inferInstanceAs
    (PreservesLimitsOfShape WalkingCospan ((isPerfectFpAlgebra p).ι.op ⋙ Scheme.Spec))

theorem isEquivalence_toDescentData_perfRing
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    ((vect (perfRing p)).toDescentData fun k ↦ (f k).op).IsEquivalence := by
  rw [Pseudofunctor.isEquivalence_toDescentData_iff_of_isEquivalence (vectToSpec (perfRing p))
    (fun k ↦ (f k).op) fun _ ↦ inferInstance, ← Pseudofunctor.isStackFor_ofArrows_iff,
    Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff, Pseudofunctor.isStackFor_ofArrows_iff]
  have (A : PerfAlg.{u} p) : QuasiSeparatedSpace (((perfRing p).rightOp ⋙ Scheme.Spec).obj (op A)) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec A.obj))
  have (A : PerfAlg.{u} p) : CompactSpace (((perfRing p).rightOp ⋙ Scheme.Spec).obj (op A)) :=
    inferInstanceAs (CompactSpace (Spec A.obj))
  have (A : PerfAlg.{u} p) : (((perfRing p).rightOp ⋙ Scheme.Spec).obj (op A)).IsPerfect p :=
    (Scheme.isPerfect_Spec_iff _).mpr ⟨A.natCast_eq_zero, A.perfectRing⟩
  exact IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor p
    ((isVSurjective_specMap_iff_isVCover_pi fun k ↦ (f k).hom).mpr hf)

omit [Fact p.Prime] in
theorem essSurj_aux
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) (I : Ideal ((perfRing p).obj (op (op A))))
    (hI : ∀ k, I.map ((perfRing p).map (f k).op.op).hom = ⊤) : I = ⊤ :=
  hf.eq_top_of_forall_map_eq_top hI

theorem isEquivalence_toDescentData_wittVector
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    ((vect (perfRing p ⋙ CommRingCat.wittVector p)).toDescentData
      fun k ↦ (f k).op).IsEquivalence :=
  have := isEquivalence_toDescentData_perfRing hf
  (isPadicLift_wittConst p).isEquivalence_toDescentData (glues_wittVector hf) (glues_perfRing hf)
    (essSurj_aux hf)

theorem isEquivalence_toDescentData_truncatedWittVector (m : ℕ) [NeZero m]
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    ((vect (perfRing p ⋙ CommRingCat.truncatedWittVector p m)).toDescentData
      fun k ↦ (f k).op).IsEquivalence :=
  have := isEquivalence_toDescentData_perfRing hf
  (isPadicLift_truncatedWittConst p m).isEquivalence_toDescentData (glues_truncatedWittVector hf m)
    (glues_perfRing hf) (essSurj_aux hf)

end TauCeti.vect
#print axioms TauCeti.vect.isEquivalence_toDescentData_wittVector
#print axioms TauCeti.vect.isEquivalence_toDescentData_truncatedWittVector
