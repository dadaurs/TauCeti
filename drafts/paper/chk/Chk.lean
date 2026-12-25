import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.FiniteCover
import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.AlgebraicGeometry.Grassmannian.Plucker
import TauCeti.AlgebraicGeometry.Morphisms.Projective
import TauCeti.AlgebraicGeometry.Frobenius.IdealPower
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
import TauCeti.RingTheory.Perfect.VCoverDescent
import TauCeti.RingTheory.WittVector.Pi
import TauCeti.RingTheory.PicardGroup.AdicComplete
import TauCeti.Algebra.Module.Projective.Lift
import Mathlib.RingTheory.Flat.TorsionFree
open TauCeti.AlgebraicGeometry AlgebraicGeometry CategoryTheory
#check @LineBundleClass.IsAmple.pullback
#check @LineBundleClass.IsAmple.mul_pullback
#check @exists_epi_free_tensor_tensorPow_of_isAmple
#check @LineBundleClass.IsRelativelyAmple.eventually_isAmple_mul_pullback_pow
#check @AlgebraicGeometry.Scheme.IsProjectiveOver.of_isAmple
#check @Module.Grassmannian.schemeHomEquiv
#check @AlgebraicGeometry.Scheme.IdealSheafData.subschemePowFrobenius
#check @AlgebraicGeometry.IsVSurjective.of_universallyClosed
#check @WittVector.piEquiv
#check @PrimeSpectrum.isClosed_range_of_stableUnderSpecialization
#check @RingHom.IsVCover.isEffective_of_perfectRing
#check @Module.Invertible.exists_lift_of_isAdicComplete
#check @ValuationSubring

-- valuation test for the cover: a map to a valuation ring factors through the trace of `V`
-- on the residue field of its kernel.
example {R V K : Type} [CommRing R] [CommRing V] [IsDomain V] [ValuationRing V] [Field K]
    (L : Type) [Field L] [Algebra V L] [IsFractionRing V L] (j : K →+* L) :
    ValuationSubring K := (ValuationRing.valuation V L).valuationSubring.comap j

section Shape
universe u
variable (p : ℕ) [Fact p.Prime] {n : ℕ}
  (PerfRing : Type (u+1)) [Category.{u} PerfRing]
  (grLE : (Fin n → ℕ) → PerfRing ⥤ Type u)
  (points : Scheme.{u} → PerfRing ⥤ Type u)
  (LineSystem : (PerfRing ⥤ Type u) → Type (u+1))
  (inst : ∀ F, Category.{u+1} (LineSystem F))
  (perf : Scheme.{u} → Scheme.{u})
  (restr : ∀ X, InvertibleSheaf (perf X) → LineSystem (points X))
  (pull : ∀ {F G : PerfRing ⥤ Type u}, (F ⟶ G) → LineSystem G → LineSystem F)
  (detLine : ∀ lam, LineSystem (grLE lam))
#check ∀ (lam : Fin n → ℕ), Antitone lam →
    ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of (ULift.{u} (ZMod p)))) (_ : IsProjective f)
      (e : grLE lam ≅ points X) (L : InvertibleSheaf (perf X)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((inst _).toCategoryStruct.toQuiver.Hom (pull e.hom (restr X L)) (detLine lam))
end Shape
#check @Module.Grassmannian.pluckerHom
#check @TauCeti.exists_finite_projective_lift
