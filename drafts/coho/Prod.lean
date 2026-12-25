import UnivPerf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
open CategoryTheory Limits Opposite AlgebraicGeometry
universe u
namespace PerfSite
variable {p : ℕ} [Fact p.Prime]

/-- `Over.post F` preserves finite products as soon as `F` preserves pullbacks. -/
theorem preservesFiniteProducts_post {C D : Type*} [Category* C] [Category* D] [HasPullbacks C]
    (F : C ⥤ D) [PreservesLimitsOfShape WalkingCospan F] (X : C) :
    PreservesFiniteProducts (Over.post (X := X) F) := by
  have := Over.ConstructProducts.over_binaryProduct_of_pullback (B := X)
  have := Over.over_hasTerminal X
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Over X)
  have : PreservesLimitsOfShape (Discrete WalkingPair) (Over.post (X := X) F) := inferInstance
  have : PreservesLimit (Functor.empty.{0} (Over X)) (Over.post (X := X) F) :=
    preservesLimit_of_preserves_limit_cone Over.mkIdTerminal
      ((isLimitMapConeEmptyConeEquiv _ _).symm
        (Over.mkIdTerminal.ofIso (Over.isoMk (Iso.refl _) (by simp))))
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Over.post (X := X) F) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- from objects over `Y` in the slice of the perfect site to `Y`-schemes -/
noncomputable def toSchemes (X : Big.{u} p) (Y : Over X) :
    Over Y ⥤ Over (ULiftHom.objDown Y.left).obj :=
  Y.iteratedSliceForward ⋙ Over.post (X := Y.left) (down p) ⋙
    Over.post (X := (ULiftHom.objDown Y.left)) (Scheme.isPerfectQCQS p).ι

instance (X : Big.{u} p) (Y : Over X) : PreservesFiniteProducts (toSchemes X Y) := by
  have := preservesFiniteProducts_post (Scheme.isPerfectQCQS.{u} p).ι (ULiftHom.objDown Y.left)
  unfold toSchemes
  have : PreservesFiniteProducts (Over.post (X := Y.left) (down p) ⋙
    Over.post (X := (ULiftHom.objDown Y.left)) (Scheme.isPerfectQCQS p).ι) := inferInstance
  have : PreservesFiniteProducts Y.iteratedSliceForward :=
    have : Y.iteratedSliceForward.IsEquivalence := Y.iteratedSliceEquiv.isEquivalence_functor
    inferInstance
  exact comp_preservesFiniteProducts _ _

end PerfSite
