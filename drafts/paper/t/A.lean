import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

open CategoryTheory Opposite AlgebraicGeometry
universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime]

abbrev PerfAlg (p : ℕ) := (isPerfectFpAlgebra.{u} p).FullSubcategory

/-- coefficient ring of modules on a functor -/
abbrev pointRing (F : PerfAlg.{u} p ⥤ Type u) : (F.Elementsᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ CategoryOfElements.π F ⋙ ObjectProperty.ι _

abbrev PointModule (F : PerfAlg.{u} p ⥤ Type u) :=
  PresheafOfModules.{u} (pointRing F ⋙ forget₂ CommRingCat RingCat)

noncomputable example (F : PerfAlg.{u} p ⥤ Type u) (M : PointModule F) : PointModule F := tensorPow M 3
noncomputable example (F : PerfAlg.{u} p ⥤ Type u) (M : PointModule F) (m : ℕ) : Type _ := (tensorPow M m).sections

noncomputable abbrev PointModule.pullback {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) :
    PointModule G ⥤ PointModule F :=
  PresheafOfModules.pushforward (F := (CategoryOfElements.map η).op) (𝟙 _)

/-- points -/
abbrev perfectPoints (p : ℕ) (X : Scheme.{u}) : PerfAlg.{u} p ⥤ Type u :=
  (ObjectProperty.ι _ ⋙ Scheme.Spec.rightOp ⋙ yoneda.obj X)
end TauCeti
