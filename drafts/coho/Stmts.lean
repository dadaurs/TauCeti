import Univ
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Sites.VTopologyBlowupSquare
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

noncomputable section

variable (p : ℕ) [Fact p.Prime]

/-- coefficients: sections of the pullback of `N` on the perfections -/
def bundlePresheaf (X : Big.{u} p)
    (N : ((QCQSCharPScheme.perfection.{u} p).obj (ULiftHom.objDown X)).Modules) :
    (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  (Over.post (X := X) ((ULiftHom.equiv (C := QCQSCharPScheme.{u} p)).inverse ⋙
    QCQSCharPScheme.perfection.{u} p)).op ⋙ N.bigPresheaf.presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1}

variable (X : Big.{u} p)
  (N : ((QCQSCharPScheme.perfection.{u} p).obj (ULiftHom.objDown X)).Modules)


theorem isSheaf_bundlePresheaf (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    Presheaf.IsSheaf ((J.{u} p).over X) (bundlePresheaf p X N) := sorry

def bundleSheaf (hN : Scheme.Modules.isFiniteLocallyFree _ N) : Sheaf ((J.{u} p).over X) AddCommGrpCat.{u + 1} :=
  ⟨bundlePresheaf p X N, isSheaf_bundlePresheaf p X N hN⟩

/-- S3 -/
theorem subsingleton_H_bundleSheaf_succ (hN : Scheme.Modules.isFiniteLocallyFree _ N) [IsAffine (ULiftHom.objDown X).obj]
    (n : ℕ) : Subsingleton ((bundleSheaf p X N hN).H (n + 1)) := sorry

/-- S4 -/
def bundleSheafHEquiv (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) :
    (bundleSheaf p X N hN).H n ≃+ TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology N n := sorry

/-- S5 the Mayer-Vietoris square -/
def mvSquare {E X Z Y : Big.{u} p} (e : E ⟶ X) (q : E ⟶ Z) (f : X ⟶ Y) (i : Z ⟶ Y)
    (h : IsAbstractBlowupSquare (ULiftHom.down.map e).hom (ULiftHom.down.map q).hom
      (ULiftHom.down.map f).hom (ULiftHom.down.map i).hom) :
    (J.{u} p).MayerVietorisSquare where
  toSquare := ⟨q, e, i, f, sorry⟩
  mono_f₁₃ := sorry
  isPushout := sorry

/-- S5 on a slice -/
def mvSquareOver {S : Big.{u} p} {E X Z Y : Over S} (e : E ⟶ X) (q : E ⟶ Z) (f : X ⟶ Y)
    (i : Z ⟶ Y)
    (h : IsAbstractBlowupSquare (ULiftHom.down.map e.left).hom (ULiftHom.down.map q.left).hom
      (ULiftHom.down.map f.left).hom (ULiftHom.down.map i.left).hom) :
    ((J.{u} p).over S).MayerVietorisSquare where
  toSquare := ⟨q, e, i, f, sorry⟩
  mono_f₁₃ := sorry
  isPushout := sorry

theorem subsingleton_H'_FPerf_succ (X : QCQSCharPScheme.{u} p) [IsAffine X.obj] (n : ℕ) :
    Subsingleton ((FPerf.{u} p).H' (n + 1) (ULiftHom.objUp X)) := sorry
