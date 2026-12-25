import Tri
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
import TauCeti.AlgebraicGeometry.Frobenius.Perfection

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace DerivedCategory Pretriangulated
open TauCeti.AlgebraicGeometry

universe w u
noncomputable section
namespace T3

/-- abelian sheaves on (the space of) a scheme -/
abbrev Ab (X : Scheme.{u}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

abbrev ab (X : Scheme.{u}) : X.Modules ⥤ Ab X := SheafOfModules.toSheaf X.ringCatSheaf

abbrev push {X Y : Scheme.{u}} (f : X ⟶ Y) : Ab X ⥤ Ab Y :=
  (Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u} _ _

variable [∀ X : Scheme.{u}, HasDerivedCategory.{w} (Ab X)]

#synth ∀ X : Scheme.{u}, TauCeti.HasKInjectiveResolutions (Ab X)

/-- total direct image on abelian sheaves -/
abbrev R {X Y : Scheme.{u}} (f : X ⟶ Y) : DerivedCategory (Ab X) ⥤ DerivedCategory (Ab Y) :=
  (push f).rightDerivedFunctor

/-- `Rt_* t^* P` -/
def Phi {S : Scheme.{u}} (P : S.Modules) (T : Over S) : DerivedCategory (Ab S) :=
  (R T.hom).obj ((singleFunctor _ 0).obj ((ab _).obj ((Scheme.Modules.pullback T.hom).obj P)))

/-- `M ⟶ Rt_* t^* M` for a module `M` on the target -/
def unitAux {S T : Scheme.{u}} (t : T ⟶ S) (M : S.Modules) :
    (singleFunctor _ 0).obj ((ab S).obj M) ⟶
      (R t).obj ((singleFunctor _ 0).obj ((ab T).obj ((Scheme.Modules.pullback t).obj M))) :=
  (singleFunctor _ 0).map ((ab S).map ((Scheme.Modules.pullbackPushforwardAdjunction t).unit.app M))
    ≫ ((push t).rightDerivedFunctorSingleUnit 0).app ((ab T).obj ((Scheme.Modules.pullback t).obj M))

/-- `P ⟶ Rt_* t^* P` -/
def unit {S : Scheme.{u}} (P : S.Modules) (T : Over S) :
    (singleFunctor _ 0).obj ((ab S).obj P) ⟶ Phi P T := unitAux T.hom P

/-- composites of total direct images -/
def RComp {S T W : Scheme.{u}} (a : W ⟶ T) (t : T ⟶ S) (g : W ⟶ S) (h : a ≫ t = g) :
    R a ⋙ R t ≅ R g :=
  ((push a).rightDerivedFunctorCompIsoOfAdjunction (push t)
    ((Opens.map a.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)).symm ≪≫
    NatIso.rightDerivedFunctor (by subst h; exact Iso.refl _)

/-- restriction `Rt_* t^* P ⟶ Rt'_* t'^* P` along a map `a` over `S` -/
def res {S : Scheme.{u}} (P : S.Modules) {T' T : Over S} (a : T' ⟶ T) : Phi P T ⟶ Phi P T' :=
  (R T.hom).map (unitAux a.left ((Scheme.Modules.pullback T.hom).obj P)) ≫
    (RComp a.left T.hom T'.hom (Over.w a)).hom.app _ ≫
    (R T'.hom).map ((singleFunctor _ 0).map ((ab _).map
      ((Scheme.Modules.pullbackComp a.left T.hom).hom.app P ≫
        (Scheme.Modules.pullbackCongr (Over.w a)).hom.app P)))

theorem excision (p : ℕ) [Fact p.Prime] {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y}
    {i : Z ⟶ Y} (h : IsAbstractBlowupSquare e q f i)
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (P : (Y.perfection p hY).Modules) (hP : Scheme.Modules.isFiniteLocallyFree _ P)
    (e' : Over.mk ((e ≫ f).perfection p hE hY) ⟶ Over.mk (f.perfection p hX hY))
    (q' : Over.mk ((e ≫ f).perfection p hE hY) ⟶ Over.mk (i.perfection p hZ hY))
    (he' : e'.left = e.perfection p hE hX) (hq' : q'.left = q.perfection p hE hZ) :
    ∃! δ, Triangle.mk (biprod.lift (unit P (Over.mk (f.perfection p hX hY)))
        (unit P (Over.mk (i.perfection p hZ hY))))
      (biprod.desc (res P e') (- res P q')) δ ∈ distTriang (DerivedCategory (Ab (Y.perfection p hY))) := sorry

/-- affine input, positive degrees -/
theorem bijective_cohomologyPullback (p : ℕ) [Fact p.Prime] {E X Z Y : Scheme.{u}} {e : E ⟶ X}
    {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y} (h : IsAbstractBlowupSquare e q f i) [IsAffine Y]
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (P : (Y.perfection p hY).Modules) (hP : Scheme.Modules.isFiniteLocallyFree _ P) (n : ℕ) :
    Function.Bijective ((e.perfection p hE hX).cohomologyPullback
      ((Scheme.Modules.pullback (f.perfection p hX hY)).obj P) (n + 1)) := sorry

end T3
