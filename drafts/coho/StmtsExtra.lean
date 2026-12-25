import StmtsT3
import UnivPerf
import Cone
import TauCeti.Topology.Sheaves.Cohomology.Instances

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace DerivedCategory Pretriangulated
open TauCeti.AlgebraicGeometry

universe w u
noncomputable section
namespace T3

/-! ### E1: the valuative input -/

/-- a section over a valuation ring whose generic point avoids the centre -/
theorem exists_section {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}
    (h : IsAbstractBlowupSquare e q f i) (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
    (b : Spec (.of V) ⟶ Y) (hb : b (⊥ : PrimeSpectrum V) ∉ Set.range i) :
    ∃ (s : Spec (.of V) ⟶ X) (hs : s ≫ f = b), ∀ x : ↥(pullback f b),
      x ∈ Set.range (pullback.lift s (𝟙 _) (by simp [hs]) : Spec (.of V) ⟶ pullback f b) ∨
        pullback.fst f b x ∈ Set.range e := sorry

/-- sections of the perfection over the preimage of an affine open -/
theorem isPRadical_fromPerfection_app (p : ℕ) [Fact p.Prime] (X : Scheme.{u})
    (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens) (hU : IsAffineOpen U) :
    IsPRadical ((X.fromPerfection p hX).app U).hom p := sorry

/-! ### E2: ring-valued Čech complexes -/

/-- `0 → A → ∏ Γ(U j) → ∏ Γ(U j ⊓ U k) → …`, the first `0` in index `0` -/
def cechAlg {X : Scheme.{u}} {A : Type u} [CommRing A] (r : A →+* Γ(X, ⊤)) {ι : Type}
    [Finite ι] (U : ι → X.Opens) : TauCeti.AlgComplex A := sorry

/-! ### E3: affine base, degree zero -/

theorem exact_sections (p : ℕ) [Fact p.Prime] {E X Z Y : Scheme.{u}} {e : E ⟶ X}
    {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y} (h : IsAbstractBlowupSquare e q f i) [IsAffine Y]
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) :
    Function.Injective (fun a : Γ(Y.perfection p hY, ⊤) ↦
      ((f.perfection p hX hY).appTop a, (i.perfection p hZ hY).appTop a)) ∧
    (∀ x z, (e.perfection p hE hX).appTop x = (q.perfection p hE hZ).appTop z →
      ∃ a, (f.perfection p hX hY).appTop a = x ∧ (i.perfection p hZ hY).appTop a = z) ∧
    ∀ y, ∃ x z, (e.perfection p hE hX).appTop x - (q.perfection p hE hZ).appTop z = y := sorry

/-- affine base, positive degrees: restriction to the exceptional fibre, as a map of coefficients
on `X_perf` -/
theorem bijective_cohomologyMap (p : ℕ) [Fact p.Prime] {E X Z Y : Scheme.{u}} {e : E ⟶ X}
    {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y} (h : IsAbstractBlowupSquare e q f i) [IsAffine Y]
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (P : (Y.perfection p hY).Modules) (hP : Scheme.Modules.isFiniteLocallyFree _ P) (n : ℕ) :
    Function.Bijective ((Scheme.Modules.cohomologyFunctor (X.perfection p hX) (n + 1)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (e.perfection p hE hX)).unit.app
        ((AlgebraicGeometry.Scheme.Modules.pullback (f.perfection p hX hY)).obj P))) := sorry

/-! ### E5: derived global sections -/
variable [∀ X : Scheme.{u}, HasDerivedCategory.{w} (Ab X)] [HasDerivedCategory.{w} AddCommGrpCat.{u}]

abbrev Gam (S : Scheme.{u}) : Ab S ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology S) AddCommGrpCat.{u}).obj (op ⊤)

instance (S : Scheme.{u}) : (Gam S).Additive := inferInstanceAs
  ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op ⊤) : Ab S ⥤ AddCommGrpCat.{u}).Additive)

/-- derived global sections -/
abbrev RG (S : Scheme.{u}) : DerivedCategory (Ab S) ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (Gam S).rightDerivedFunctor

example (S : Scheme.{u}) : (RG S).IsTriangulated := inferInstance

/-- `RΓ(Y, Rt_*) = RΓ(T, -)` -/
def RGcomp {S T : Scheme.{u}} (t : T ⟶ S) : R t ⋙ RG S ≅ RG T :=
  ((push t).rightDerivedFunctorCompIsoOfAdjunction (Gam S)
    ((Opens.map t.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)).symm ≪≫
    NatIso.rightDerivedFunctor (Iso.refl _)

end T3

/-! ### optional: comparison with Zariski cohomology -/
namespace Opt

/-- `F ↦ ULift ∘ F` on the universe-lifted space -/
def ulift (X : TopCat.{u}) : TopCat.{u + 1} := TopCat.of (ULift.{u + 1} X)

def uliftOpens (X : TopCat.{u}) : Opens (ulift X) ⥤ Opens X :=
  (show Monotone (Opens.comap ⟨ULift.up, continuous_uliftUp⟩ : Opens (ulift X) → Opens X) from
    fun _ _ h ↦ Opens.comap_mono _ h).functor

instance (X : TopCat.{u}) : (uliftOpens X).IsContinuous (Opens.grothendieckTopology (ulift X))
    (Opens.grothendieckTopology X) := sorry

instance (X : TopCat.{u}) : (Opens.grothendieckTopology X).HasSheafCompose
    AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance

def uliftSheaf (X : TopCat.{u}) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤
    Sheaf (Opens.grothendieckTopology (ulift X)) AddCommGrpCat.{u + 1} :=
  sheafCompose _ AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
    (uliftOpens X).sheafPushforwardContinuous AddCommGrpCat.{u + 1} _ _

/-- the universe lemma -/
def HUliftEquiv (X : TopCat.{u}) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n : ℕ) : Sheaf.H.{u} F n ≃+ Sheaf.H.{u + 1} ((uliftSheaf X).obj F) n := sorry

theorem HUliftEquiv_naturality (X : TopCat.{u})
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G) (n : ℕ)
    (x : Sheaf.H.{u} F n) : HUliftEquiv X G n (Sheaf.H.map φ n x) =
      Sheaf.H.map ((uliftSheaf X).map φ) n (HUliftEquiv X F n x) := sorry

end Opt

/-- v-cohomology of a bundle is Zariski cohomology -/
def PerfSite.bundleSheafHEquiv {p : ℕ} [Fact p.Prime] (X : PerfSite.Big.{u} p)
    (N : (ULiftHom.objDown X).obj.Modules) (hN : Scheme.Modules.isFiniteLocallyFree _ N) (n : ℕ) :
    (PerfSite.bundleSheaf X N hN).H n ≃+
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology N n := sorry
