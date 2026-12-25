import CechAlg3
import Cech3
import Tri3
import Edge3
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
import TauCeti.AlgebraicGeometry.Frobenius.Perfection
import TauCeti.Topology.Sheaves.Cohomology.Instances

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe w₁ w₂ w v₁ v₂ u₁ u₂ u
noncomputable section

/-! ## Units E1 (`Tri.lean`, `Tri3.lean`, `Edge3.lean`) and E2 (`Alg3.lean`) are proved -/

/-! ## Unit E4. Geometry of abstract blowup squares -/
namespace AlgebraicGeometry.IsAbstractBlowupSquare
variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

theorem hom_ext_of_disjoint (h : IsAbstractBlowupSquare e q f i) {T : Scheme.{u}} {a b : T ⟶ X}
    (hab : a ≫ f = b ≫ f) (hd : Disjoint (Set.range (a ≫ f)) (Set.range i)) : a = b := sorry

theorem exists_lift_of_disjoint (h : IsAbstractBlowupSquare e q f i) {T : Scheme.{u}} (t : T ⟶ Y)
    (hd : Disjoint (Set.range t) (Set.range i)) : ∃ s : T ⟶ X, s ≫ f = t := sorry

theorem exists_lift_of_valuationRing (h : IsAbstractBlowupSquare e q f i) (V : Type u) [CommRing V]
    [IsDomain V] [ValuationRing V] (b : Spec (.of V) ⟶ Y)
    (hb : b (⊥ : PrimeSpectrum V) ∉ Set.range i) : ∃ s : Spec (.of V) ⟶ X, s ≫ f = b := sorry

/-- a point with values in a field off the centre, lying over `T` and over `U`, factors through
`s ⁻¹ᵁ U` -/
theorem exists_ringHom (h : IsAbstractBlowupSquare e q f i) {V₀ : Y.Opens} (hV₀ : IsAffineOpen V₀)
    {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V₀) {T : Scheme.{u}} [IsAffine T]
    (s : T ⟶ X) (hT : ⊤ ≤ (s ≫ f) ⁻¹ᵁ V₀) {κ : Type u} [Field κ] (α : Γ(X, U) →+* κ)
    (β : Γ(T, ⊤) →+* κ)
    (hαβ : α.comp (f.appLE V₀ U hUV).hom = β.comp ((s ≫ f).appLE V₀ ⊤ hT).hom)
    {z : Γ(Y, V₀)} (hz : i.app V₀ z = 0) (hzα : α (f.appLE V₀ U hUV z) ≠ 0) :
    ∃ γ : Γ(T, s ⁻¹ᵁ U) →+* κ, γ.comp (s.app U).hom = α ∧
      γ.comp (T.presheaf.map (homOfLE le_top).op).hom = β := sorry

/-- the ideal of the exceptional divisor over an affine open -/
theorem ker_app (h : IsAbstractBlowupSquare e q f i) {V₀ : Y.Opens} (hV₀ : IsAffineOpen V₀)
    {U : X.Opens} (hU : IsAffineOpen U) (hUV : U ≤ f ⁻¹ᵁ V₀) :
    RingHom.ker (e.app U).hom = (RingHom.ker (i.app V₀).hom).map (f.appLE V₀ U hUV).hom := sorry

end AlgebraicGeometry.IsAbstractBlowupSquare

/-- sections over the preimage of an affine open under a morphism to a scheme separated over the
base -/
theorem AlgebraicGeometry.Scheme.Hom.closure_range_app_mul_eq_top {X Y T : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] {V₀ : Y.Opens} (hV₀ : IsAffineOpen V₀) {U : X.Opens} (hU : IsAffineOpen U)
    (hUV : U ≤ f ⁻¹ᵁ V₀) [IsAffine T] (s : T ⟶ X) (hT : ⊤ ≤ (s ≫ f) ⁻¹ᵁ V₀) :
    AddSubgroup.closure (Set.range fun x : Γ(X, U) × Γ(T, ⊤) ↦
      s.app U x.1 * T.presheaf.map (homOfLE le_top : s ⁻¹ᵁ U ⟶ ⊤).op x.2) = ⊤ := sorry

/-! ## Unit E3. Explicit Čech complexes: proved in `Cech3.lean`, `CechAlg3.lean`, except the following -/
namespace Cech3
open TauCeti

/-- the Čech differential of the structure sheaf is that of its additive presheaf -/
theorem cechD_eq_D {X : Scheme.{u}} {W : X.Opens} {A : Type u} [CommRing A] (r : A →+* Γ(X, W))
    {ι : Type u} (U : ι → X.Opens) (hU : ∀ j, U j ≤ W) (m : ℕ) (x : CC r U hU m) :
    cechD (X.presheaf ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) U m x =
      D r U hU m x := sorry

/-- the ideals of the sections vanishing on `E` -/
def cechIdeal {E X : Scheme.{u}} (e : E ⟶ X) {W : X.Opens} {A : Type u} [CommRing A]
    (r : A →+* Γ(X, W)) {ι : Type u} (U : ι → X.Opens) (hU : ∀ j, U j ≤ W) (I : Ideal A) :
    ∀ n, Ideal ((cechAlg r U hU).K n)
  | 0 => (⊤ : Ideal PUnit)
  | 1 => I
  | m + 2 => ⨅ σ, (RingHom.ker (e.app (⨅ k, U (σ k))).hom).comap (ev r U hU m σ)
end Cech3

/-! ## Unit E6. Affine base -/
namespace Affine3
open TauCeti Cech3
variable (p : ℕ) [Fact p.Prime] {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y}
  {i : Z ⟶ Y}

/-- before perfection -/
theorem exists_mem_d_eq_pow (h : IsAbstractBlowupSquare e q f i) {V₀ : Y.Opens}
    (hV₀ : IsAffineOpen V₀) (hp : (p : Γ(Y, V₀)) = 0) {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hUa : ∀ j, IsAffineOpen (U j)) (hU : ∀ j, U j ≤ f ⁻¹ᵁ V₀) (hUt : ⨆ j, U j = f ⁻¹ᵁ V₀) (n : ℕ)
    (x : (cechAlg (f.app V₀).hom U hU).K (n + 1))
    (hx : x ∈ (RingHom.ker (i.app V₀).hom).map (algebraMap _ _))
    (hdx : (cechAlg (f.app V₀).hom U hU).d (n + 1) x = 0) :
    ∃ (k : ℕ) (u : (cechAlg (f.app V₀).hom U hU).K n),
      u ∈ (RingHom.ker (i.app V₀).hom).map (algebraMap _ _) ∧
        (cechAlg (f.app V₀).hom U hU).d n u = x ^ p ^ k := sorry

theorem isPRadical_fromPerfection_app (X : Scheme.{u}) (hX : (p : Γ(X, ⊤)) = 0) (U : X.Opens)
    (hU : IsAffineOpen U) : IsPRadical ((X.fromPerfection p hX).app U).hom p := sorry

/-- after perfection -/
theorem exists_mem_d_eq (h : IsAbstractBlowupSquare e q f i) (hE : (p : Γ(E, ⊤)) = 0)
    (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) {V₀ : Y.Opens}
    (hV₀ : IsAffineOpen V₀) {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hUa : ∀ j, IsAffineOpen (U j)) (hUt : ⨆ j, U j = f ⁻¹ᵁ V₀)
    (hU' : ∀ j, X.fromPerfection p hX ⁻¹ᵁ U j ≤
      f.perfection p hX hY ⁻¹ᵁ Y.fromPerfection p hY ⁻¹ᵁ V₀) (n : ℕ) :
    let L := cechAlg ((f.perfection p hX hY).app (Y.fromPerfection p hY ⁻¹ᵁ V₀)).hom
      (fun j ↦ X.fromPerfection p hX ⁻¹ᵁ U j) hU'
    let J := cechIdeal (e.perfection p hE hX) ((f.perfection p hX hY).app (Y.fromPerfection p hY ⁻¹ᵁ V₀)).hom
      (fun j ↦ X.fromPerfection p hX ⁻¹ᵁ U j) hU'
      (RingHom.ker ((i.perfection p hZ hY).app (Y.fromPerfection p hY ⁻¹ᵁ V₀)).hom)
    ∀ z ∈ J (n + 1), L.d (n + 1) z = 0 → ∃ y ∈ J n, L.d n y = z := sorry
end Affine3

/-! ## Unit E5, definitions; `isExcisive_perfection` is unit E7 -/
namespace AlgebraicGeometry.Scheme.Modules
variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- `M ⟶ g_* g^* M` -/
abbrev res {S T : Scheme.{u}} (g : T ⟶ S) (M : S.Modules) :
    M ⟶ (pushforward g).obj ((pullback g).obj M) :=
  (pullbackPushforwardAdjunction g).unit.app M

/-- the identification `q^* i^* P ≅ e^* f^* P` -/
def squareIso (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pullback q).obj ((pullback i).obj P) ≅ (pullback e).obj ((pullback f).obj P) :=
  (pullbackComp q i).app P ≪≫ (pullbackCongr w.symm).app P ≪≫ ((pullbackComp e f).app P).symm

/-- the restriction `i_* i^* P ⟶ f_* e_* e^* f^* P` -/
def resSquare (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pushforward i).obj ((pullback i).obj P) ⟶
      (pushforward f).obj ((pushforward e).obj ((pullback e).obj ((pullback f).obj P))) :=
  (pushforward i).map (res q ((pullback i).obj P) ≫ (pushforward q).map (squareIso w P).hom) ≫
    (pushforwardComp q i).hom.app _ ≫ (pushforwardCongr w.symm).hom.app _ ≫
      (pushforwardComp e f).inv.app _

theorem res_comp_map_res (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    res f P ≫ (pushforward f).map (res e ((pullback f).obj P)) = res i P ≫ resSquare w P := sorry

/-- A commutative square satisfies excision with coefficients in `P` -/
structure IsExcisive (w : e ≫ f = q ≫ i) (P : Y.Modules) : Prop where
  epi_res_left : Epi (res e ((pullback f).obj P))
  epi_res_right : Epi (res i P)
  isPullback : IsPullback (res f P) (res i P)
    ((pushforward f).map (res e ((pullback f).obj P))) (resSquare w P)
  isZero_higherDirectImage : ∀ n : ℕ,
    IsZero ((f.higherDirectImage (n + 1)).obj (kernel (res e ((pullback f).obj P))))

theorem isExcisive_perfection (p : ℕ) [Fact p.Prime] (h : IsAbstractBlowupSquare e q f i)
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0)
    (w : e.perfection p hE hX ≫ f.perfection p hX hY = q.perfection p hE hZ ≫ i.perfection p hZ hY)
    {P : (Y.perfection p hY).Modules} (hP : Scheme.Modules.isFiniteLocallyFree _ P) :
    IsExcisive w P := sorry

/-! ## Unit E5, theorems. The long exact sequence -/

/-- `Hⁿ(P) ⟶ Hⁿ(X, f^* P) × Hⁿ(Z, i^* P)` -/
def cohomologyRes (f : X ⟶ Y) (i : Z ⟶ Y) (P : Y.Modules) (n : ℕ) :
    Cohomology P n →+ Cohomology ((pullback f).obj P) n × Cohomology ((pullback i).obj P) n :=
  (f.cohomologyPullback P n).prod (i.cohomologyPullback P n)

/-- `Hⁿ(X, f^* P) × Hⁿ(Z, i^* P) ⟶ Hⁿ(E, e^* f^* P)`, the difference -/
def cohomologyDiff (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ) :
    Cohomology ((pullback f).obj P) n × Cohomology ((pullback i).obj P) n →+
      Cohomology ((pullback e).obj ((pullback f).obj P)) n :=
  (e.cohomologyPullback _ n).comp (.fst _ _) -
    ((cohomologyMap (squareIso w P).hom n).comp (q.cohomologyPullback _ n)).comp (.snd _ _)

/-- the edge map `Hⁿ(S, g_* N) ⟶ Hⁿ(T, N)` -/
def cohomologyEdge {S T : Scheme.{u}} (g : T ⟶ S) (N : T.Modules) (n : ℕ) :
    Cohomology ((pushforward g).obj N) n →+ Cohomology N n :=
  (cohomologyMap ((pullbackPushforwardAdjunction g).counit.app N) n).comp
    (g.cohomologyPullback _ n)

theorem cohomologyEdge_cohomologyMap_res {S T : Scheme.{u}} (g : T ⟶ S) (M : S.Modules) (n : ℕ)
    (x : Cohomology M n) :
    cohomologyEdge g ((pullback g).obj M) n (cohomologyMap (res g M) n x) =
      g.cohomologyPullback M n x := sorry

theorem cohomologyEdge_bijective {S T : Scheme.{u}} (g : T ⟶ S) (N : T.Modules)
    (hN : ∀ n : ℕ, IsZero ((g.higherDirectImage (n + 1)).obj N)) (n : ℕ) :
    Function.Bijective (cohomologyEdge g N n) := sorry

/-- the map of kernels `ker(P ⟶ i_* i^* P) ⟶ f_* ker(f^* P ⟶ e_* e^* f^* P)`, by adjunction -/
def kernelComparison (w : e ≫ f = q ≫ i) (P : Y.Modules) :
    (pullback f).obj (kernel (res i P)) ⟶ kernel (res e ((pullback f).obj P)) :=
  kernel.lift _ ((pullback f).map (kernel.ι (res i P)))
    (((pullbackPushforwardAdjunction f).homEquiv _ _).injective (by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp,
        Functor.map_zero, comp_zero]
      refine ((pullbackPushforwardAdjunction f).unit.naturality_assoc (kernel.ι (res i P))
        _).symm.trans ?_
      exact (congrArg (kernel.ι (res i P) ≫ ·) (res_comp_map_res w P)).trans (by
        rw [kernel.condition_assoc, zero_comp])))

/-- two ways to `E`: the edge maps are compatible with the restriction from `Z` to `E` -/
theorem cohomologyEdge_resSquare (w : e ≫ f = q ≫ i) (P : Y.Modules) (n : ℕ)
    (x : Cohomology ((pushforward i).obj ((pullback i).obj P)) n) :
    cohomologyMap (squareIso w P).hom n (q.cohomologyPullback _ n (cohomologyEdge i _ n x)) =
      cohomologyEdge e _ n (cohomologyMap
        (((pullbackPushforwardAdjunction f).homEquiv _ _).symm (resSquare w P)) n
          (f.cohomologyPullback _ n x)) := sorry

theorem kernelComparison_bijective {w : e ≫ f = q ≫ i} {P : Y.Modules} (h : IsExcisive w P)
    (n : ℕ) : Function.Bijective ((cohomologyMap (kernelComparison w P) n).comp
      (f.cohomologyPullback (kernel (res i P)) n)) := sorry

/-- the connecting map -/
def excisionδ [IsClosedImmersion e] {w : e ≫ f = q ≫ i} {P : Y.Modules} (h : IsExcisive w P)
    (n : ℕ) : Cohomology ((pullback e).obj ((pullback f).obj P)) n →+ Cohomology P (n + 1) :=
  have := h.epi_res_left
  have hS : (ShortComplex.mk _ _ (kernel.condition (res e ((pullback f).obj P)))).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  (cohomologyMap (kernel.ι (res i P)) (n + 1)).comp <|
    (AddEquiv.ofBijective _ (kernelComparison_bijective h (n + 1))).symm.toAddMonoidHom.comp <|
      (cohomologyδ hS n (n + 1) rfl).comp
        (AddEquiv.ofBijective _ (cohomologyEdge_bijective e ((pullback e).obj ((pullback f).obj P))
          (e.isZero_higherDirectImage_succ_of_isClosedImmersion _) n)).symm.toAddMonoidHom

section LES
variable [IsClosedImmersion e] [IsClosedImmersion i] {w : e ≫ f = q ≫ i} {P : Y.Modules}
  (h : IsExcisive w P)
include h

theorem cohomologyRes_zero_injective : Function.Injective (cohomologyRes f i P 0) := sorry

theorem exact_cohomologyRes_cohomologyDiff (n : ℕ) :
    Function.Exact (cohomologyRes f i P n) (cohomologyDiff w P n) := sorry

theorem exact_cohomologyDiff_excisionδ (n : ℕ) :
    Function.Exact (cohomologyDiff w P n) (excisionδ h n) := sorry

theorem exact_excisionδ_cohomologyRes (n : ℕ) :
    Function.Exact (excisionδ h n) (cohomologyRes f i P (n + 1)) := sorry

theorem excisionδ_naturality {P' : Y.Modules} (h' : IsExcisive w P') (a : P ⟶ P') (n : ℕ)
    (x : Cohomology ((pullback e).obj ((pullback f).obj P)) n) :
    excisionδ h' n (cohomologyMap ((pullback e).map ((pullback f).map a)) n x) =
      cohomologyMap a (n + 1) (excisionδ h n x) := sorry
end LES

/-! ## Unit E8. Derived categories -/
open DerivedCategory Pretriangulated

/-- abelian sheaves on (the space of) a scheme -/
abbrev Ab (X : Scheme.{u}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

abbrev ab (X : Scheme.{u}) : X.Modules ⥤ Ab X := SheafOfModules.toSheaf X.ringCatSheaf

abbrev push {X Y : Scheme.{u}} (f : X ⟶ Y) : Ab X ⥤ Ab Y :=
  (Opens.map f.base).sheafPushforwardContinuous AddCommGrpCat.{u} _ _

/-- sections over an open -/
abbrev Sec {X : Scheme.{u}} (V : X.Opens) : Ab X ⥤ AddCommGrpCat.{u} :=
  (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op V)

instance {X : Scheme.{u}} (V : X.Opens) : (Sec V).Additive := inferInstanceAs
  ((sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op V) : Ab X ⥤ AddCommGrpCat.{u}).Additive)

variable [∀ X : Scheme.{u}, HasDerivedCategory.{w} (Ab X)] [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- vanishing of higher direct images passes to abelian sheaves -/
theorem isZero_rightDerived_push (f : X ⟶ Y) (M : X.Modules) (n : ℕ)
    (h : IsZero ((f.higherDirectImage n).obj M)) :
    IsZero (((push f).rightDerived n).obj ((ab X).obj M)) := sorry

/-- the natural transformation of right derived functors induced by `α` -/
def derivedNatTrans {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [TauCeti.HasKInjectiveResolutions C] [Category* D] [Abelian D] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    F.rightDerivedFunctor ⟶ G.rightDerivedFunctor :=
  Functor.whiskerLeft (TauCeti.kInjectiveReplacement C)
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory α (.up ℤ)) Qh)

theorem derivedNatTrans_commShift {C D : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    [TauCeti.HasKInjectiveResolutions C] [Category* D] [Abelian D] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) :
    NatTrans.CommShift (derivedNatTrans α) ℤ := sorry

/-- the triangle on `Y`, with one derived functor -/
theorem IsExcisive.existsUnique_distinguished {w : e ≫ f = q ≫ i} {P : Y.Modules}
    (h : IsExcisive w P) :
    ∃! δ, Triangle.mk (E1.mvU (push f) ((ab Y).map (res f P)) ((ab Y).map (res i P)))
      (E1.mvV (push f) ((ab X).map (res e ((pullback f).obj P))) ((ab Y).map (resSquare w P))) δ ∈
        distTriang (DerivedCategory (Ab Y)) := sorry

/-- `RΓ(V, M)` -/
def RΓ {X : Scheme.{u}} (V : X.Opens) (M : X.Modules) : DerivedCategory AddCommGrpCat.{u} :=
  (Sec V).rightDerivedFunctor.obj ((singleFunctor _ 0).obj ((ab X).obj M))

def RΓmap {X : Scheme.{u}} (V : X.Opens) {M N : X.Modules} (a : M ⟶ N) : RΓ V M ⟶ RΓ V N :=
  (Sec V).rightDerivedFunctor.map ((singleFunctor _ 0).map ((ab X).map a))

/-- edge map `RΓ(V, g_* N) ⟶ RΓ(g⁻¹ V, N)` -/
def RΓedge {S T : Scheme.{u}} (g : T ⟶ S) (V : S.Opens) (N : T.Modules) :
    RΓ V ((pushforward g).obj N) ⟶ RΓ (g ⁻¹ᵁ V) N :=
  (Sec V).rightDerivedFunctor.map (((push g).rightDerivedFunctorSingleUnit 0).app ((ab T).obj N)) ≫
    ((push g).rightDerivedFunctorCompIsoOfAdjunction (Sec V)
      ((Opens.map g.base).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _)).inv.app _

/-- pullback `RΓ(V, M) ⟶ RΓ(g⁻¹ V, g^* M)` -/
def RΓpullback {S T : Scheme.{u}} (g : T ⟶ S) (V : S.Opens) (M : S.Modules) :
    RΓ V M ⟶ RΓ (g ⁻¹ᵁ V) ((pullback g).obj M) :=
  RΓmap V (res g M) ≫ RΓedge g V _

/-- restriction to a smaller open -/
def RΓres {X : Scheme.{u}} {V V' : X.Opens} (hV : V ≤ V') (M : X.Modules) : RΓ V' M ⟶ RΓ V M :=
  (derivedNatTrans ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (homOfLE hV).op)).app ((singleFunctor _ 0).obj ((ab X).obj M))

/-- functoriality of the edge map -/
theorem RΓedge_comp {S T R : Scheme.{u}} (b : T ⟶ S) (a : R ⟶ T) (V : S.Opens) (N : R.Modules) :
    RΓedge b V ((pushforward a).obj N) ≫ RΓedge a (b ⁻¹ᵁ V) N = RΓedge (a ≫ b) V N := sorry

theorem isIso_RΓedge {S T : Scheme.{u}} (g : T ⟶ S) [IsClosedImmersion g] (V : S.Opens)
    (N : T.Modules) : IsIso (RΓedge g V N) := sorry

/-- **Excision in `D(Ab)`**, over every open, with its naturality in `P` and in the open. -/
theorem exists_distinguished_RΓ [IsClosedImmersion e] [IsClosedImmersion i] (w : e ≫ f = q ≫ i) :
    ∃ δ : ∀ (P : Y.Modules) (_ : IsExcisive w P) (V : Y.Opens),
        RΓ (e ⁻¹ᵁ f ⁻¹ᵁ V) ((pullback e).obj ((pullback f).obj P)) ⟶ (RΓ V P)⟦(1 : ℤ)⟧,
      (∀ P hP V, Triangle.mk
        (biprod.lift (RΓpullback f V P) (RΓpullback i V P))
        (biprod.desc (RΓpullback e (f ⁻¹ᵁ V) ((pullback f).obj P))
          (-(RΓpullback q (i ⁻¹ᵁ V) ((pullback i).obj P) ≫
            RΓres (V' := q ⁻¹ᵁ i ⁻¹ᵁ V) (V := e ⁻¹ᵁ f ⁻¹ᵁ V)
              (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w]) _ ≫
              RΓmap _ (squareIso w P).hom)))
        (δ P hP V) ∈ distTriang (DerivedCategory AddCommGrpCat.{u})) ∧
      (∀ P P' hP hP' V (a : P ⟶ P'), RΓmap _ ((pullback e).map ((pullback f).map a)) ≫ δ P' hP' V =
        δ P hP V ≫ (RΓmap V a)⟦(1 : ℤ)⟧') ∧
      ∀ P hP V V' (hV : V ≤ V'), RΓres (e.preimage_mono (f.preimage_mono hV)) _ ≫ δ P hP V =
        δ P hP V' ≫ (RΓres hV P)⟦(1 : ℤ)⟧' := sorry


/-- **[BS17, Lemma 4.6 (i)] in `D(Ab)`**: the fibre sequence for an abstract blowup square of
schemes of characteristic `p` and a vector bundle `P` on `Y_perf`; no finiteness hypothesis. -/
theorem excision_perfection (p : ℕ) [Fact p.Prime] (h : IsAbstractBlowupSquare e q f i)
    (hE : (p : Γ(E, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0)
    (w : e.perfection p hE hX ≫ f.perfection p hX hY = q.perfection p hE hZ ≫ i.perfection p hZ hY)
    {P : (Y.perfection p hY).Modules} (hP : Scheme.Modules.isFiniteLocallyFree _ P)
    (V : (Y.perfection p hY).Opens) :
    ∃ δ, Triangle.mk
      (biprod.lift (RΓpullback (f.perfection p hX hY) V P) (RΓpullback (i.perfection p hZ hY) V P))
      (biprod.desc (RΓpullback (e.perfection p hE hX) (f.perfection p hX hY ⁻¹ᵁ V) _)
        (-(RΓpullback (q.perfection p hE hZ) (i.perfection p hZ hY ⁻¹ᵁ V) _ ≫
          RΓres (V' := q.perfection p hE hZ ⁻¹ᵁ i.perfection p hZ hY ⁻¹ᵁ V)
            (V := e.perfection p hE hX ⁻¹ᵁ f.perfection p hX hY ⁻¹ᵁ V)
            (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, w]) _ ≫
            RΓmap _ (squareIso w P).hom)))
      δ ∈ distTriang (DerivedCategory AddCommGrpCat.{u}) := sorry

end AlgebraicGeometry.Scheme.Modules
