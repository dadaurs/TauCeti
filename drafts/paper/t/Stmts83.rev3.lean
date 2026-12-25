import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Descent
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
import TauCeti.RingTheory.WittVector.Quotient
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.AugmentedBaseLocus
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import TauCeti.RingTheory.Filtration.Demazure.DeterminantLine
import TauCeti.RingTheory.Filtration.AssociatedGraded
import TauCeti.RingTheory.RingHom.VCover.Pi
import TauCeti.RingTheory.WittVector.IsogenyCokernel
import TauCeti.RingTheory.WittVector.ExactType
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# Statements of the units of `paper/PLAN.md`, revision 3 (Theorem 8.3 of Bhatt–Scholze)

Scratch file: every proof is `sorry`. Definitions without `sorry` are meant literally.
-/

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TensorProduct Finset MonoidalCategory
open TauCeti.AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ## R0. Modules on functors of perfect rings -/

/-- Perfect rings in which `p = 0`. -/
abbrev PerfAlg (p : ℕ) := (isPerfectFpAlgebra.{u} p).FullSubcategory

instance (A : PerfAlg.{u} p) : PerfectRing A.obj p := (isPerfectFpAlgebra_iff.mp A.property).1

/-- The coefficient ring `(A, x) ↦ A` on the category of points of `F`. -/
abbrev pointRing (F : PerfAlg.{u} p ⥤ Type u) : (F.Elementsᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u} :=
  unopUnop _ ⋙ Functor.Elements.π F ⋙ ObjectProperty.ι _

/-- Modules on a functor: an `A`-module for each point over `A`, and semilinear maps. -/
abbrev PointModule (F : PerfAlg.{u} p ⥤ Type u) :=
  PresheafOfModules.{u} (pointRing F ⋙ forget₂ CommRingCat RingCat)

namespace PointModule

variable {F G : PerfAlg.{u} p ⥤ Type u}

/-- The value at a point. -/
abbrev value (M : PointModule F) {A : PerfAlg.{u} p} (x : F.obj A) : ModuleCat.{u} A.obj :=
  M.obj (op (op (F.elementsMk A x)))

/-- The transition map along `f : A ⟶ B` with `F(f) x = y`. -/
noncomputable def restrict (M : PointModule F) {A B : PerfAlg.{u} p} (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) :
    M.value x ⟶ (ModuleCat.restrictScalars f.hom.hom).obj (M.value y) :=
  M.map (X := op (op (F.elementsMk A x))) (Y := op (op (F.elementsMk B y)))
    (Functor.Elements.homMk (x := F.elementsMk A x) (y := F.elementsMk B y) f h).op.op

/-- The transition maps are base changes. -/
def IsCartesian (M : PointModule F) : Prop :=
  ∀ ⦃A B : PerfAlg.{u} p⦄ (f : A ⟶ B) (x : F.obj A) (y : F.obj B) (h : F.map f x = y),
    IsIso (((ModuleCat.extendRestrictScalarsAdj f.hom.hom).homEquiv _ _).symm (M.restrict f h))

/-- Finite projective values of rank `r`, compatible with base change. -/
structure IsVectorBundle (M : PointModule F) (r : ℕ) : Prop where
  isCartesian : M.IsCartesian
  finite {A : PerfAlg.{u} p} (x : F.obj A) : Module.Finite A.obj (M.value x)
  projective {A : PerfAlg.{u} p} (x : F.obj A) : Module.Projective A.obj (M.value x)
  rank {A : PerfAlg.{u} p} (x : F.obj A) (q : PrimeSpectrum A.obj) :
    Module.rankAtStalk (R := A.obj) (M.value x) q = r

/-- Pullback along a map of functors. -/
noncomputable abbrev pullback (η : F ⟶ G) : PointModule G ⥤ PointModule F :=
  PresheafOfModules.pushforward (F := (NatTrans.mapElements η).op) (𝟙 _)

/-- Pullback is compatible with composition. -/
noncomputable def pullbackComp {H : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) (θ : G ⟶ H) :
    pullback (η ≫ θ) ≅ pullback θ ⋙ pullback η := sorry

omit [Fact p.Prime] in
theorem nonempty_pullback_iso_of_iso {H K : PerfAlg.{u} p ⥤ Type u} (j : F ≅ G) (e : G ≅ H)
    (ι : G ⟶ K) (L : PointModule H) (D : PointModule K)
    (h : Nonempty ((pullback e.hom).obj L ≅ (pullback ι).obj D)) :
    Nonempty ((pullback (j ≪≫ e).hom).obj L ≅ (pullback (j.hom ≫ ι)).obj D) :=
  h.map fun f ↦ (pullbackComp j.hom e.hom).app L ≪≫ (pullback j.hom).mapIso f ≪≫
    ((pullbackComp j.hom ι).app D).symm

/-- The value of a global section at a point. -/
def eval {M : PointModule F} (s : M.sections) {A : PerfAlg.{u} p} (x : F.obj A) : M.value x :=
  s.eval (op (op (F.elementsMk A x)))

end PointModule

/-- Local determination: a section of a vector bundle over `A` that vanishes at all maps to perfect
fields is zero. -/
theorem PointModule.IsVectorBundle.eq_of_forall_perfectField {F : PerfAlg.{u} p ⥤ Type u}
    {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r) {A : PerfAlg.{u} p} (x : F.obj A)
    (s t : M.value x)
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K),
      M.restrict φ (rfl : F.map φ x = _) s = M.restrict φ rfl t) : s = t := sorry

/-- Descent of elements along a finite family which is jointly a v-cover. -/
theorem PointModule.IsVectorBundle.existsUnique_restrict_eq {F : PerfAlg.{u} p ⥤ Type u}
    {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r) {A : PerfAlg.{u} p} (x : F.obj A)
    {κ : Type} [_root_.Finite κ] {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (s : ∀ k, M.value (F.map (f k) x))
    (hs : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C) (h : f k ≫ g₁ = f l ≫ g₂),
      M.restrict (y := F.map (f k ≫ g₁) x) g₁ (by simp) (s k) =
        M.restrict (y := F.map (f k ≫ g₁) x) g₂ (by rw [h]; simp) (s l)) :
    ∃! t : M.value x, ∀ k, M.restrict (f k) rfl t = s k := sorry

/-! ## R1. A v-cover by a product of perfect valuation rings -/

theorem exists_isVCover_pi_valuationRing (A : Type u) [CommRing A] [PerfectRing A p]
    (hA : (p : A) = 0) :
    ∃ (ι : Type u) (V : ι → Type u) (_ : ∀ i, CommRing (V i)) (_ : ∀ i, IsDomain (V i))
      (_ : ∀ i, ValuationRing (V i)) (_ : ∀ i, CharP (V i) p) (_ : ∀ i, PerfectRing (V i) p)
      (f : A →+* ∀ i, V i), f.IsVCover := sorry

/-! ## L0. Finite unions of Schubert bounds -/

namespace AffineGrassmannian

open ProjectiveLattice

variable {n : ℕ}

/-- The lattices over `A`: the values of `perfectWittLatticeFunctor p n`, in a form in which the
order and the membership are found by instance search. -/
abbrev WittLattice (n : ℕ) (A : PerfAlg.{u} p) : Type u :=
  ProjectiveLattice (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))
    (Fin n → Localization.Away (p : 𝕎 A.obj))

/-- The lattices whose type at every perfect field is at most a member of `S`. -/
def wittTypeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
    ∃ μ ∈ S, (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ}
  map := sorry

/-- The Schubert bound on perfect rings, the functor of Theorem 8.3. -/
noncomputable abbrev perfectSchubertFunctor (p : ℕ) [Fact p.Prime] (n : ℕ) (μ : Fin n → ℕ) :
    PerfAlg.{u} p ⥤ Type u :=
  ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
    (schubertWittLatticeSubfunctor p n μ).toFunctor

theorem mem_wittTypeSubfunctor_singleton_iff {μ : Fin n → ℕ} {A : PerfAlg.{u} p}
    {Λ : WittLattice n A} :
    Λ ∈ (wittTypeSubfunctor p n {μ}).obj A ↔
      Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj
        ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A) := sorry

/-- The order on types used throughout: equal totals and `∑ min k μ ≤ ∑ min k ν`. -/
def TypeLE (ν μ : Fin n → ℕ) : Prop :=
  ∑ i, ν i = ∑ i, μ i ∧ ∀ k, ∑ i, min k (μ i) ≤ ∑ i, min k (ν i)

/-- The antitone types below a member of `S`; a finite set if `S` is finite. -/
def lowerTypes (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) := {ν | Antitone ν ∧ ∃ μ ∈ S, TypeLE ν μ}

theorem finite_lowerTypes {S : Set (Fin n → ℕ)} (hS : S.Finite) : (lowerTypes S).Finite := sorry

theorem TypeLE.refl (μ : Fin n → ℕ) : TypeLE μ μ := ⟨rfl, fun _ ↦ le_rfl⟩

theorem TypeLE.trans {μ ν ρ : Fin n → ℕ} (h : TypeLE μ ν) (h' : TypeLE ν ρ) : TypeLE μ ρ :=
  ⟨h.1.trans h'.1, fun k ↦ (h'.2 k).trans (h.2 k)⟩

theorem TypeLE.antisymm_of_antitone {μ ν : Fin n → ℕ} (hμ : Antitone μ) (hν : Antitone ν)
    (h : TypeLE μ ν) (h' : TypeLE ν μ) : μ = ν := sorry

theorem wittTypeSubfunctor_lowerTypes (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n (lowerTypes S) = wittTypeSubfunctor p n S := sorry

/-- Membership can be tested on a family that is jointly surjective on spectra (descent). -/
theorem mem_wittTypeSubfunctor_of_isVCover {S : Set (Fin n → ℕ)} {A : PerfAlg.{u} p}
    {κ : Type} [_root_.Finite κ] {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) {Λ : WittLattice n A}
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := sorry

/-- The type does not change under extension of perfect fields. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_map_iff {K K' : Type u} [Field K] [CharP K p]
    [PerfectRing K p] [Field K'] [CharP K' p] [PerfectRing K' p] (φ : K →+* K') (μ : Fin n → ℕ)
    (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      Λ.HasQuotientTypeLE μ := sorry

/-! ## L1. Chains of lattices and the resolution as a functor -/

/-- `Λ' ⊆ Λ` with `p Λ ⊆ Λ'` and `Λ ⧸ Λ'` finite projective of rank `r` over `W(A) ⧸ p = A`. -/
structure IsModification {A : PerfAlg.{u} p} (r : ℕ)
    (Λ Λ' : WittLattice n A) : Prop where
  le : Λ' ≤ Λ
  smul_mem : ∀ v ∈ Λ, (p : 𝕎 A.obj) • v ∈ Λ'
  projective : Module.Projective (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
    ((𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}) ⊗[𝕎 A.obj] RelQuotient Λ Λ')
  rank : ∀ q, Module.rankAtStalk (R := 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
    ((𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}) ⊗[𝕎 A.obj] RelQuotient Λ Λ') q = r

theorem IsModification.map {A B : PerfAlg.{u} p} (f : A ⟶ B) {r : ℕ}
    {Λ Λ' : WittLattice n A} (h : IsModification r Λ Λ') :
    IsModification r ((perfectWittLatticeFunctor p n).map f Λ)
      ((perfectWittLatticeFunctor p n).map f Λ') := sorry

/-- A chain of type `μ`: the `i`-th step has rank `#{j | i < μ j}`. -/
def IsDemazureChain (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    (c : ℕ → WittLattice n A) : Prop :=
  ∀ i, IsModification #{j | i < μ j} (c i) (c (i + 1))

/-- The resolution: chains of type `μ` which start at the standard lattice. -/
noncomputable def demazureResolution (p : ℕ) [Fact p.Prime] (n : ℕ) (μ : Fin n → ℕ) : PerfAlg.{u} p ⥤ Type u where
  obj A := {c : ℕ → WittLattice n A //
    c 0 = standard _ _ _ ∧ IsDemazureChain μ c}
  map f := ↾fun c ↦ ⟨fun i ↦ (perfectWittLatticeFunctor p n).map f (c.val i), sorry⟩
  map_id := sorry
  map_comp := sorry

/-- The last lattice of a chain. -/
noncomputable def demazureResolutionEnd (μ : Fin n → ℕ) :
    demazureResolution.{u} p n μ ⟶ perfectWittLatticeFunctor p n where
  app A := ↾fun c ↦ c.val (univ.sup μ)
  naturality := sorry

/-- Chains from `Λ₀` to `Λ` are the Demazure filtrations of `Λ₀ ⧸ Λ`. -/
noncomputable def demazureChainEquiv (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    {Λ₀ Λ : WittLattice n A} (h : Λ ≤ Λ₀) :
    {c : ℕ → WittLattice n A //
      c 0 = Λ₀ ∧ IsDemazureChain μ c ∧ c (univ.sup μ) = Λ} ≃
        (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ (RelQuotient Λ₀ Λ) := sorry

theorem mk_mem_demazureChainEquiv_N_iff (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    {Λ₀ Λ : WittLattice n A} (h : Λ ≤ Λ₀)
    (c : {c : ℕ → WittLattice n A //
      c 0 = Λ₀ ∧ IsDemazureChain μ c ∧ c (univ.sup μ) = Λ}) (i : ℕ) (x : Λ₀.toSubmodule) :
    (Submodule.Quotient.mk x : RelQuotient Λ₀ Λ) ∈ (demazureChainEquiv μ h c).N i ↔
      (x : Fin n → _) ∈ c.val i := sorry

/-- The end of a chain of type `μ` lies in `Gr_{≤μ}`. -/
theorem demazureResolutionEnd_mem (μ : Fin n → ℕ) {A : PerfAlg.{u} p}
    (c : (demazureResolution p n μ).obj A) :
    (demazureResolutionEnd μ).app A c ∈ (wittTypeSubfunctor p n {μ}).obj A := sorry

/-! ## L2. Reductions, modifications and graded pieces as modules on functors -/

/-- The reduction `Λ ⧸ p Λ`, as a module on the functor of lattices. -/
noncomputable def latticeReduction (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (perfectWittLatticeFunctor.{u} p n) := sorry

/-- The projection `Λ → Λ ⧸ p Λ`. -/
noncomputable def latticeReductionMk {A : PerfAlg.{u} p}
    (Λ : WittLattice n A) :
    Λ.toSubmodule →ₛₗ[(WittVector.constantCoeff : 𝕎 A.obj →+* A.obj)]
      (latticeReduction p n).value Λ := sorry

theorem latticeReductionMk_surjective {A : PerfAlg.{u} p}
    (Λ : WittLattice n A) :
    Function.Surjective (latticeReductionMk Λ) := sorry

theorem latticeReductionMk_eq_zero_iff {A : PerfAlg.{u} p}
    (Λ : WittLattice n A) (x : Λ.toSubmodule) :
    latticeReductionMk Λ x = 0 ↔ ∃ y ∈ Λ, (x : Fin n → _) = (p : 𝕎 A.obj) • y := sorry

theorem isVectorBundle_latticeReduction :
    (latticeReduction.{u} p n).IsVectorBundle n := sorry

/-- Modifications of rank `r` are the quotients of rank `r` of the reduction. -/
noncomputable def modificationEquiv {A : PerfAlg.{u} p} (r : ℕ)
    (Λ : WittLattice n A) :
    {Λ' // IsModification r Λ Λ'} ≃
      Module.Grassmannian A.obj ((latticeReduction p n).value Λ) r := sorry

theorem latticeReductionMk_mem_modificationEquiv_iff {A : PerfAlg.{u} p} (r : ℕ)
    (Λ : WittLattice n A) (Λ' : {Λ' // IsModification r Λ Λ'})
    (x : Λ.toSubmodule) :
    latticeReductionMk Λ x ∈ (modificationEquiv r Λ Λ').toSubmodule ↔
      (x : Fin n → _) ∈ Λ'.val := sorry

/-- The `i`-th lattice of the chain. -/
noncomputable def demazureResolutionStep (μ : Fin n → ℕ) (i : ℕ) :
    demazureResolution.{u} p n μ ⟶ perfectWittLatticeFunctor p n where
  app A := ↾fun c ↦ c.val i
  naturality := sorry

/-- The `i`-th graded piece `c i ⧸ c (i + 1)` on the resolution. -/
noncomputable def demazureGraded (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) :
    PointModule (demazureResolution.{u} p n μ) := sorry

theorem isVectorBundle_demazureGraded (μ : Fin n → ℕ) (i : ℕ) :
    (demazureGraded.{u} p μ i).IsVectorBundle #{j | i < μ j} := sorry

/-- The projection `c i ⧸ p → c i ⧸ c (i + 1)`. -/
noncomputable def demazureGradedMk (μ : Fin n → ℕ) (i : ℕ) :
    (PointModule.pullback (demazureResolutionStep.{u} μ i)).obj (latticeReduction p n) ⟶
      demazureGraded p μ i := sorry

theorem demazureGradedMk_app_surjective_and_ker (μ : Fin n → ℕ) (i : ℕ) {A : PerfAlg.{u} p}
    (c : (demazureResolution p n μ).obj A) :
    Function.Surjective
      ((demazureGradedMk μ i).app (op (op ((demazureResolution p n μ).elementsMk A c)))) ∧
    ∀ x : (c.val i).toSubmodule,
      (demazureGradedMk μ i).app (op (op ((demazureResolution p n μ).elementsMk A c)))
        (latticeReductionMk (c.val i) x) = 0 ↔ (x : Fin n → _) ∈ c.val (i + 1) := sorry

/-- The determinant of the `i`-th graded piece. -/
noncomputable abbrev demazureGradedDet (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) :
    PointModule (demazureResolution.{u} p n μ) :=
  (PresheafOfModulesOfCommRing.exteriorPower #{j | i < μ j}).obj (demazureGraded p μ i)

/-- Optional, not used for Theorem 8.3: the fibres of the resolution are the functors
`wittDemazureFunctor` of the library. In particular, for `A → B`, the functor of `W(A)ⁿ ⧸ Λ` on
`B`-algebras is the functor of `W(B)ⁿ ⧸ Λ_B`. -/
theorem nonempty_wittDemazureFunctor_equiv (μ : Fin n → ℕ) {A : PerfAlg.{u} p} (Λ : WittLattice n A)
    (hΛ : Λ ≤ standard _ _ _) (T : PerfAlg.{u} p) (φ : A ⟶ T)
    (S : (CommAlgCat.isPerfectFpAlgebra.{u} (R := A.obj) p).FullSubcategory)
    (e : S.obj ≃+* T.obj) (he : ∀ a, e (algebraMap A.obj S.obj a) = φ.hom.hom a) :
    Nonempty ((wittDemazureFunctor p μ (RelQuotient (standard _ _ _) Λ)).obj S ≃
      {c : (demazureResolution p n μ).obj T //
        (demazureResolutionEnd μ).app T c = (perfectWittLatticeFunctor p n).map φ Λ}) := sorry

end AffineGrassmannian

/-! ## A3. Saturated filtrations over a product of valuation rings -/

/-- `W(A) → W(S)` keeps `(p)` injective, because `p` is regular on `W(S)`. -/
theorem injective_lTensor_span_natCast_wittVector {A S : Type*} [CommRing A] [CommRing S]
    [IsReduced S] (hS : (p : S) = 0) [Algebra (𝕎 A) (𝕎 S)] :
    Function.Injective ((Ideal.span {(p : 𝕎 A)}).subtype.lTensor (𝕎 S)) := sorry

/-- Demazure filtrations over the fraction fields `K i` of perfect valuation rings `V i` extend to
the product `∏ V i`. -/
theorem exists_demazureFiltration_pi_valuationRing {ι : Type u} (V K : ι → Type u)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CharP (V i) p]
    [∀ i, PerfectRing (V i) p] [∀ i, Field (K i)] [∀ i, Algebra (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)] [∀ i, CharP (K i) p] [∀ i, PerfectRing (K i) p]
    [∀ i, Algebra (𝕎 (∀ i, V i)) (𝕎 (K i))]
    (halg : ∀ i, algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)) =
      WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
    {Q : Type u} [AddCommGroup Q] [Module (𝕎 (∀ i, V i)) Q]
    (hQ : Module.IsFPD (𝕎 (∀ i, V i)) Q 1)
    (htors : Module.IsTorsion' Q (Submonoid.powers (p : 𝕎 (∀ i, V i))))
    {κ : Type*} [Fintype κ] {μ : κ → ℕ}
    (F : ∀ i, ((Ideal.span {(p : 𝕎 (∀ i, V i))}).map
      (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)))).DemazureFiltration μ
        (𝕎 (K i) ⊗[𝕎 (∀ i, V i)] Q)) :
    ∃ G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q,
      ∀ i, G.baseChange (𝕎 (K i))
        (injective_lTensor_span_natCast_wittVector (CharP.cast_eq_zero (K i) p)) = F i := sorry

/-! ## A4. The first step of a filtration over a discrete valuation ring -/

/-- For `M` of type `ν` and `𝔪 M ⊆ P`, with `M ⧸ P` of length `#{j | 0 < μ j}`, there is a Demazure
filtration of type `μ - 1` on `P` iff the subspace `P ⧸ 𝔪 M` of `M ⧸ 𝔪 M` meets the kernels of
`ϖ ^ k : M ⧸ 𝔪 M → 𝔪 ^ k M ⧸ 𝔪 ^ (k + 1) M` in large enough subspaces. -/
theorem nonempty_demazureFiltration_sub_one_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {M : Type*} [AddCommGroup M] [Module R M] {κ κ' : Type*}
    [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}
    (f : M ≃ₗ[R] ∀ l, R ⧸ IsLocalRing.maximalIdeal R ^ ν l) (hsum : ∑ j, μ j = ∑ l, ν l)
    {ϖ : R} (hϖ : Irreducible ϖ) (P : Submodule R M)
    (hP : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ≤ P)
    (hlen : Module.length R (M ⧸ P) = #{j | 0 < μ j}) :
    Nonempty ((IsLocalRing.maximalIdeal R).DemazureFiltration (μ - 1) P) ↔
      ∀ k, ((∑ j, min k (μ j - 1) + ∑ l, (ν l - k) + #{l | 0 < ν l} : ℕ) : ℕ∞) ≤
        (∑ j, μ j + #{l | k < ν l} : ℕ) +
          Module.length R (↥(P ⊓ (IsLocalRing.maximalIdeal R ^ (k + 1) • (⊤ : Submodule R M)).comap
            (ϖ ^ k • LinearMap.id)) ⧸
              (IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)).comap (Submodule.subtype _)) :=
  sorry

/-! ## A5. Pencils in an incidence locus -/

/-- Two distinct points of the locus `dim (F ∩ C m) ≥ a m` are joined through a pencil that stays in
the locus and whose other end is closer to the second point. -/
theorem exists_pencil {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {C : ℕ → Submodule K V} (hC : Monotone C) (hCtop : ∃ m, C m = ⊤) (a : ℕ → ℕ)
    {F F' : Submodule K V}
    (hdim : Module.finrank K F = Module.finrank K F') (hne : F ≠ F')
    (hF : ∀ m, a m ≤ Module.finrank K ↥(F ⊓ C m)) (hF' : ∀ m, a m ≤ Module.finrank K ↥(F' ⊓ C m)) :
    ∃ (H : Submodule K V) (x y : V), F = H ⊔ K ∙ x ∧ x ∉ H ∧ y ∉ F ∧
      Module.finrank K ↥(F ⊓ F') < Module.finrank K ↥((H ⊔ K ∙ y) ⊓ F') ∧
      ∀ (L : Type*) [Field L] [Algebra K L] (s t : L), (s, t) ≠ 0 → ∀ m,
        a m ≤ Module.finrank L ↥((H.baseChange L ⊔ L ∙ (s ⊗ₜ[K] x + t ⊗ₜ[K] y)) ⊓
          (C m).baseChange L) := sorry

/-! ## D1. The determinant line over a field -/

/-- The determinant of the `I`-adic graded module of `M`, for `I` maximal. -/
abbrev AdicDet {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] :
    Type _ :=
  ⋀[A ⧸ I]^(Module.finrank (A ⧸ I) ((A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded))
    ((A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded)

namespace DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

/-- For `I` maximal, the determinant line of a filtration is the determinant of the `I`-adic graded
module, by wedging symbols, bottom step first. -/
noncomputable def detLineAdicEquiv [I.IsMaximal] (F : I.DemazureFiltration μ M) :
    F.detLine ≃ₗ[A ⧸ I] AdicDet I M := sorry

/-- The comparison with the adic determinant does not change under refinement. -/
theorem detLineAdicEquiv_refine [I.IsMaximal] (F : I.DemazureFiltration μ M)
    (G : I.DemazureFiltration ν M) {s : ℕ → ℕ} (hs : Monotone s) (h₀ : s 0 = 0)
    (hs' : ∀ j, ν j ≤ s (univ.sup μ)) (hFG : ∀ i ≤ univ.sup μ, F.N i = G.N (s i))
    (x : F.detLine) :
    detLineAdicEquiv G ((G.detLineEquivOfForallLe hs').symm
      (Ideal.Filtration.detLineRefineOfEqZero (F := F.toFiltration)
        (G := G.toFiltration) (fun i _ ↦ hs i.le_succ) hFG h₀ x)) = detLineAdicEquiv F x := sorry

end DemazureFiltration

/-! ## D2. Canonical isomorphisms of determinant lines over a perfect ring -/

section Canonical

variable {A : Type u} [CommRing A] {Q : Type u} [AddCommGroup Q] [Module (WittVector p A) Q]
  {κ κ' : Type} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

instance isMaximal_map_span_natCast {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    [Algebra (𝕎 A) (𝕎 K)] :
    ((Ideal.span {(p : 𝕎 A)}).map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal := sorry

/-- An isomorphism of determinant lines is canonical if at every perfect field it is the comparison
through the determinant of the `p`-adic graded module. -/
def IsCanonicalDetLineEquiv (F : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration μ Q)
    (G : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration ν Q)
    (e : F.detLine ≃ₗ[𝕎 A ⧸ Ideal.span {(p : 𝕎 A)}] G.detLine) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
    letI := (WittVector.map (p := p) φ).toAlgebra
    have hK : Function.Injective ((Ideal.span {(p : 𝕎 A)}).subtype.lTensor (𝕎 K)) :=
      injective_lTensor_span_natCast_wittVector (CharP.cast_eq_zero K p)
    ∀ x : F.detLine,
      DemazureFiltration.detLineAdicEquiv (G.baseChange (𝕎 K) hK)
          (G.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ e x)) =
        DemazureFiltration.detLineAdicEquiv (F.baseChange (𝕎 K) hK)
          (F.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ x))

theorem existsUnique_isCanonicalDetLineEquiv [PerfectRing A p] (hA : (p : A) = 0)
    (F : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration μ Q)
    (G : (Ideal.span {(p : 𝕎 A)}).DemazureFiltration ν Q) :
    ∃! e : F.detLine ≃ₗ[𝕎 A ⧸ Ideal.span {(p : 𝕎 A)}] G.detLine,
      IsCanonicalDetLineEquiv F G e := sorry

end Canonical

namespace AffineGrassmannian

open ProjectiveLattice MonoidalCategory

variable {n : ℕ}

/-! ## D3. The determinant line on the functor of effective lattices (uses R2 below) -/

/-- The lattices contained in the standard lattice. -/
noncomputable def effectiveWittLatticeSubfunctor (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | (show WittLattice n A from Λ) ≤ standard _ _ _}
  map := sorry

theorem wittTypeSubfunctor_le_effective (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n S ≤ effectiveWittLatticeSubfunctor p n := sorry

/-- The line `det (W(A)ⁿ ⧸ Λ)`, natural in `Λ`. -/
noncomputable def wittDetLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (effectiveWittLatticeSubfunctor.{u} p n).toFunctor := sorry

theorem isVectorBundle_wittDetLine : (wittDetLine.{u} p n).IsVectorBundle 1 := sorry

/-- `A ≅ W(A) ⧸ p`. -/
noncomputable def toQuotientSpan (A : PerfAlg.{u} p) :
    A.obj →+* 𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)} :=
  (WittVector.quotientPEquivOfNatCastEqZero
    (isPerfectFpAlgebra_iff.mp A.property).2).symm.toRingHom

/-- The value of `wittDetLine` is computed by every Demazure filtration of `W(A)ⁿ ⧸ Λ`. -/
noncomputable def wittDetLineMap {A : PerfAlg.{u} p}
    (Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A) {κ : Type} [Fintype κ] {μ : κ → ℕ}
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) (show WittLattice n A from Λ.val))) :
    (wittDetLine p n).value Λ →ₛₗ[toQuotientSpan A] F.detLine := sorry

theorem bijective_wittDetLineMap {A : PerfAlg.{u} p}
    (Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A) {κ : Type} [Fintype κ] {μ : κ → ℕ}
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) (show WittLattice n A from Λ.val))) :
    Function.Bijective (wittDetLineMap Λ F) := sorry

/-- The comparisons of two filtrations differ by the canonical isomorphism of D2. -/
theorem wittDetLineMap_canonical {A : PerfAlg.{u} p}
    (Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A) {κ κ' : Type} [Fintype κ]
    [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) (show WittLattice n A from Λ.val)))
    (G : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration ν
      (RelQuotient (standard _ _ _) (show WittLattice n A from Λ.val)))
    (e : F.detLine ≃ₗ[𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}] G.detLine)
    (he : IsCanonicalDetLineEquiv F G e) (x : (wittDetLine p n).value Λ) :
    LinearEquiv.toLinearMap e (wittDetLineMap Λ F x) = wittDetLineMap Λ G x := sorry

/-- The end of a chain, as an effective lattice. -/
noncomputable def demazureResolutionToEffective (μ : Fin n → ℕ) :
    demazureResolution.{u} p n μ ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.lift (demazureResolutionEnd μ) sorry

/-- `⊗_{i < h} det (c i ⧸ c (i + 1))^{a i}`, nested to the right. -/
noncomputable def demazureDetPow (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (a : ℕ → ℕ) :
    ℕ → PointModule (demazureResolution.{u} p n μ)
  | 0 => 𝟙_ (PointModule (demazureResolution.{u} p n μ))
  | h + 1 => demazureDetPow p μ a h ⊗ tensorPow (demazureGradedDet p μ h) (a h)

/-- BS17 8.8: the determinant line pulls back to the product of the graded determinants. -/
theorem nonempty_pullback_wittDetLine_iso (μ : Fin n → ℕ) :
    Nonempty ((PointModule.pullback (demazureResolutionToEffective μ)).obj (wittDetLine.{u} p n) ≅
      demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)) := sorry

/-! ## W3. Descent of lattices along v-covers -/

theorem existsUnique_perfectWittLatticeFunctor_map_eq_of_isVCover {κ : Type}
    [_root_.Finite κ] {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (Λ : ∀ k, (perfectWittLatticeFunctor p n).obj (B k))
    (h : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C), f k ≫ g₁ = f l ≫ g₂ →
      (perfectWittLatticeFunctor p n).map g₁ (Λ k) =
        (perfectWittLatticeFunctor p n).map g₂ (Λ l)) :
    ∃! Λ₀, ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ₀ = Λ k := sorry

/-! ## E1. Local existence of chains, and natural functions on chains -/

/-- Chains exist locally for the v-topology (relative form, from `Λ₀` to `Λ`). -/
theorem exists_isVCover_and_isDemazureChain {S : Finset (Fin n → ℕ)} {A : PerfAlg.{u} p}
    {Λ₀ Λ : WittLattice n A} (hle : Λ ≤ Λ₀)
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (φ : A ⟶ K), ∃ μ ∈ S,
      ∃ c : ℕ → WittLattice n K, c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ ∧
        IsDemazureChain μ c ∧ c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) :
    ∃ (B : S → PerfAlg.{u} p) (f : ∀ μ, A ⟶ B μ),
      (RingHom.pi fun μ ↦ (f μ).hom.hom).IsVCover ∧
        ∀ μ : S, ∃ c : ℕ → WittLattice n (B μ),
          c 0 = (perfectWittLatticeFunctor p n).map (f μ) Λ₀ ∧ IsDemazureChain μ.val c ∧
            c (univ.sup μ.val) = (perfectWittLatticeFunctor p n).map (f μ) Λ := sorry

/-- BS17 7.13–7.14 in degree zero: a natural function on the chains of type `μ` from `Λ₀` to `Λ`
over a perfect field does not depend on the chain. -/
theorem natural_function_on_chains_eq {K : PerfAlg.{u} p} (hK : IsField K.obj) (μ : Fin n → ℕ)
    (Λ₀ Λ : WittLattice n K)
    (s : ∀ (T : PerfAlg.{u} p) (_ : K ⟶ T), (ℕ → WittLattice n T) → T.obj)
    (hs : ∀ (T T' : PerfAlg.{u} p) (φ : K ⟶ T) (g : T ⟶ T') (c : ℕ → WittLattice n T),
      c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ → IsDemazureChain μ c →
      c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ →
        s T' (φ ≫ g) (fun i ↦ (perfectWittLatticeFunctor p n).map g (c i)) = g.hom.hom (s T φ c))
    {T : PerfAlg.{u} p} (φ : K ⟶ T) (c c' : ℕ → WittLattice n T)
    (h₀ : c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀) (hc : IsDemazureChain μ c)
    (h₁ : c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ)
    (h₀' : c' 0 = (perfectWittLatticeFunctor p n).map φ Λ₀) (hc' : IsDemazureChain μ c')
    (h₁' : c' (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) :
    s T φ c = s T φ c' := sorry

end AffineGrassmannian

/-! ## N1a, N1b. Vector bundles on perfect schemes and modules on their functors of points

N1a: the functor, sections, full faithfulness, morphisms. N1b: essential surjectivity, tensor products and
exterior powers. -/

/-- The functor of points of a scheme on perfect rings. -/
noncomputable abbrev perfectPoints (p : ℕ) (Y : Scheme.{u}) : PerfAlg.{u} p ⥤ Type u :=
  ObjectProperty.ι _ ⋙ Scheme.Spec.rightOp ⋙ yoneda.obj Y

/-- A point `x : Spec A ⟶ Y` as an object over `Y`. -/
noncomputable def perfectPointsToOver (p : ℕ) (Y : Scheme.{u}) :
    (perfectPoints p Y).Elementsᵒᵖ ⥤ Over Y where
  obj x := Over.mk (Y := Spec x.unop.obj.obj) (f := x.unop.val)
  map g := Over.homMk (Spec.map g.unop.hom.hom) sorry
  map_id := sorry
  map_comp := sorry

/-- The module `(A, x) ↦ Γ(Spec A, x^* E)`. -/
noncomputable def pointModuleFunctor (p : ℕ) [Fact p.Prime] (Y : Scheme.{u}) :
    Y.Modules ⥤ PointModule (perfectPoints p Y) :=
  Scheme.bigPresheafFunctor Y ⋙ PresheafOfModules.pushforward (F := perfectPointsToOver p Y)
    { app x := (Scheme.bigRingCatSheafObjSpecRingEquiv Y x.unop.unop.obj.obj
          x.unop.unop.val).symm.toRingCatIso.hom
      naturality := sorry }

/-- Sections of the module of points are sections. -/
noncomputable def pointModuleSectionsEquiv {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] : ((pointModuleFunctor p Y).obj E).sections ≃ Γ(E, ⊤) := sorry

/-- Vector bundles on a perfect scheme are the vector bundles on its functor of points. -/
theorem exists_pointModuleFunctor_iso {Y : Scheme.{u}} [Y.IsPerfect p] {r : ℕ}
    (M : PointModule (perfectPoints p Y)) (hM : M.IsVectorBundle r) :
    ∃ E : FiniteLocallyFreeSheaf Y, (∀ y, E.rank y = r) ∧
      Nonempty ((pointModuleFunctor p Y).obj E.obj ≅ M) := sorry

theorem bijective_map_pointModuleFunctor {Y : Scheme.{u}} [Y.IsPerfect p] (E E' : Y.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    Function.Bijective ((pointModuleFunctor p Y).map : (E ⟶ E') → _) := sorry

/-- Tensor powers of line bundles. -/
theorem nonempty_pointModuleFunctor_tensorPow_iso {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    (m : ℕ) : Nonempty ((pointModuleFunctor p Y).obj (tensorPow L.obj m) ≅
      tensorPow ((pointModuleFunctor p Y).obj L.obj) m) := sorry

/-- Morphisms from a perfect scheme are natural transformations of the functors of points. -/
theorem bijective_map_perfectPoints {Y Z : Scheme.{u}} [Y.IsPerfect p] :
    Function.Bijective (fun g : Y ⟶ Z ↦
      (Functor.whiskerLeft _ (Functor.whiskerLeft _ (yoneda.map g)) :
        perfectPoints p Y ⟶ perfectPoints p Z)) := sorry

/-- Tensor products of quasi-coherent modules. -/
theorem nonempty_pointModuleFunctor_tensor_iso {Y : Scheme.{u}} (E E' : Y.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    Nonempty ((pointModuleFunctor p Y).obj (E ⊗ E') ≅
      (pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E') := sorry

/-- Exterior powers of quasi-coherent modules. -/
theorem nonempty_pointModuleFunctor_exteriorPower_iso {Y : Scheme.{u}} (E : Y.Modules)
    [E.IsQuasicoherent] (r : ℕ) :
    Nonempty ((pointModuleFunctor p Y).obj ((Scheme.Modules.exteriorPower r).obj E) ≅
      (PresheafOfModulesOfCommRing.exteriorPower r).obj ((pointModuleFunctor p Y).obj E)) := sorry

/-! ## R2. Descent of vector bundles along v-locally surjective maps of functors -/

/-- Every point of `G` lifts to `F` on a finite family which is jointly a v-cover. -/
def IsVLocallySurjective {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) : Prop :=
  ∀ (A : PerfAlg.{u} p) (x : G.obj A), ∃ (κ : Type) (_ : _root_.Finite κ) (B : κ → PerfAlg.{u} p)
    (f : ∀ k, A ⟶ B k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
      ∀ k, ∃ y : F.obj (B k), η.app (B k) y = G.map (f k) x

/-- A vector bundle on `F` with natural isomorphisms `α` between its values at points with the same
image in `G`, satisfying the cocycle condition, comes from a vector bundle on `G`. -/
theorem PointModule.exists_descent {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G}
    (hη : IsVLocallySurjective η) {M : PointModule F} {r : ℕ} (hM : M.IsVectorBundle r)
    (α : ∀ {A : PerfAlg.{u} p} (y y' : F.obj A), η.app A y = η.app A y' → (M.value y ⟶ M.value y'))
    (hα : ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (y y' : F.obj A) (h : η.app A y = η.app A y')
      (h' : η.app B (F.map f y) = η.app B (F.map f y')) (m : M.value y),
      M.restrict f rfl (α y y' h m) = α (F.map f y) (F.map f y') h' (M.restrict f rfl m))
    (hrefl : ∀ {A : PerfAlg.{u} p} (y : F.obj A) (m : M.value y), α y y rfl m = m)
    (htrans : ∀ {A : PerfAlg.{u} p} (y₁ y₂ y₃ : F.obj A) (h : η.app A y₁ = η.app A y₂)
      (h' : η.app A y₂ = η.app A y₃) (m : M.value y₁),
      α y₂ y₃ h' (α y₁ y₂ h m) = α y₁ y₃ (h.trans h') m) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y')
        (h' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
        θ.hom.app (op (op (F.elementsMk A y'))) (N.restrict (𝟙 A) h' m) =
          α y y' h (θ.hom.app (op (op (F.elementsMk A y))) m) := sorry

/-! ## G1. The determinant of the universal quotient -/

/-- The class of the determinant of the universal quotient of `G(k, E)`. -/
noncomputable def grassmannianDetClass {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (k : ℕ) :
    LineBundleClass (Scheme.Modules.grassmannian E k) :=
  LineBundleClass.mk (Scheme.Modules.grassmannianUniversalQuotient E k).det

theorem isRelativelyAmple_grassmannianDetClass {X : Scheme.{u}} (E : X.Modules)
    [E.IsQuasicoherent] [E.IsFiniteType] (k : ℕ) :
    (grassmannianDetClass E k).IsRelativelyAmple (Scheme.Modules.grassmannianToBase E k) := sorry

/-! ## G2. One step of the tower -/

/-- The base field. -/
abbrev Fp (p : ℕ) : Type u := ULift.{u} (ZMod p)

/-- The functor `F'` of rank-`r` quotients of a vector bundle `M` on a functor `F` with a projective
model has a projective model, on which the determinant of the quotient is ample after a twist. -/
theorem exists_projective_model_of_quotients {F F' : PerfAlg.{u} p ⥤ Type u} (X : Scheme.{u})
    [X.Over (Spec (.of (Fp.{u} p)))] [X.IsProjectiveOver (Fp.{u} p)] (hX : (p : Γ(X, ⊤)) = 0)
    (e : F ≅ perfectPoints p (X.perfection p hX)) {M : PointModule F} {r' r : ℕ}
    (hM : M.IsVectorBundle r') (π : F' ⟶ F) {N : PointModule F'} (hN : N.IsVectorBundle r)
    (q : (PointModule.pullback π).obj M ⟶ N)
    (hq : ∀ (A : PerfAlg.{u} p) (y : F'.obj A),
      Function.Surjective (q.app (op (op (F'.elementsMk A y)))))
    (huniv : ∀ (A : PerfAlg.{u} p) (x : F.obj A) (P : Module.Grassmannian A.obj (M.value x) r),
      ∃! y : F'.obj A, ∃ h : F.map (𝟙 A) x = π.app A y, ∀ m : M.value x,
        m ∈ P.toSubmodule ↔ q.app (op (op (F'.elementsMk A y))) (M.restrict (𝟙 A) h m) = 0)
    {a : LineBundleClass (X.perfection p hX)} (ha : a.IsAmple) :
    ∃ (X' : Scheme.{u}) (_ : X'.Over (Spec (.of (Fp.{u} p)))) (_ : X'.IsProjectiveOver (Fp.{u} p))
      (hX' : (p : Γ(X', ⊤)) = 0) (e' : F' ≅ perfectPoints p (X'.perfection p hX'))
      (g : X'.perfection p hX' ⟶ X.perfection p hX) (P : InvertibleSheaf (X'.perfection p hX'))
      (j : ℕ), 0 < j ∧
        π ≫ e.hom = e'.hom ≫ Functor.whiskerLeft _ (Functor.whiskerLeft _ (yoneda.map g)) ∧
        Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p _).obj P.obj) ≅
          (PresheafOfModulesOfCommRing.exteriorPower r).obj N) ∧
        (LineBundleClass.pullback g a ^ j * LineBundleClass.mk P).IsAmple := sorry

namespace AffineGrassmannian

open ProjectiveLattice MonoidalCategory

variable {n : ℕ}

/-! ## G3. The resolution -/

/-- BS17 8.4–8.6, 8.9(i): the resolution is represented by the perfection of a projective scheme,
and a product of positive powers of the graded determinants is ample. -/
theorem exists_projective_model_demazureResolution (p : ℕ) [Fact p.Prime] (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
      (P : ℕ → InvertibleSheaf (X.perfection p hX)) (a : ℕ → ℕ),
      (∀ i, 0 < a i) ∧
      (∀ i, Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj (P i).obj) ≅
        demazureGradedDet p μ i)) ∧
      (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (P i) ^ a i).IsAmple := sorry

/-! ## G4. Plücker sections -/

/-- `Λ` has exact type `μ`. -/
def HasExactType (μ : Fin n → ℕ) {K : PerfAlg.{u} p} (Λ : WittLattice n K) : Prop :=
  Λ ≤ standard _ _ _ ∧ Nonempty (RelQuotient (standard _ _ _) Λ ≃ₗ[𝕎 K.obj]
    ∀ j, 𝕎 K.obj ⧸ Ideal.span {(p : 𝕎 K.obj)} ^ μ j)

/-- BS17 8.9(ii)–(iii): at a chain whose end has exact type `μ`, some Plücker coordinates of all
graded pieces are nonzero; at a chain whose end has smaller type, one of them vanishes. -/
theorem exists_section_demazureGradedDet (μ : Fin n → ℕ) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (c : (demazureResolution p n μ).obj K) (hc : HasExactType μ (c.val (univ.sup μ))) :
    ∃ v : ∀ i, (demazureGradedDet.{u} p μ i).sections,
      (∀ i, PointModule.eval (v i) c ≠ 0) ∧
      ∀ (K' : PerfAlg.{u} p) (_ : IsField K'.obj) (c' : (demazureResolution p n μ).obj K'),
        ¬ HasExactType μ (c'.val (univ.sup μ)) →
          ∃ i < univ.sup μ, PointModule.eval (v i) c' = 0 := sorry

/-- A chain whose end has exact type is unique. -/
theorem eq_of_hasExactType (μ : Fin n → ℕ) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {c c' : (demazureResolution p n μ).obj K}
    (h : c.val (univ.sup μ) = c'.val (univ.sup μ)) (hc : HasExactType μ (c.val (univ.sup μ))) :
    c = c' := sorry

/-! ## P5. Gluing sections of powers of the determinant line -/

/-- The inclusion of a finite union of Schubert bounds into the effective lattices. -/
noncomputable abbrev wittTypeι (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) :
    (wittTypeSubfunctor.{u} p n S).toFunctor ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor :=
  Subfunctor.homOfLe (wittTypeSubfunctor_le_effective S)

/-- The `m`-th power of the determinant line on a finite union of Schubert bounds. -/
noncomputable abbrev schubertDetPow (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) (m : ℕ) :
    PointModule (wittTypeSubfunctor.{u} p n S).toFunctor :=
  (PointModule.pullback (wittTypeι p n S)).obj (tensorPow (wittDetLine p n) m)

/-- The `m`-th power of the determinant line on the resolution. -/
noncomputable abbrev resolutionDetPow (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) (m : ℕ) :
    PointModule (demazureResolution.{u} p n μ) :=
  (PointModule.pullback (demazureResolutionToEffective μ)).obj (tensorPow (wittDetLine p n) m)

/-- A section over `Gr_{S ∪ {μ}}` is a section over the resolution of `Gr_{≤μ}` and a section over
`Gr_S` which agree where both are defined. -/
theorem existsUnique_section_insert {S : Set (Fin n → ℕ)} (hS : S.Finite) (μ : Fin n → ℕ) (m : ℕ)
    (s : (resolutionDetPow.{u} p μ m).sections) (t : (schubertDetPow.{u} p n S m).sections)
    (hst : ∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj A)
      (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
        ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n S).app A Λ),
      (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval s c) =
        PointModule.eval t Λ) :
    ∃! w : (schubertDetPow.{u} p n (insert μ S) m).sections,
      (∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((demazureResolutionToEffective μ).app A c) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval s c) =
          PointModule.eval w Λ) ∧
      ∀ (A : PerfAlg.{u} p) (Λ₀ : (wittTypeSubfunctor p n S).toFunctor.obj A)
        (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (h : (effectiveWittLatticeSubfunctor p n).toFunctor.map (𝟙 A)
          ((wittTypeι p n S).app A Λ₀) = (wittTypeι p n _).app A Λ),
        (tensorPow (wittDetLine p n) m).restrict (𝟙 A) h (PointModule.eval t Λ₀) =
          PointModule.eval w Λ := sorry

end AffineGrassmannian

/-! ## P6. The augmented base locus and extension of sections on perfections -/

section Perfection

variable {X B : Scheme.{u}} {R : Type u} [CommRing R] [IsNoetherianRing R]
  (f : X ⟶ Spec (.of R)) [IsProper f] (hX : (p : Γ(X, ⊤)) = 0) (hB : (p : Γ(B, ⊤)) = 0)
  (i : B ⟶ X) [IsClosedImmersion i]

include f in
theorem isSemiample_pullback_perfection_iff {l : LineBundleClass (X.perfection p hX)}
    (hl : l.augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i) :
    (LineBundleClass.pullback (i.perfection p hB hX) l).IsSemiample ↔ l.IsSemiample := sorry

include f in
/-- Sections of a positive power on `B^perf` extend to `X^perf` after a `p`-power. -/
theorem eventually_exists_pullbackSections_perfection_eq {L : InvertibleSheaf (X.perfection p hX)}
    (hl : (LineBundleClass.mk L).IsSemiample)
    (hloc : (LineBundleClass.mk L).augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i)
    {m : ℕ} (hm : 0 < m)
    (s : Γ((Scheme.Modules.pullback (i.perfection p hB hX)).obj (tensorPow L.obj m), ⊤)) :
    ∀ᶠ e in Filter.atTop, ∃ t : Γ(tensorPow (tensorPow L.obj m) (p ^ e), ⊤),
      ((Scheme.Modules.pullback (i.perfection p hB hX)).mapTensorPowIso _ (p ^ e)).hom.app ⊤
        ((i.perfection p hB hX).pullbackSections _ ⊤ t) =
          Scheme.Modules.tensorPowSection s (p ^ e) := sorry

end Perfection

/-- Sections of powers of an ample line bundle separate the points with values in a field. -/
theorem exists_sections_separating_of_isAmple {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x y : (perfectPoints p Y).obj K} (hxy : x ≠ y) :
    ∃ m > 0, ∃ s t : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      (PointModule.eval s x ⊗ₜ[K.obj] PointModule.eval t y :
        _ ⊗[K.obj] ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).value y) ≠
        PointModule.eval t x ⊗ₜ[K.obj] PointModule.eval s y := sorry

namespace AffineGrassmannian

open ProjectiveLattice MonoidalCategory

variable {n : ℕ}

/-! ## P7. Sections separate the points -/

/-- The conclusion of Theorem 8.3 for a set `S` of types: `Gr_S` is represented by the perfection of
a projective scheme on which the determinant line is ample. -/
def HasAmpleModel (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Set (Fin n → ℕ)) : Prop :=
  ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
    (hX : (p : Γ(X, ⊤)) = 0)
    (e : (wittTypeSubfunctor.{u} p n S).toFunctor ≅ perfectPoints p (X.perfection p hX))
    (L : InvertibleSheaf (X.perfection p hX)),
    (LineBundleClass.mk L).IsAmple ∧
      Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
        (PointModule.pullback (wittTypeι p n S)).obj (wittDetLine p n))

/-- P7a. Global generation at points and separation of points, one pair at a time. -/
theorem exists_sections_separating {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 ∧
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := sorry

theorem exists_section_ne_zero {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) :
    ∃ m > 0, ∃ s : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 := sorry

/-- P7b. One degree and finitely many sections suffice. -/
theorem exists_finite_family_separating {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) :
    ∃ m > 0, ∃ (N : ℕ) (s : Fin N → (schubertDetPow.{u} p n (insert μ S) m).sections),
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
        (∀ Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          ∃ i, PointModule.eval (s i) Λ ≠ 0) ∧
        ∀ Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K,
          (∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
            _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') =
              PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') → Λ = Λ' := sorry

/-! ## P8. The representing scheme and Theorem 8.3 -/

/-- P8a. Generating sections define a map to projective space, natural in the lattice. -/
theorem exists_hom_perfectPoints_projectiveSpace {S : Set (Fin n → ℕ)} {m N : ℕ}
    (s : Fin N → (schubertDetPow.{u} p n S m).sections)
    (hgen : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj)
      (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K), ∃ i, PointModule.eval (s i) Λ ≠ 0) :
    ∃ Φ : (wittTypeSubfunctor.{u} p n S).toFunctor ⟶
        perfectPoints p (Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin N)) (Fp.{u} p))),
      (∀ (K : PerfAlg.{u} p) (_ : IsField K.obj)
        (Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj K), Φ.app K Λ = Φ.app K Λ' ↔
          ∀ i j, (PointModule.eval (s i) Λ ⊗ₜ[K.obj] PointModule.eval (s j) Λ' :
            _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') =
              PointModule.eval (s j) Λ ⊗ₜ[K.obj] PointModule.eval (s i) Λ') ∧
      ∃ O : InvertibleSheaf
          (Proj (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin N)) (Fp.{u} p))),
        (LineBundleClass.mk O).IsAmple ∧
          Nonempty ((PointModule.pullback Φ).obj ((pointModuleFunctor p _).obj O.obj) ≅
            schubertDetPow p n S m) := sorry

/-- P8b. The induction step. -/
theorem HasAmpleModel.insert {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) :
    HasAmpleModel.{u} p n (insert μ S) := sorry

/-- The empty union: the functor is empty on nonzero rings, and is represented by `∅`. -/
theorem hasAmpleModel_empty : HasAmpleModel.{u} p n ∅ := sorry

theorem HasAmpleModel.congr {S T : Set (Fin n → ℕ)}
    (h : wittTypeSubfunctor.{u} p n S = wittTypeSubfunctor p n T) (hS : HasAmpleModel.{u} p n S) :
    HasAmpleModel.{u} p n T := by
  have key : ∀ (G : Subfunctor (perfectWittLatticeFunctor.{u} p n))
      (hG : G ≤ effectiveWittLatticeSubfunctor p n), wittTypeSubfunctor.{u} p n S = G →
      ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
        (hX : (p : Γ(X, ⊤)) = 0) (e : G.toFunctor ≅ perfectPoints p (X.perfection p hX))
        (L : InvertibleSheaf (X.perfection p hX)), (LineBundleClass.mk L).IsAmple ∧
          Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
            (PointModule.pullback (Subfunctor.homOfLe hG)).obj (wittDetLine p n)) := by
    rintro G hG rfl
    exact hS
  exact key _ (wittTypeSubfunctor_le_effective T) h

/-- P8c. Finite unions of Schubert bounds are represented by perfections of projective schemes. -/
theorem hasAmpleModel_of_finite {S : Set (Fin n → ℕ)} (hS : S.Finite) :
    HasAmpleModel.{u} p n S := by
  -- Induction on the number of types, for sets of antitone types closed under smaller types.
  suffices h : ∀ (k : ℕ) (T : Set (Fin n → ℕ)), T.Finite → T.ncard = k → lowerTypes T = T →
      HasAmpleModel.{u} p n T by
    have hidem : lowerTypes (lowerTypes S) = lowerTypes S := by
      ext ν
      refine ⟨fun ⟨hν, ρ, ⟨_, μ, hμ, h₁⟩, h₂⟩ ↦ ⟨hν, μ, hμ, h₂.trans h₁⟩, fun hν ↦
        ⟨hν.1, ν, hν, .refl ν⟩⟩
    exact (h _ _ (finite_lowerTypes hS) rfl hidem).congr (wittTypeSubfunctor_lowerTypes S)
  intro k
  induction k with
  | zero =>
    intro T hT h _
    rw [(Set.ncard_eq_zero hT).mp h]
    exact hasAmpleModel_empty
  | succ k ih =>
    intro T hT hk hlow
    have hanti : ∀ ν ∈ T, Antitone ν := fun ν hν ↦ (hlow.ge hν).1
    -- A maximal type.
    obtain ⟨μ, hμT, hmax⟩ : ∃ μ ∈ T, ∀ ν ∈ T, TypeLE μ ν → ν = μ := by
      have hne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      let P : Preorder T :=
        { toLE := ⟨fun a b ↦ TypeLE a.val b.val⟩
          toLT := ⟨fun a b ↦ TypeLE a.val b.val ∧ ¬ TypeLE b.val a.val⟩
          le_refl := fun a ↦ .refl _
          le_trans := fun a b c h h' ↦ h.trans h'
          lt_iff_le_not_ge := fun a b ↦ .rfl }
      have : _root_.Finite T := hT
      have : Nonempty T := hne.to_subtype
      obtain ⟨m, -, hm⟩ := @Set.Finite.exists_maximal T P.toLE ⟨P.le_trans⟩ Set.univ Set.finite_univ Set.univ_nonempty
      exact ⟨m, m.2, fun ν hν h ↦ (hm (Set.mem_univ ⟨ν, hν⟩) h).antisymm_of_antitone
        (hanti _ hν) (hanti _ m.2) h⟩
    have hT₀ : lowerTypes (T \ {μ}) = T \ {μ} := by
      refine Set.Subset.antisymm ?_ fun ν hν ↦ ⟨hanti ν hν.1, ν, hν, .refl ν⟩
      rintro ν ⟨hν, ρ, hρ, h⟩
      refine ⟨hlow.le ⟨hν, ρ, hρ.1, h⟩, ?_⟩
      rintro rfl
      exact hρ.2 (hmax ρ hρ.1 h)
    have hcard : (T \ {μ}).ncard = k := by
      rw [Set.ncard_sdiff_singleton_of_mem hμT, hk]
      rfl
    have := (ih (T \ {μ}) (hT.subset Set.sdiff_subset) hcard hT₀).insert
      (hT.subset Set.sdiff_subset) (μ := μ) (fun ν hν ↦ ?_) fun ν hν h ↦ hν.2 (hmax ν hν.1 h)
    · rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hμT] at this
    · obtain ⟨hν', ρ, (hρ : ρ = μ), h⟩ := hν
      rw [hρ] at h
      by_cases he : ν = μ
      · exact .inr (he ▸ .refl _)
      · exact .inl (hT₀.ge ⟨hlow.le ⟨hν', μ, hμT, h⟩, he⟩)

/-- The inclusion of `Gr_{≤μ}` into the effective lattices. -/
noncomputable def perfectSchubertι (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    perfectSchubertFunctor.{u} p n μ ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor where
  app A := ↾fun Λ ↦ ⟨Λ.val, Λ.property.1⟩
  naturality := sorry

/-- On perfect rings the Schubert bound is `wittTypeSubfunctor` for one type. -/
noncomputable def perfectSchubertIso (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    perfectSchubertFunctor.{u} p n μ ≅ (wittTypeSubfunctor p n {μ}).toFunctor where
  hom :=
    { app A := ↾fun Λ ↦ ⟨Λ.val, mem_wittTypeSubfunctor_singleton_iff.mpr Λ.property⟩
      naturality := sorry }
  inv :=
    { app A := ↾fun Λ ↦ ⟨Λ.val, mem_wittTypeSubfunctor_singleton_iff.mp Λ.property⟩
      naturality := sorry }
  hom_inv_id := sorry
  inv_hom_id := sorry

theorem perfectSchubertIso_hom_comp_wittTypeι (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    (perfectSchubertIso.{u} p μ).hom ≫ wittTypeι p n {μ} = perfectSchubertι p μ := by
  ext A Λ
  rfl

/-- **Theorem 8.3 of Bhatt–Scholze.** `Gr_{≤μ}` is represented by the perfection of a projective
scheme `X` over `𝔽_p`, and the line `det (W(A)ⁿ ⧸ Λ)` corresponds to an ample line bundle. -/
theorem exists_isProjectiveOver_perfection_iso_schubert (p : ℕ) [Fact p.Prime] {n : ℕ}
    (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0)
      (e : perfectSchubertFunctor.{u} p n μ ≅ perfectPoints p (X.perfection p hX))
      (L : InvertibleSheaf (X.perfection p hX)),
      (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj L.obj) ≅
          (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n)) := by
  obtain ⟨X, hO, hP, hX, e, L, hL, h⟩ := hasAmpleModel_of_finite.{u} (p := p) (n := n)
    (Set.finite_singleton μ)
  refine ⟨X, hO, hP, hX, perfectSchubertIso p μ ≪≫ e, L, hL, ?_⟩
  rw [← perfectSchubertIso_hom_comp_wittTypeι]
  exact PointModule.nonempty_pullback_iso_of_iso _ _ _ _ _ h

end AffineGrassmannian

end TauCeti
