import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Descent
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Demazure
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
import TauCeti.AlgebraicGeometry.VectorBundle.Perfection
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.AugmentedBaseLocus
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Plucker
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.RankOne
import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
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

open CategoryTheory Opposite AlgebraicGeometry TensorProduct Finset
open TauCeti.AlgebraicGeometry

universe u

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

end AffineGrassmannian

end TauCeti
