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
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.WittVector.IsogenyCokernel
import TauCeti.RingTheory.WittVector.ExactType
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward

/-!
# Statements of the units of `paper/PLAN.md`, revision 4 (Theorem 8.3 of Bhatt–Scholze)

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

/-- The component of a morphism at a point. -/
noncomputable abbrev appAt {M N : PointModule F} (φ : M ⟶ N) {A : PerfAlg.{u} p} (x : F.obj A) :
    M.value x ⟶ N.value x :=
  φ.app (op (op (F.elementsMk A x)))

/-- The power `a ⊗ ⋯ ⊗ a` of an element of the value at a point. -/
noncomputable def pow {M : PointModule F} {A : PerfAlg.{u} p} {x : F.obj A} (a : M.value x) :
    ∀ m : ℕ, (tensorPow M m : PointModule F).value x
  | 0 => (1 : A.obj)
  | m + 1 => (a ⊗ₜ[A.obj] pow a m : M.value x ⊗[A.obj] (tensorPow M m : PointModule F).value x)

theorem appAt_tensorPowMap_pow {M N : PointModule F} (φ : M ⟶ N) {A : PerfAlg.{u} p} {x : F.obj A}
    (a : M.value x) (m : ℕ) : appAt (tensorPowMap φ m) x (pow a m) = pow (appAt φ x a) m := sorry

theorem restrict_pow (M : PointModule F) {A B : PerfAlg.{u} p} (f : A ⟶ B) {x : F.obj A}
    {y : F.obj B} (h : F.map f x = y) (a : M.value x) (m : ℕ) :
    (tensorPow M m : PointModule F).restrict f h (pow a m) =
      pow (M := M) (x := y) (M.restrict f h a) m := sorry

/-- The power of a section. -/
noncomputable def sectionPow {M : PointModule F} (s : M.sections) (m : ℕ) :
    (tensorPow M m : PointModule F).sections := sorry

theorem eval_sectionPow {M : PointModule F} (s : M.sections) (m : ℕ) {A : PerfAlg.{u} p}
    (x : F.obj A) : eval (sectionPow s m) x = pow (eval s x) m := sorry

/-- The image of a section under a morphism. -/
noncomputable def mapSection {M N : PointModule F} (φ : M ⟶ N) (s : M.sections) : N.sections :=
  sorry

theorem eval_mapSection {M N : PointModule F} (φ : M ⟶ N) (s : M.sections) {A : PerfAlg.{u} p}
    (x : F.obj A) : eval (mapSection φ s) x = appAt φ x (eval s x) := sorry

/-- Pullback commutes with tensor powers. -/
noncomputable def pullbackTensorPowIso (η : F ⟶ G) (M : PointModule G) (m : ℕ) :
    (pullback η).obj (tensorPow M m) ≅ tensorPow ((pullback η).obj M) m := sorry

theorem appAt_pullbackTensorPowIso_hom_pow (η : F ⟶ G) (M : PointModule G) (m : ℕ)
    {A : PerfAlg.{u} p} (x : F.obj A) (a : M.value (η.app A x)) :
    appAt (pullbackTensorPowIso η M m).hom x (pow (M := M) (x := η.app A x) a m) =
      pow (M := (pullback η).obj M) (x := x) a m := sorry

theorem appAt_tensorPowMulIso_hom_pow (M : PointModule F) (m k : ℕ) {A : PerfAlg.{u} p}
    (x : F.obj A) (a : M.value x) :
    appAt (tensorPowMulIso M m k).hom x (pow (pow a m) k) = pow a (m * k) := sorry

end PointModule

/-- Over a field, the powers of a nonzero element of a line are nonzero. -/
theorem PointModule.IsVectorBundle.pow_ne_zero {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    (hM : M.IsVectorBundle 1) {K : PerfAlg.{u} p} (hK : IsField K.obj) {x : F.obj K}
    {a : M.value x} (ha : a ≠ 0) (m : ℕ) : PointModule.pow a m ≠ 0 := sorry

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

/-- `e` is the base change isomorphism of `Λ₀ ⧸ Λ`, if it is given by the coordinatewise map. -/
def IsRelQuotientBaseChange {A B : PerfAlg.{u} p} (f : A ⟶ B) [Algebra (𝕎 A.obj) (𝕎 B.obj)]
    {Λ₀ Λ : WittLattice n A} {Λ₀' Λ' : WittLattice n B}
    (e : 𝕎 B.obj ⊗[𝕎 A.obj] RelQuotient Λ₀ Λ ≃ₗ[𝕎 B.obj] RelQuotient Λ₀' Λ') : Prop :=
  ∀ (x : Λ₀.toSubmodule) (y : Λ₀'.toSubmodule),
    (y : Fin n → _) = (Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n)
      (x : Fin n → Localization.Away (p : 𝕎 A.obj)) →
      e (1 ⊗ₜ Submodule.Quotient.mk x) = Submodule.Quotient.mk y

theorem exists_isRelQuotientBaseChange {A B : PerfAlg.{u} p} (f : A ⟶ B)
    [Algebra (𝕎 A.obj) (𝕎 B.obj)]
    (halg : algebraMap (𝕎 A.obj) (𝕎 B.obj) = WittVector.map f.hom.hom) {Λ₀ Λ : WittLattice n A}
    (h : Λ ≤ Λ₀) {Λ₀' Λ' : WittLattice n B} (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h₁ : (perfectWittLatticeFunctor p n).map f Λ = Λ') :
    ∃ e : 𝕎 B.obj ⊗[𝕎 A.obj] RelQuotient Λ₀ Λ ≃ₗ[𝕎 B.obj] RelQuotient Λ₀' Λ',
      IsRelQuotientBaseChange f e := sorry

/-- The filtration of the base change of a chain is the base change of its filtration. -/
theorem map_baseChange_demazureChainEquiv_N (μ : Fin n → ℕ) {A B : PerfAlg.{u} p} (f : A ⟶ B)
    [Algebra (𝕎 A.obj) (𝕎 B.obj)]
    (halg : algebraMap (𝕎 A.obj) (𝕎 B.obj) = WittVector.map f.hom.hom) {Λ₀ Λ : WittLattice n A}
    {Λ₀' Λ' : WittLattice n B} (h : Λ ≤ Λ₀) (h' : Λ' ≤ Λ₀')
    (e : 𝕎 B.obj ⊗[𝕎 A.obj] RelQuotient Λ₀ Λ ≃ₗ[𝕎 B.obj] RelQuotient Λ₀' Λ')
    (he : IsRelQuotientBaseChange f e)
    (c : {c : ℕ → WittLattice n A // c 0 = Λ₀ ∧ IsDemazureChain μ c ∧ c (univ.sup μ) = Λ})
    (c' : {c : ℕ → WittLattice n B // c 0 = Λ₀' ∧ IsDemazureChain μ c ∧ c (univ.sup μ) = Λ'})
    (hc : ∀ i, (perfectWittLatticeFunctor p n).map f (c.val i) = c'.val i) (i : ℕ) :
    (((demazureChainEquiv μ h c).N i).baseChange (𝕎 B.obj)).map e.toLinearMap =
      (demazureChainEquiv μ h' c').N i := sorry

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

/-- The transition maps of the reduction are induced by the coordinatewise map. -/
theorem restrict_latticeReductionMk {A B : PerfAlg.{u} p} (f : A ⟶ B) (Λ : WittLattice n A)
    (x : Λ.toSubmodule) :
    (latticeReduction p n).restrict f rfl (latticeReductionMk Λ x) =
      latticeReductionMk (show WittLattice n B from (perfectWittLatticeFunctor p n).map f Λ)
        ⟨(Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n) x,
          compLeft_mem_awayNatCastBaseChange _ x.property⟩ := sorry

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

/-- The correspondence commutes with base change: the subspace of the base-changed modification is
spanned by the images of the elements of the subspace. -/
theorem toSubmodule_modificationEquiv_map {A B : PerfAlg.{u} p} (f : A ⟶ B) (r : ℕ)
    (Λ : WittLattice n A) (Λ' : {Λ' // IsModification r Λ Λ'}) :
    (modificationEquiv r (show WittLattice n B from (perfectWittLatticeFunctor p n).map f Λ)
        ⟨(perfectWittLatticeFunctor p n).map f Λ'.val, Λ'.property.map f⟩).toSubmodule =
      Submodule.span B.obj ((latticeReduction p n).restrict f rfl ''
        ((modificationEquiv r Λ Λ').toSubmodule : Set ((latticeReduction p n).value Λ))) := sorry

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
theorem existsUnique_demazureFiltration_pi_valuationRing {ι : Type u} (V K : ι → Type u)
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
    ∃! G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q,
      ∀ i, G.baseChange (𝕎 (K i))
        (injective_lTensor_span_natCast_wittVector (CharP.cast_eq_zero (K i) p)) = F i := sorry

/-- The steps of a Demazure filtration over `∏ V i` are determined by the fraction fields. Hence two
filtrations, of any types, with a common step over every `K i` have it over `∏ V i`. -/
theorem mem_demazureFiltration_N_iff_forall_fractionRing {ι : Type u} (V K : ι → Type u)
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
    (G : (Ideal.span {(p : 𝕎 (∀ i, V i))}).DemazureFiltration μ Q) (j : ℕ) (x : Q) :
    x ∈ G.N j ↔ ∀ i, (1 : 𝕎 (K i)) ⊗ₜ[𝕎 (∀ i, V i)] x ∈ (G.N j).baseChange (𝕎 (K i)) := sorry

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

/-- The associated graded module of the `I`-adic filtration of `M`, over `A ⧸ I`. -/
abbrev AdicGraded {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] :
    Type _ :=
  (A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded

/-- The determinant of the `I`-adic graded module of `M`, for `I` maximal. -/
abbrev AdicDet {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M] :
    Type _ :=
  ⋀[A ⧸ I]^(Module.finrank (A ⧸ I) (AdicGraded I M)) (AdicGraded I M)

namespace Filtration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]

/-- The symbol of an element of `I ^ m M` in the `I`-adic graded module. -/
noncomputable def adicSymbol (I : Ideal A) (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) : AdicGraded I M :=
  1 ⊗ₜ Ideal.Filtration.AssociatedGraded.mk (I.stableFiltration ⊤) m x

/-- For `I` maximal, the determinant line of the first `h` steps of a filtration from `M` to `0` is
the determinant of the `I`-adic graded module, by wedging symbols, bottom step first. -/
noncomputable def detLineAdicEquiv [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    F.detLine h ≃ₗ[A ⧸ I] AdicDet I M := sorry

/-- A family adapted to the first `h` steps of `F`: elements `y a j` of `F.N a`, as many as the rank
of the `a`-th graded piece, and degrees `m a j` with `y a j ∈ I ^ m a j M`, such that the symbols are
linearly independent. (The classes of the `y a j` are then a basis of the `a`-th graded piece.) -/
structure AdaptedFamily (F : I.Filtration M) (h : ℕ) where
  /-- The rank of the `a`-th graded piece. -/
  rank : Fin h → ℕ
  /-- The elements. -/
  elt (a : Fin h) : Fin (rank a) → F.N a
  /-- The degrees of the symbols. -/
  deg (a : Fin h) : Fin (rank a) → ℕ
  finrank_eq (a : Fin h) :
    Module.finrank (A ⧸ I) (F.ReducedSubquotient a (a + 1)) = rank a
  mem_adic (a : Fin h) (j : Fin (rank a)) :
    (elt a j : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (deg a j)
  linearIndependent_symbol : LinearIndependent (A ⧸ I) fun q : Σ a, Fin (rank a) ↦
    adicSymbol I (deg q.1 q.2) ⟨(elt q.1 q.2 : M), mem_adic q.1 q.2⟩

/-- Adapted families exist. For filtrations `F` of `M` and `G` of `M` refining `F` along `s`, a
family adapted to `G` regroups to one adapted to `F`. -/
theorem nonempty_adaptedFamily [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥) :
    Nonempty (AdaptedFamily F h) := sorry

/-- The value of `detLineAdicEquiv` on the wedges of an adapted family. With
`nonempty_adaptedFamily` this determines the isomorphism. -/
theorem coe_detLineAdicEquiv_tprod [I.IsMaximal] (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} (h₀ : F.N 0 = ⊤) (hh : F.N h = ⊥)
    (Y : AdaptedFamily F h)
    (x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (hx : ∀ a : Fin h, (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a) fun j ↦ 1 ⊗ₜ Submodule.Quotient.mk (Y.elt a j)) :
    (detLineAdicEquiv F h₀ hh (PiTensorProduct.tprod (A ⧸ I) x) :
        ExteriorAlgebra (A ⧸ I) (AdicGraded I M)) =
      (List.ofFn fun a : Fin h ↦ ExteriorAlgebra.ιMulti (A ⧸ I) (Y.rank a.rev) fun j ↦
        adicSymbol I (Y.deg a.rev j) ⟨(Y.elt a.rev j : M), Y.mem_adic a.rev j⟩).prod := sorry

/-- The comparison with the adic determinant does not change under refinement. -/
theorem detLineAdicEquiv_refine [I.IsMaximal] (F G : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (h₀ : s 0 = 0)
    (hFG : ∀ i ≤ h, F.N i = G.N (s i)) (x : F.detLine h) :
    detLineAdicEquiv G (h := s h) (by rw [← h₀, ← hFG 0 h.zero_le, hF₀])
      (by rw [← hFG h le_rfl, hFh]) (Ideal.Filtration.detLineRefineOfEqZero hs hFG h₀ x) =
      detLineAdicEquiv F hF₀ hFh x := sorry

/-- The adic determinant is functorial in isomorphisms. -/
noncomputable def adicDetCongr {M' : Type*} [AddCommGroup M'] [Module A M'] (I : Ideal A)
    (e : M ≃ₗ[A] M') : AdicDet I M ≃ₗ[A ⧸ I] AdicDet I M' := sorry

theorem detLineAdicEquiv_congr [I.IsMaximal] {M' : Type*} [AddCommGroup M'] [Module A M']
    (e : M ≃ₗ[A] M') (F : I.Filtration M) (G : I.Filtration M')
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (hG₀ : G.N 0 = ⊤) (hGh : G.N h = ⊥)
    (hG : ∀ i ≤ h, (F.N i).map e.toLinearMap = G.N i) (x : F.detLine h) :
    detLineAdicEquiv G hG₀ hGh (Ideal.Filtration.detLineCongr e hG x) =
      adicDetCongr I e (detLineAdicEquiv F hF₀ hFh x) := sorry

section BaseChange

variable {A' : Type*} [CommRing A'] [Algebra A A'] {J : Ideal A'} [Algebra (A ⧸ I) (A' ⧸ J)]
  [IsScalarTower A (A ⧸ I) (A' ⧸ J)] {M' : Type*} [AddCommGroup M'] [Module A' M']

/-- The base change map of adic determinants, for `A'` flat and `J = I A'`. -/
noncomputable def adicDetBaseChange [Module.Flat A A'] (hJ : J = I.map (algebraMap A A'))
    (e : A' ⊗[A] M ≃ₗ[A'] M') : AdicDet I M →ₛₗ[algebraMap (A ⧸ I) (A' ⧸ J)] AdicDet J M' := sorry

theorem adicDetBaseChange_injective [I.IsMaximal] [J.IsMaximal] [Module.Flat A A']
    (hJ : J = I.map (algebraMap A A')) (e : A' ⊗[A] M ≃ₗ[A'] M') :
    Function.Injective (adicDetBaseChange hJ e) := sorry

/-- The comparison with the adic determinant commutes with flat base change. -/
theorem detLineAdicEquiv_baseChange [I.IsMaximal] [J.IsMaximal] [Module.Flat A A']
    (hJ : J = I.map (algebraMap A A')) (e : A' ⊗[A] M ≃ₗ[A'] M')
    (F : I.Filtration M) (G : J.Filtration M')
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h : ℕ}
    (hF₀ : F.N 0 = ⊤) (hFh : F.N h = ⊥) (hG₀ : G.N 0 = ⊤) (hGh : G.N h = ⊥)
    (hG : ∀ i ≤ h, ((F.N i).baseChange A').map e.toLinearMap = G.N i)
    (hinj : ∀ i < h, Function.Injective ((F.N i).subtype.lTensor A')) (x : F.detLine h) :
    detLineAdicEquiv G hG₀ hGh (Ideal.Filtration.detLineBaseChangeEquiv e hG hinj (1 ⊗ₜ x)) =
      adicDetBaseChange hJ e (detLineAdicEquiv F hF₀ hFh x) := sorry

end BaseChange

/-- The filtration of `M ⧸ P` by the images of the steps. -/
def quotient (F : I.Filtration M) (P : Submodule A M) : I.Filtration (M ⧸ P) where
  N i := (F.N i).map P.mkQ
  mono i := Submodule.map_mono (F.mono i)
  smul_le i := by
    rw [← Submodule.map_smul'']
    exact Submodule.map_mono (F.smul_le i)

/-- The map of reduced subquotients `F.N a ⧸ F.N b → (F.N a + P) ⧸ (F.N b + P)`. -/
noncomputable def reducedSubquotientMkQ (F : I.Filtration M) (P : Submodule A M) (a b : ℕ) :
    F.ReducedSubquotient a b →ₗ[A ⧸ I] (quotient F P).ReducedSubquotient a b :=
  (Submodule.mapQ ((F.N b).comap (F.N a).subtype)
    (((quotient F P).N b).comap ((quotient F P).N a).subtype) (P.mkQ.submoduleMap (F.N a))
    fun z hz ↦ show P.mkQ z ∈ (F.N b).map P.mkQ from Submodule.mem_map_of_mem hz).baseChange (A ⧸ I)

/-- The quotient by a step has the same graded pieces before this step, and none after it. -/
theorem hasFiniteProjectiveGradedPieces_quotient (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M} (hP : F.N h = P) :
    (quotient F P).HasFiniteProjectiveGradedPieces := sorry

/-- The first `h` steps have the same determinant line on `M` and on `M ⧸ F.N h`. -/
noncomputable def detLineQuotientEquiv (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M} (hP : F.N h = P)
    [(quotient F P).HasFiniteProjectiveGradedPieces] :
    F.detLine h ≃ₗ[A ⧸ I] (quotient F P).detLine h := sorry

theorem detLineQuotientEquiv_tprod (F : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] {h : ℕ} {P : Submodule A M} (hP : F.N h = P)
    [(quotient F P).HasFiniteProjectiveGradedPieces]
    (x : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) (F.ReducedSubquotient a (a + 1)))
    (y : ∀ a : Fin h, projectiveDeterminant (A ⧸ I) ((quotient F P).ReducedSubquotient a (a + 1)))
    (hxy : ∀ a : Fin h, (y a : ExteriorAlgebra (A ⧸ I) ((quotient F P).ReducedSubquotient a (a + 1))) =
      ExteriorAlgebra.map (reducedSubquotientMkQ F P a (a + 1))
        (x a : ExteriorAlgebra (A ⧸ I) (F.ReducedSubquotient a (a + 1)))) :
    detLineQuotientEquiv F hP (PiTensorProduct.tprod (A ⧸ I) x) =
      PiTensorProduct.tprod (A ⧸ I) y := sorry

/-- **Common bottom step.** If the last steps `F.N h = G.N k = P` agree, elements of the determinant
lines of the steps before with the same adic determinant on `M ⧸ P` have the same adic determinant
on `M` after multiplication by an element of the determinant of `P`. -/
theorem detLineAdicEquiv_detLineSuccEquiv_eq [I.IsMaximal] (F G : I.Filtration M)
    [F.HasFiniteProjectiveGradedPieces] [G.HasFiniteProjectiveGradedPieces] {h k : ℕ}
    (hF₀ : F.N 0 = ⊤) (hG₀ : G.N 0 = ⊤) {P : Submodule A M} (hF : F.N h = P) (hG : G.N k = P)
    (hF' : F.N (h + 1) = ⊥) (hG' : G.N (k + 1) = ⊥)
    [(quotient F P).HasFiniteProjectiveGradedPieces]
    [(quotient G P).HasFiniteProjectiveGradedPieces] (x : F.detLine h) (y : G.detLine k)
    (hxy : detLineAdicEquiv (quotient F P) (h := h) (by simp [quotient, hF₀])
        (by simp [quotient, hF]) (detLineQuotientEquiv F hF x) =
      detLineAdicEquiv (quotient G P) (h := k) (by simp [quotient, hG₀])
        (by simp [quotient, hG]) (detLineQuotientEquiv G hG y))
    (u : F.detSubquotient (F.smul_le h)) :
    detLineAdicEquiv F hF₀ hF' (F.detLineSuccEquiv h (x ⊗ₜ u)) =
      detLineAdicEquiv G hG₀ hG' (G.detLineSuccEquiv k (y ⊗ₜ
        (F.reducedSubquotientCongr G (.refl A M) (by simp [hF, hG])
          (by simp [hF', hG'])).projectiveDeterminantCongr u)) := sorry

end Filtration

namespace DemazureFiltration

variable {A : Type*} [CommRing A] {I : Ideal A} {M : Type*} [AddCommGroup M] [Module A M]
  {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

/-- The comparison for a Demazure filtration. -/
noncomputable def detLineAdicEquiv [I.IsMaximal] (F : I.DemazureFiltration μ M) :
    F.detLine ≃ₗ[A ⧸ I] AdicDet I M :=
  Filtration.detLineAdicEquiv F.toFiltration F.N_zero F.N_sup_eq_bot

end DemazureFiltration

/-! ## D2. Canonical isomorphisms of determinant lines over a perfect ring -/

section Canonical

variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type u} [AddCommGroup Q]
  [Module (WittVector p A) Q] {κ κ' : Type} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

theorem isMaximal_map_span_natCast (hI : I = Ideal.span {(p : 𝕎 A)}) (K : Type*) [Field K]
    [CharP K p] [PerfectRing K p] [Algebra (𝕎 A) (𝕎 K)] :
    (I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal := sorry

theorem injective_lTensor_of_eq_span (hI : I = Ideal.span {(p : 𝕎 A)}) {S : Type*} [CommRing S]
    [PerfectRing S p] (hS : (p : S) = 0) [Algebra (𝕎 A) (𝕎 S)] :
    Function.Injective (I.subtype.lTensor (𝕎 S)) := by
  subst hI
  have := isReduced_of_perfectRing_of_natCast_eq_zero hS
  exact injective_lTensor_span_natCast_wittVector hS

/-- An isomorphism of determinant lines is canonical if at every perfect field it is the comparison
through the determinant of the `p`-adic graded module. The ideal is a variable, equal to `(p)`,
because base change replaces it by its extension. -/
def IsCanonicalDetLineEquiv (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) (e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine) : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [PerfectRing K p] (φ : A →+* K),
    letI := (WittVector.map (p := p) φ).toAlgebra
    have hK : Function.Injective (I.subtype.lTensor (𝕎 K)) :=
      injective_lTensor_of_eq_span hI (CharP.cast_eq_zero K p)
    haveI := isMaximal_map_span_natCast hI K
    ∀ x : F.detLine,
      DemazureFiltration.detLineAdicEquiv (G.baseChange (𝕎 K) hK)
          (G.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ e x)) =
        DemazureFiltration.detLineAdicEquiv (F.baseChange (𝕎 K) hK)
          (F.detLineBaseChangeEquiv (𝕎 K) hK (1 ⊗ₜ x))

theorem IsCanonicalDetLineEquiv.eq [PerfectRing A p] (hA : (p : A) = 0)
    {hI : I = Ideal.span {(p : 𝕎 A)}} {F : I.DemazureFiltration μ Q}
    {G : I.DemazureFiltration ν Q} {e e' : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine}
    (he : IsCanonicalDetLineEquiv hI F G e) (he' : IsCanonicalDetLineEquiv hI F G e') :
    e = e' := sorry


omit [Fact p.Prime] in
theorem aux {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A'] {I : Ideal A} {J : Ideal A'}
    [J.IsMaximal] [Algebra (A ⧸ I) (A' ⧸ J)] [IsScalarTower A (A ⧸ I) (A' ⧸ J)]
    {M M' : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
    (e : A' ⊗[A] M ≃ₗ[A'] M') {H F : I.Filtration M} {H' F' : J.Filtration M'}
    [H.HasFiniteProjectiveGradedPieces] [F.HasFiniteProjectiveGradedPieces]
    [H'.HasFiniteProjectiveGradedPieces] [F'.HasFiniteProjectiveGradedPieces]
    {h : ℕ} {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1)) (hs₀ : s 0 = 0)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (hF' : ∀ i ≤ h, H'.N i = F'.N (s i)) {k : ℕ} (hk : s h = k)
    (hinj : ∀ i, Function.Injective ((F.N i).subtype.lTensor A'))
    (hinjH : ∀ i < h, Function.Injective ((H.N i).subtype.lTensor A'))
    (hN : ∀ i ≤ h, ((H.N i).baseChange A').map e.toLinearMap = H'.N i)
    (hN₁ : ∀ i, ((F.N i).baseChange A').map e.toLinearMap = F'.N i)
    (h₀ : H'.N 0 = ⊤) (h₁ : H'.N h = ⊥) (h₀' : F'.N 0 = ⊤) (h₁' : F'.N k = ⊥) (x : H.detLine h) :
    Filtration.detLineAdicEquiv F' h₀' h₁' (Ideal.Filtration.detLineBaseChangeEquiv e
        (fun i _ ↦ hN₁ i) (fun i _ ↦ hinj i)
        (1 ⊗ₜ (LinearEquiv.trans (Ideal.Filtration.detLineRefineOfEqZero hs hF hs₀)
          (hk ▸ LinearEquiv.refl _ _ : F.detLine (s h) ≃ₗ[A ⧸ I] F.detLine k)) x)) =
      Filtration.detLineAdicEquiv H' h₀ h₁
        (Ideal.Filtration.detLineBaseChangeEquiv e hN hinjH (1 ⊗ₜ x)) := by
  subst hk
  have := Ideal.Filtration.detLineRefineOfEqZero_baseChange e hs hF hF' hs₀ hinjH hN
    (fun i _ ↦ hinj i) (fun i _ ↦ hN₁ i) x
  refine Eq.trans ?_ (Filtration.detLineAdicEquiv_refine H' F' h₀ h₁ hs hs₀ hF' _)
  rw [this]
  rfl

/-- Base change of a filtration. -/
noncomputable def bcFil {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A'] {I : Ideal A}
    {M : Type*} [AddCommGroup M] [Module A M] (H : I.Filtration M) :
    (I.map (algebraMap A A')).Filtration (A' ⊗[A] M) where
  N i := (H.N i).baseChange A'
  mono i := Submodule.baseChange_mono _ (H.mono i)
  smul_le i := by
    rw [← Submodule.baseChange_smul]
    exact Submodule.baseChange_mono _ (H.smul_le i)

/-- The refinement isomorphism to a Demazure filtration. -/
noncomputable def refineTo {A : Type*} [CommRing A] {I : Ideal A} {Q : Type*} [AddCommGroup Q]
    [Module A Q] {κ : Type*} [Fintype κ] {μ : κ → ℕ} (F : I.DemazureFiltration μ Q)
    (H : I.Filtration Q) [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s : ℕ → ℕ}
    (hs : ∀ i < h, s i ≤ s (i + 1))
    (hs₀ : s 0 = 0) (hsh : s h = univ.sup μ) (hF : ∀ i ≤ h, H.N i = F.N (s i)) :
    H.detLine h ≃ₗ[A ⧸ I] F.detLine :=
  LinearEquiv.trans (Ideal.Filtration.detLineRefineOfEqZero hs hF hs₀)
      (hsh ▸ LinearEquiv.refl _ _ : F.toFiltration.detLine (s h) ≃ₗ[A ⧸ I]
        F.toFiltration.detLine (univ.sup μ))

omit [Fact p.Prime] in
theorem aux2 {A : Type*} [CommRing A] {I : Ideal A} {Q : Type*} [AddCommGroup Q] [Module A Q]
    {κ : Type*} [Fintype κ] {μ : κ → ℕ} (F : I.DemazureFiltration μ Q) (H : I.Filtration Q)
    [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (hs₀ : s 0 = 0) (hsh : s h = univ.sup μ) (hF : ∀ i ≤ h, H.N i = F.N (s i))
    (A' : Type*) [CommRing A'] [Algebra A A'] [(I.map (algebraMap A A')).IsMaximal]
    (hK : Function.Injective (I.subtype.lTensor A'))
    [(bcFil (A' := A') H).HasFiniteProjectiveGradedPieces]
    (hinjH : ∀ i, Function.Injective ((H.N i).subtype.lTensor A'))
    (h₀ : (bcFil (A' := A') H).N 0 = ⊤) (h₁ : (bcFil (A' := A') H).N h = ⊥) (y : H.detLine h) :
    DemazureFiltration.detLineAdicEquiv (F.baseChange A' hK)
          (F.detLineBaseChangeEquiv A' hK (1 ⊗ₜ refineTo F H hs hs₀ hsh hF y)) =
        Filtration.detLineAdicEquiv (bcFil (A' := A') H) h₀ h₁
          (Ideal.Filtration.detLineBaseChangeEquiv (G := bcFil H) (.refl _ _)
            (fun i _ ↦ by simp [bcFil]) (fun i _ ↦ hinjH i) (1 ⊗ₜ y)) := by
  have key := aux (.refl _ _) (H := H) (F := F.toFiltration) (H' := bcFil H)
    (F' := (F.baseChange A' hK).toFiltration) hs hs₀ hF
    (fun i hi ↦ by simp [bcFil, hF i hi]) hsh (F.lTensor_subtype_N_injective hK)
    (fun i _ ↦ hinjH i) (fun i _ ↦ by simp [bcFil]) (fun i ↦ by simp) h₀ h₁
    (F.baseChange A' hK).N_zero (F.baseChange A' hK).N_sup_eq_bot y
  rw [Ideal.DemazureFiltration.detLineBaseChangeEquiv_apply]
  exact key

theorem exists_isCanonicalDetLineEquiv_of_refines (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q)
    [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s t : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (ht : ∀ i < h, t i ≤ t (i + 1)) (hs₀ : s 0 = 0) (ht₀ : t 0 = 0)
    (hsh : s h = univ.sup μ) (hth : t h = univ.sup ν)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (hG : ∀ i ≤ h, H.N i = G.N (t i)) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  refine ⟨(refineTo F H hs hs₀ hsh hF).symm.trans (refineTo G H ht ht₀ hth hG), ?_⟩
  intro K _ _ _ φ
  let := (WittVector.map (p := p) φ).toAlgebra
  have := isMaximal_map_span_natCast hI K
  intro hK x
  have hH₀ : H.N 0 = ⊤ := by rw [hF 0 h.zero_le, hs₀, F.N_zero]
  have hHh : H.N h = ⊥ := by rw [hF h le_rfl, hsh, F.N_sup_eq_bot]
  have hinjH (i : ℕ) : Function.Injective ((H.N i).subtype.lTensor (𝕎 K)) :=
    H.lTensor_subtype_N_injective hK hH₀ i
      fun j _ ↦ Ideal.Filtration.HasFiniteProjectiveGradedPieces.projective_reducedSubquotient_succ j
  have : (bcFil (A' := 𝕎 K) H).HasFiniteProjectiveGradedPieces :=
    Ideal.Filtration.HasFiniteProjectiveGradedPieces.baseChange (F := H) (.refl _ _) hinjH
      fun i ↦ by simp [bcFil]
  have h₀ : (bcFil (A' := 𝕎 K) H).N 0 = ⊤ := by simp [bcFil, hH₀]
  have h₁ : (bcFil (A' := 𝕎 K) H).N h = ⊥ := by simp [bcFil, hHh]
  have h2 := aux2 G H ht ht₀ hth hG (𝕎 K) hK hinjH h₀ h₁ ((refineTo F H hs hs₀ hsh hF).symm x)
  have h1 := aux2 F H hs hs₀ hsh hF (𝕎 K) hK hinjH h₀ h₁ ((refineTo F H hs hs₀ hsh hF).symm x)
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [LinearEquiv.trans_apply]
  exact h2.trans h1.symm

end Canonical
end TauCeti
#print axioms TauCeti.exists_isCanonicalDetLineEquiv_of_refines
