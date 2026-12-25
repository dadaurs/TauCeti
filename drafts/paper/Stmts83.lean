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

/-- The pullback of a section along a map of functors. -/
noncomputable def pullbackSection (η : F ⟶ G) {M : PointModule G} (s : M.sections) :
    ((pullback η).obj M).sections := sorry

theorem eval_pullbackSection (η : F ⟶ G) {M : PointModule G} (s : M.sections) {A : PerfAlg.{u} p}
    (x : F.obj A) : eval (pullbackSection η s) x = eval s (η.app A x) := sorry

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

theorem PointModule.pow_smul {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {A : PerfAlg.{u} p}
    {x : F.obj A} (r : A.obj) (a : M.value x) (m : ℕ) :
    PointModule.pow (r • a) m = r ^ m • PointModule.pow a m := sorry

theorem PointModule.IsVectorBundle.pullback {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G)
    {M : PointModule G} {r : ℕ} (hM : M.IsVectorBundle r) :
    ((PointModule.pullback η).obj M).IsVectorBundle r := sorry

theorem PointModule.IsVectorBundle.tensorPow {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    (hM : M.IsVectorBundle 1) (m : ℕ) :
    PointModule.IsVectorBundle (F := F) (TauCeti.tensorPow M m) 1 := sorry

/-- Over a field, a line has a generator. -/
theorem PointModule.IsVectorBundle.exists_generator {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    (hM : M.IsVectorBundle 1) {K : PerfAlg.{u} p} (hK : IsField K.obj) (x : F.obj K) :
    ∃ g : M.value x, g ≠ 0 ∧ ∀ a : M.value x, ∃ r : K.obj, a = r • g := sorry

/-- Over a field, scalars can be compared on a tensor of nonzero elements. -/
theorem PointModule.smul_tmul_injective {F G : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    {N : PointModule G} {K : PerfAlg.{u} p} (hK : IsField K.obj) {x : F.obj K} {y : G.obj K}
    {a : M.value x} {b : N.value y}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective fun r : K.obj ↦ (r • (a ⊗ₜ b) : M.value x ⊗[K.obj] N.value y) := sorry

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

/-- Two filtrations which refine the same filtration have a canonical isomorphism. The coarse
filtration `H` need not have a Demazure type. -/
theorem exists_isCanonicalDetLineEquiv_of_refines (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.Filtration Q)
    [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s t : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
    (ht : ∀ i < h, t i ≤ t (i + 1)) (hs₀ : s 0 = 0) (ht₀ : t 0 = 0)
    (hsh : s h = univ.sup μ) (hth : t h = univ.sup ν)
    (hF : ∀ i ≤ h, H.N i = F.N (s i)) (hG : ∀ i ≤ h, H.N i = G.N (t i)) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := sorry

/-- Canonical isomorphisms exist if they exist on a finite family that is jointly a v-cover. -/
theorem exists_isCanonicalDetLineEquiv_of_isVCover [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) {ι : Type} [_root_.Finite ι] {B : ι → Type u}
    [∀ k, CommRing (B k)] [∀ k, PerfectRing (B k) p] (hB : ∀ k, (p : B k) = 0)
    (f : ∀ k, A →+* B k) (hf : (RingHom.pi f).IsVCover)
    (h : ∀ k, letI := (WittVector.map (p := p) (f k)).toAlgebra
      have hk := injective_lTensor_of_eq_span (S := B k) hI (hB k)
      ∃ e, IsCanonicalDetLineEquiv (p := p)
        (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
        (F.baseChange (𝕎 (B k)) hk) (G.baseChange (𝕎 (B k)) hk) e) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := sorry

theorem existsUnique_isCanonicalDetLineEquiv [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) :
    ∃! e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := sorry

/-- Canonical isomorphisms are stable under base change. -/
theorem IsCanonicalDetLineEquiv.baseChange {hI : I = Ideal.span {(p : 𝕎 A)}}
    {F : I.DemazureFiltration μ Q} {G : I.DemazureFiltration ν Q}
    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e)
    {B : Type u} [CommRing B] [PerfectRing B p] (hB : (p : B) = 0) (f : A →+* B) :
    letI := (WittVector.map (p := p) f).toAlgebra
    have hk := injective_lTensor_of_eq_span (S := B) hI hB
    IsCanonicalDetLineEquiv (p := p)
      (by rw [hI, Ideal.map_span, Set.image_singleton, map_natCast])
      (F.baseChange (𝕎 B) hk) (G.baseChange (𝕎 B) hk)
      ((F.detLineBaseChangeEquiv (𝕎 B) hk).symm ≪≫ₗ
        e.baseChange (𝕎 A ⧸ I) (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) _ _ ≪≫ₗ
          G.detLineBaseChangeEquiv (𝕎 B) hk) := sorry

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
    (he : IsCanonicalDetLineEquiv rfl F G e) (x : (wittDetLine p n).value Λ) :
    LinearEquiv.toLinearMap e (wittDetLineMap Λ F x) = wittDetLineMap Λ G x := sorry

/-- **Base change.** The transition map of `wittDetLine` along `f : A ⟶ B` is the base change of the
determinant line of any filtration `F` of `W(A)ⁿ ⧸ Λ`. With `bijective_wittDetLineMap` this says that
`wittDetLine` is `det (W(A)ⁿ ⧸ Λ)` compatibly with all maps of perfect rings. -/
theorem wittDetLineMap_restrict {A B : PerfAlg.{u} p} (f : A ⟶ B)
    (Λ : (effectiveWittLatticeSubfunctor p n).toFunctor.obj A)
    (Λ' : (effectiveWittLatticeSubfunctor p n).toFunctor.obj B)
    (hΛ : (effectiveWittLatticeSubfunctor p n).toFunctor.map f Λ = Λ')
    [Algebra (𝕎 A.obj) (𝕎 B.obj)]
    (halg : algebraMap (𝕎 A.obj) (𝕎 B.obj) = WittVector.map f.hom.hom)
    [Algebra (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}) (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)})]
    [IsScalarTower (𝕎 A.obj) (𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)})
      (𝕎 B.obj ⧸ Ideal.span {(p : 𝕎 B.obj)})]
    {κ : Type} [Fintype κ] {μ : κ → ℕ}
    (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) (show WittLattice n A from Λ.val)))
    (G : (Ideal.span {(p : 𝕎 B.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) (show WittLattice n B from Λ'.val)))
    (e : 𝕎 B.obj ⊗[𝕎 A.obj] RelQuotient (standard _ _ _) (show WittLattice n A from Λ.val)
      ≃ₗ[𝕎 B.obj] RelQuotient (standard _ _ _) (show WittLattice n B from Λ'.val))
    (he : IsRelQuotientBaseChange f e)
    (hG : ∀ i ≤ univ.sup μ, ((F.N i).baseChange (𝕎 B.obj)).map e.toLinearMap = G.N i)
    (hinj : ∀ i < univ.sup μ, Function.Injective ((F.N i).subtype.lTensor (𝕎 B.obj)))
    (x : (wittDetLine p n).value Λ) :
    wittDetLineMap Λ' G ((wittDetLine p n).restrict f hΛ x) =
      (Ideal.Filtration.detLineBaseChangeEquiv e hG hinj).toLinearMap
        (1 ⊗ₜ wittDetLineMap Λ F x) := sorry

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

/-! ## E1a. Local existence of chains -/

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

/-! ## E1b. Natural functions on chains -/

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

N1a: the functor, sections, pullback, full faithfulness, morphisms. N1b: essential surjectivity,
tensor powers with their action on sections, exterior powers. -/

/-- The functor of points of a scheme on perfect rings. -/
noncomputable abbrev perfectPoints (p : ℕ) (Y : Scheme.{u}) : PerfAlg.{u} p ⥤ Type u :=
  ObjectProperty.ι _ ⋙ Scheme.Spec.rightOp ⋙ yoneda.obj Y

/-- The map of functors of points induced by a morphism of schemes. -/
noncomputable abbrev perfectPointsMap (p : ℕ) {Y Z : Scheme.{u}} (g : Y ⟶ Z) :
    perfectPoints p Y ⟶ perfectPoints p Z :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ (yoneda.map g))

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

/-- An element of `Γ(Spec A, x^* E)` as an element of the value of the module of points at `x`. -/
def pointModuleValue {Y : Scheme.{u}} (E : Y.Modules) {A : PerfAlg.{u} p}
    (x : (perfectPoints p Y).obj A) (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).value x := a

/-- Sections of the module of points are sections. -/
noncomputable def pointModuleSectionsEquiv {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] : ((pointModuleFunctor p Y).obj E).sections ≃ Γ(E, ⊤) := sorry

/-- The value at `x` of the section of the module of points given by `s` is the pullback `x^* s`. -/
theorem eval_pointModuleSectionsEquiv_symm {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] (s : Γ(E, ⊤)) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A) :
    PointModule.eval ((pointModuleSectionsEquiv (p := p) E).symm s) x =
      pointModuleValue E x (Scheme.Hom.pullbackSections x E ⊤ s) := sorry

/-- **Pullback.** The module of points of `g^* E` is the pullback of that of `E` along the map of
functors of points, naturally in `E`. -/
noncomputable def pointModuleFunctorPullbackIso (p : ℕ) [Fact p.Prime] {Y Y' : Scheme.{u}}
    (g : Y' ⟶ Y) :
    pointModuleFunctor p Y ⋙ PointModule.pullback (perfectPointsMap p g) ≅
      Scheme.Modules.pullback g ⋙ pointModuleFunctor p Y' := sorry

/-- The pullback isomorphism on values is `y^* g^* E ≅ (y ≫ g)^* E`. -/
theorem appAt_pointModuleFunctorPullbackIso_hom {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (E : Y.Modules)
    {A : PerfAlg.{u} p} (y : (perfectPoints p Y').obj A)
    (a : Γ((Scheme.Modules.pullback (y ≫ g)).obj E, ⊤)) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (pointModuleValue (p := p) (A := A) E (y ≫ g) a) =
      pointModuleValue ((Scheme.Modules.pullback g).obj E) y
        (((Scheme.Modules.pullbackComp y g).inv.app E).app ⊤ a) := sorry

/-- On sections, the pullback isomorphism is the pullback of sections. -/
theorem appAt_pointModuleFunctorPullbackIso_hom_eval {Y Y' : Scheme.{u}} [Y.IsPerfect p]
    [Y'.IsPerfect p] (g : Y' ⟶ Y) (E : Y.Modules) [E.IsQuasicoherent] (s : Γ(E, ⊤))
    {A : PerfAlg.{u} p} (y : (perfectPoints p Y').obj A) :
    PointModule.appAt ((pointModuleFunctorPullbackIso p g).hom.app E) y
        (PointModule.eval ((pointModuleSectionsEquiv (p := p) E).symm s) (y ≫ g)) =
      PointModule.eval ((pointModuleSectionsEquiv (p := p) _).symm (g.pullbackSections E ⊤ s)) y :=
  sorry

theorem bijective_map_pointModuleFunctor {Y : Scheme.{u}} [Y.IsPerfect p] (E E' : Y.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    Function.Bijective ((pointModuleFunctor p Y).map : (E ⟶ E') → _) := sorry

/-- Morphisms from a perfect scheme are natural transformations of the functors of points. -/
theorem bijective_perfectPointsMap {Y Z : Scheme.{u}} [Y.IsPerfect p] :
    Function.Bijective (perfectPointsMap p : (Y ⟶ Z) → _) := sorry

/-! ### N1b -/

/-- Vector bundles on a perfect scheme are the vector bundles on its functor of points. -/
theorem exists_pointModuleFunctor_iso {Y : Scheme.{u}} [Y.IsPerfect p] {r : ℕ}
    (M : PointModule (perfectPoints p Y)) (hM : M.IsVectorBundle r) :
    ∃ E : FiniteLocallyFreeSheaf Y, (∀ y, E.rank y = r) ∧
      Nonempty ((pointModuleFunctor p Y).obj E.obj ≅ M) := sorry

/-- The converse: the module of points of a vector bundle of rank `r` is one. -/
theorem isVectorBundle_pointModuleFunctor {Y : Scheme.{u}} {r : ℕ} (E : FiniteLocallyFreeSheaf Y)
    (hE : ∀ y, E.rank y = r) : ((pointModuleFunctor p Y).obj E.obj).IsVectorBundle r := sorry

/-- Tensor products of quasi-coherent modules. -/
noncomputable def pointModuleTensorIso (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} (E E' : Y.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] :
    (pointModuleFunctor p Y).obj (E ⊗ E') ≅
      (pointModuleFunctor p Y).obj E ⊗ (pointModuleFunctor p Y).obj E' := sorry

theorem pointModuleTensorIso_hom_naturality {Y : Scheme.{u}} {E E' G G' : Y.Modules}
    [E.IsQuasicoherent] [E'.IsQuasicoherent] [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (φ : E ⟶ G) (φ' : E' ⟶ G') :
    (pointModuleFunctor p Y).map (φ ⊗ₘ φ') ≫ (pointModuleTensorIso p G G').hom =
      (pointModuleTensorIso p E E').hom ≫
        ((pointModuleFunctor p Y).map φ ⊗ₘ (pointModuleFunctor p Y).map φ') := sorry

/-- Tensor powers, by iterating `pointModuleTensorIso`. -/
noncomputable def pointModuleTensorPowIso (p : ℕ) [Fact p.Prime] {Y : Scheme.{u}} (E : Y.Modules)
    [E.IsQuasicoherent] (m : ℕ) :
    (pointModuleFunctor p Y).obj (tensorPow E m) ≅
      tensorPow ((pointModuleFunctor p Y).obj E) m := sorry

theorem pointModuleTensorPowIso_hom_naturality {Y : Scheme.{u}} {E G : Y.Modules}
    [E.IsQuasicoherent] [G.IsQuasicoherent] (φ : E ⟶ G) (m : ℕ) :
    (pointModuleFunctor p Y).map (tensorPowMap φ m) ≫ (pointModuleTensorPowIso p G m).hom =
      (pointModuleTensorPowIso p E m).hom ≫
        tensorPowMap ((pointModuleFunctor p Y).map φ) m := sorry

/-- The isomorphism carries the `m`-th power of an element `a` of `Γ(Spec A, x^* E)` to the power of
the corresponding element of the module of points. -/
theorem appAt_pointModuleTensorPowIso_hom {Y : Scheme.{u}} (E : Y.Modules) [E.IsQuasicoherent]
    (m : ℕ) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A)
    (a : Γ((Scheme.Modules.pullback x).obj E, ⊤)) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        (pointModuleValue _ x (((Scheme.Modules.pullback x).mapTensorPowIso E m).inv.app ⊤
          (Scheme.Modules.tensorPowSection a m))) =
      PointModule.pow (pointModuleValue E x a) m := sorry

/-- The isomorphism carries powers of sections to powers of sections. -/
theorem appAt_pointModuleTensorPowIso_hom_eval {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
    [E.IsQuasicoherent] (m : ℕ) (s : Γ(E, ⊤)) {A : PerfAlg.{u} p} (x : (perfectPoints p Y).obj A) :
    PointModule.appAt (pointModuleTensorPowIso p E m).hom x
        (PointModule.eval ((pointModuleSectionsEquiv (p := p) (tensorPow E m)).symm
          (Scheme.Modules.tensorPowSection s m)) x) =
      PointModule.pow (PointModule.eval ((pointModuleSectionsEquiv (p := p) E).symm s) x) m := sorry

/-- Compatibility of tensor powers with pullback. -/
theorem pointModuleTensorPowIso_pullback {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) (E : Y.Modules)
    [E.IsQuasicoherent] (m : ℕ) :
    (PointModule.pullback (perfectPointsMap p g)).map (pointModuleTensorPowIso p E m).hom ≫
        (PointModule.pullbackTensorPowIso (perfectPointsMap p g) _ m).hom ≫
          tensorPowMap ((pointModuleFunctorPullbackIso p g).hom.app E) m =
      (pointModuleFunctorPullbackIso p g).hom.app (tensorPow E m) ≫
        (pointModuleFunctor p Y').map ((Scheme.Modules.pullback g).mapTensorPowIso E m).hom ≫
          (pointModuleTensorPowIso p ((Scheme.Modules.pullback g).obj E) m).hom := sorry

/-- Compatibility with `(E ^ m) ^ k ≅ E ^ (m * k)`. -/
theorem pointModuleTensorPowIso_tensorPowMulIso {Y : Scheme.{u}} (E : Y.Modules)
    [E.IsQuasicoherent] (m k : ℕ) :
    (pointModuleFunctor p Y).map (tensorPowMulIso E m k).hom ≫
        (pointModuleTensorPowIso p E (m * k)).hom =
      (pointModuleTensorPowIso p (tensorPow E m) k).hom ≫
        tensorPowMap (pointModuleTensorPowIso p E m).hom k ≫
          (tensorPowMulIso ((pointModuleFunctor p Y).obj E) m k).hom := sorry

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
        π ≫ e.hom = e'.hom ≫ perfectPointsMap p g ∧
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

/-- Sections of powers of an ample line bundle generate it at the points with values in a field. -/
theorem exists_section_ne_zero_of_isAmple {Y : Scheme.{u}} {L : InvertibleSheaf Y}
    (hL : (LineBundleClass.mk L).IsAmple) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (x : (perfectPoints p Y).obj K) :
    ∃ m > 0, ∃ s : ((pointModuleFunctor p Y).obj (tensorPow L.obj m)).sections,
      PointModule.eval s x ≠ 0 := sorry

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

/-! ## P7a. Sections of powers of the determinant line on `Gr_{S ∪ {μ}}` -/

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

/-- (E) A section of a positive power on `Gr_S` extends to `Gr_{S ∪ {μ}}` after a `p`-power. -/
theorem eventually_exists_section_eq_pow {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {m : ℕ} (hm : 0 < m)
    (t : (schubertDetPow.{u} p n S m).sections) :
    ∀ᶠ e in Filter.atTop, ∃ w : (schubertDetPow.{u} p n (insert μ S) (m * p ^ e)).sections,
      ∀ (A : PerfAlg.{u} p) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A)
        (hΛ : Λ.val ∈ (wittTypeSubfunctor p n S).obj A),
        PointModule.eval w Λ =
          PointModule.appAt (tensorPowMulIso (wittDetLine p n) m (p ^ e)).hom
            ((wittTypeι p n (insert μ S)).app A Λ)
            (PointModule.pow (M := tensorPow (wittDetLine p n) m)
              (x := (wittTypeι p n (insert μ S)).app A Λ) (PointModule.eval t ⟨Λ.val, hΛ⟩)
              (p ^ e)) := sorry

/-- (V) At a point of exact type `μ` there is a section that vanishes on `Gr_S` and not there. -/
theorem exists_section_ne_zero_of_hasExactType {S : Set (Fin n → ℕ)} (hS : S.Finite)
    {μ : Fin n → ℕ} (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) (hΛ : HasExactType μ Λ.val) :
    ∃ m > 0, ∃ w : (schubertDetPow.{u} p n (insert μ S) m).sections, PointModule.eval w Λ ≠ 0 ∧
      ∀ (A : PerfAlg.{u} p) (Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj A),
        Λ'.val ∈ (wittTypeSubfunctor p n S).obj A → PointModule.eval w Λ' = 0 := sorry

/-- (V) Two points of exact type `μ` are separated. -/
theorem exists_sections_separating_of_hasExactType {S : Set (Fin n → ℕ)} (hS : S.Finite)
    {μ : Fin n → ℕ} (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K} (hΛ : HasExactType μ Λ.val)
    (hΛ' : HasExactType μ Λ'.val) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 ∧
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := sorry

/-! ## P7b. Sections separate the points -/

/-- A lattice in `Gr_{S ∪ {μ}}` over a field lies in `Gr_S` or has exact type `μ`. -/
theorem mem_or_hasExactType {S : Set (Fin n → ℕ)} {μ : Fin n → ℕ}
    (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨ TypeLE μ ν) {K : PerfAlg.{u} p}
    (hK : IsField K.obj) (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) :
    Λ.val ∈ (wittTypeSubfunctor p n S).obj K ∨ HasExactType μ Λ.val := sorry

omit [Fact p.Prime] in
theorem appAt_injective {F : PerfAlg.{u} p ⥤ Type u} {M N : PointModule F} (φ : M ≅ N)
    {A : PerfAlg.{u} p} (x : F.obj A) : Function.Injective (PointModule.appAt φ.hom x) := by
  intro a b h
  have (c : M.value x) : PointModule.appAt φ.inv x (PointModule.appAt φ.hom x c) = c := by
    change (φ.hom ≫ φ.inv).app _ c = c
    rw [φ.hom_inv_id]
    rfl
  rw [← this a, h, this]

omit [Fact p.Prime] in
theorem appAt_ne_zero {F : PerfAlg.{u} p ⥤ Type u} {M N : PointModule F} (φ : M ≅ N)
    {A : PerfAlg.{u} p} (x : F.obj A) {a : M.value x} (ha : a ≠ 0) :
    PointModule.appAt φ.hom x a ≠ 0 :=
  fun h ↦ ha (appAt_injective φ x (h.trans (map_zero _).symm))

/-- Mapping a section by an isomorphism keeps it nonzero at a point. -/
theorem exists_ne_zero_of_iso {F : PerfAlg.{u} p ⥤ Type u} {M N : PointModule F} (φ : M ≅ N)
    {A : PerfAlg.{u} p} (x : F.obj A) (h : ∃ s : M.sections, PointModule.eval s x ≠ 0) :
    ∃ s : N.sections, PointModule.eval s x ≠ 0 := by
  obtain ⟨s, hs⟩ := h
  refine ⟨PointModule.mapSection φ.hom s, ?_⟩
  rw [PointModule.eval_mapSection]
  exact appAt_ne_zero φ x hs

/-- The ample model generates powers of the determinant line at points of `Gr_S`. -/
theorem exists_ne_zero_of_hasAmpleModel {S : Set (Fin n → ℕ)} (hmod : HasAmpleModel.{u} p n S)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) (Λ : (wittTypeSubfunctor p n S).toFunctor.obj K) :
    ∃ m > 0, ∃ t : (schubertDetPow.{u} p n S m).sections, PointModule.eval t Λ ≠ 0 := by
  obtain ⟨X, _, _, hX, e, L, hL, ⟨θ⟩⟩ := hmod
  obtain ⟨m, hm, s, hs⟩ := exists_section_ne_zero_of_isAmple hL hK (e.hom.app K Λ)
  refine ⟨m, hm, ?_⟩
  have h₁ := exists_ne_zero_of_iso (pointModuleTensorPowIso p L.obj m) _ ⟨s, hs⟩
  obtain ⟨s₁, hs₁⟩ := h₁
  have h₂ : ∃ s : ((PointModule.pullback e.hom).obj
      (tensorPow ((pointModuleFunctor p _).obj L.obj) m)).sections, PointModule.eval s Λ ≠ 0 :=
    ⟨PointModule.pullbackSection e.hom s₁, by rwa [PointModule.eval_pullbackSection]⟩
  exact exists_ne_zero_of_iso (PointModule.pullbackTensorPowIso (wittTypeι p n S) _ m).symm Λ
    (exists_ne_zero_of_iso (tensorPowMapIso θ m) Λ
      (exists_ne_zero_of_iso (PointModule.pullbackTensorPowIso e.hom _ m) Λ h₂))

theorem exists_section_ne_zero {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) :
    ∃ m > 0, ∃ s : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 := by
  obtain h | h := mem_or_hasExactType hμ hK Λ
  · obtain ⟨m, hm, t, ht⟩ := exists_ne_zero_of_hasAmpleModel hmod hK ⟨Λ.val, h⟩
    obtain ⟨e, w, hw⟩ := (eventually_exists_section_eq_pow hS hmod hμ hμS hm t).exists
    refine ⟨m * p ^ e, by have := (Fact.out : p.Prime).pos; positivity, w, ?_⟩
    rw [hw K Λ h]
    exact appAt_ne_zero _ _ (PointModule.IsVectorBundle.pow_ne_zero
      (isVectorBundle_wittDetLine.tensorPow m) hK ht _)
  · obtain ⟨m, hm, w, hw, -⟩ := exists_section_ne_zero_of_hasExactType hS hμS hK Λ h
    exact ⟨m, hm, w, hw⟩

omit [Fact p.Prime] in
theorem pow_eq_zero_of_eq_zero {F : PerfAlg.{u} p ⥤ Type u} {M : PointModule F}
    {A : PerfAlg.{u} p} {x : F.obj A} {a : M.value x} (ha : a = 0) {m : ℕ} (hm : 0 < m) :
    PointModule.pow a m = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  subst ha
  exact zero_tmul _ _

/-- Sections can be raised to powers. -/
theorem exists_section_eval_eq_pow {S : Set (Fin n → ℕ)} {m : ℕ}
    (s : (schubertDetPow.{u} p n S m).sections) (k : ℕ) :
    ∃ s' : (schubertDetPow.{u} p n S (m * k)).sections,
      ∀ (A : PerfAlg.{u} p) (x : (wittTypeSubfunctor p n S).toFunctor.obj A),
        PointModule.eval s' x =
          PointModule.appAt (tensorPowMulIso (wittDetLine p n) m k).hom ((wittTypeι p n S).app A x)
            (PointModule.pow (M := tensorPow (wittDetLine p n) m)
              (x := (wittTypeι p n S).app A x) (PointModule.eval s x) k) := by
  let j := PointModule.pullbackTensorPowIso (wittTypeι p n S) (tensorPow (wittDetLine p n) m) k
  refine ⟨PointModule.mapSection ((PointModule.pullback (wittTypeι p n S)).map
    (tensorPowMulIso (wittDetLine p n) m k).hom)
      (PointModule.mapSection j.inv (PointModule.sectionPow s k)), fun A x ↦ ?_⟩
  rw [PointModule.eval_mapSection, PointModule.eval_mapSection, PointModule.eval_sectionPow]
  have h : PointModule.appAt j.inv x (PointModule.pow (PointModule.eval s x) k) =
      PointModule.pow (M := tensorPow (wittDetLine p n) m) (x := (wittTypeι p n S).app A x)
        (PointModule.eval s x) k := by
    apply appAt_injective j x
    refine Eq.trans ?_ (PointModule.appAt_pullbackTensorPowIso_hom_pow (wittTypeι p n S)
      (tensorPow (wittDetLine p n) m) k x (PointModule.eval s x)).symm
    change (j.inv ≫ j.hom).app _ _ = _
    rw [j.inv_hom_id]
    rfl
  exact congrArg (PointModule.appAt (tensorPowMulIso (wittDetLine p n) m k).hom
    ((wittTypeι p n S).app A x)) h

/-- The order of the two sections in the separation statement can be chosen. -/
theorem separating_symm {S : Set (Fin n → ℕ)} {K : PerfAlg.{u} p}
    {Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj K}
    (h : ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n S m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n S m).sections, PointModule.eval s Λ ≠ 0 ∧
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  obtain ⟨m, hm, s, t, h⟩ := h
  by_cases hs : PointModule.eval s Λ = 0
  · refine ⟨m, hm, t, s, fun ht ↦ h ?_, h.symm⟩
    rw [hs, ht, zero_tmul, zero_tmul]
  · exact ⟨m, hm, s, t, hs, h⟩

/-- A section that vanishes at one of two points only separates them, if the other is generated. -/
theorem exists_separating_of_eq_zero {S : Set (Fin n → ℕ)} {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj K}
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {w : (schubertDetPow.{u} p n S m).sections}
    (hw : PointModule.eval w Λ ≠ 0) (hw' : PointModule.eval w Λ' = 0)
    {v : (schubertDetPow.{u} p n S m').sections} (hv : PointModule.eval v Λ' ≠ 0) :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n S m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  obtain ⟨w₁, hw₁⟩ := exists_section_eval_eq_pow w m'
  obtain ⟨v₁, hv₁⟩ := exists_section_eval_eq_pow v m
  have h₁ : PointModule.eval w₁ Λ ≠ 0 := by
    rw [hw₁]
    exact appAt_ne_zero _ _
      ((isVectorBundle_wittDetLine.tensorPow m).pow_ne_zero hK hw _)
  have h₂ : PointModule.eval w₁ Λ' = 0 := by
    rw [hw₁]
    exact (congrArg _ (pow_eq_zero_of_eq_zero (M := tensorPow (wittDetLine p n) m)
      (x := (wittTypeι p n S).app K Λ') hw' hm')).trans (map_zero _)
  have h₃ : ∃ v₂ : (schubertDetPow.{u} p n S (m * m')).sections, PointModule.eval v₂ Λ' ≠ 0 := by
    rw [mul_comm m m']
    refine ⟨v₁, ?_⟩
    rw [hv₁]
    exact appAt_ne_zero _ _
      ((isVectorBundle_wittDetLine.tensorPow m').pow_ne_zero hK hv _)
  obtain ⟨v₂, hv₂⟩ := h₃
  refine ⟨m * m', by positivity, w₁, v₂, fun h ↦ ?_⟩
  rw [h₂, tmul_zero] at h
  have := PointModule.smul_tmul_injective hK h₁ hv₂ (a₁ := 1) (a₂ := 0)
    (by simp only [one_smul, zero_smul]; exact h)
  obtain ⟨x, y, hxy⟩ := hK.exists_pair_ne
  exact hxy (by rw [← one_mul x, ← one_mul y, this, zero_mul, zero_mul])

/-- Proportionality of two pairs of elements of lines over a field is detected on `p ^ e`-th powers. -/
theorem pow_tmul_ne {F G : PerfAlg.{u} p ⥤ Type u} {M : PointModule F} {N : PointModule G}
    (hM : M.IsVectorBundle 1) (hN : N.IsVectorBundle 1) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {x : F.obj K} {y : G.obj K} {a b : M.value x} {a' b' : N.value y}
    (h : (a ⊗ₜ[K.obj] b' : M.value x ⊗[K.obj] N.value y) ≠ b ⊗ₜ a') (e : ℕ) :
    (PointModule.pow a (p ^ e) ⊗ₜ[K.obj] PointModule.pow b' (p ^ e) :
      (tensorPow M (p ^ e) : PointModule F).value x ⊗[K.obj]
        (tensorPow N (p ^ e) : PointModule G).value y) ≠
      PointModule.pow b (p ^ e) ⊗ₜ PointModule.pow a' (p ^ e) := by
  obtain ⟨g, hg, H⟩ := hM.exists_generator hK x
  obtain ⟨g', hg', H'⟩ := hN.exists_generator hK y
  obtain ⟨r, rfl⟩ := H a
  obtain ⟨s, rfl⟩ := H b
  obtain ⟨r', rfl⟩ := H' a'
  obtain ⟨s', rfl⟩ := H' b'
  intro h'
  simp only [PointModule.pow_smul, smul_tmul_smul, ← mul_pow] at h h'
  have := PointModule.smul_tmul_injective hK (hM.pow_ne_zero hK hg (p ^ e))
    (hN.pow_ne_zero hK hg' (p ^ e)) h'
  have hinj : Function.Injective fun x : K.obj ↦ x ^ p ^ e := by
    have h := (PerfectRing.bijective_frobenius (R := K.obj) (p := p)).injective.iterate e
    rwa [show (fun x : K.obj ↦ x ^ p)^[e] = _ from pow_iterate p e] at h
  exact h (congrArg (· • _) (hinj this))

omit [Fact p.Prime] in
/-- The tensor comparison is invariant under isomorphisms. -/
theorem appAt_tmul_ne {F G : PerfAlg.{u} p ⥤ Type u} {M M' : PointModule F} {N N' : PointModule G}
    (φ : M ≅ M') (ψ : N ≅ N') {K : PerfAlg.{u} p} {x : F.obj K} {y : G.obj K}
    {a b : M.value x} {a' b' : N.value y}
    (h : (a ⊗ₜ[K.obj] b' : M.value x ⊗[K.obj] N.value y) ≠ b ⊗ₜ a') :
    (PointModule.appAt φ.hom x a ⊗ₜ[K.obj] PointModule.appAt ψ.hom y b' :
      M'.value x ⊗[K.obj] N'.value y) ≠
        PointModule.appAt φ.hom x b ⊗ₜ PointModule.appAt ψ.hom y a' := by
  have h₁ (c : M.value x) : PointModule.appAt φ.inv x (PointModule.appAt φ.hom x c) = c :=
    appAt_injective φ x (by
      change (φ.hom ≫ φ.inv ≫ φ.hom).app _ c = _
      rw [φ.inv_hom_id, Category.comp_id])
  have h₂ (c : N.value y) : PointModule.appAt ψ.inv y (PointModule.appAt ψ.hom y c) = c :=
    appAt_injective ψ y (by
      change (ψ.hom ≫ ψ.inv ≫ ψ.hom).app _ c = _
      rw [ψ.inv_hom_id, Category.comp_id])
  intro h'
  have := congrArg (TensorProduct.map (PointModule.appAt φ.inv x).hom
    (PointModule.appAt ψ.inv y).hom) h'
  rw [map_tmul, map_tmul] at this
  exact h ((congrArg₂ (· ⊗ₜ ·) (h₁ a) (h₂ b')).symm.trans
    (this.trans (congrArg₂ (· ⊗ₜ ·) (h₁ b) (h₂ a'))))

/-- Points of `Gr_S` are separated by sections over `Gr_S`. -/
theorem exists_tmul_ne_of_hasAmpleModel {S : Set (Fin n → ℕ)} (hmod : HasAmpleModel.{u} p n S)
    {K : PerfAlg.{u} p} (hK : IsField K.obj) {Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj K}
    (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n S m).sections,
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n S m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  obtain ⟨X, _, _, hX, e, L, hL, ⟨θ⟩⟩ := hmod
  have hne' : e.hom.app K Λ ≠ e.hom.app K Λ' := fun h ↦
    hne (((e.app K).toEquiv.injective h))
  obtain ⟨m, hm, s, t, h⟩ := exists_sections_separating_of_isAmple hL hK hne'
  let φ := (PointModule.pullback e.hom).mapIso (pointModuleTensorPowIso p L.obj m) ≪≫
    PointModule.pullbackTensorPowIso e.hom _ m ≪≫ tensorPowMapIso θ m ≪≫
      (PointModule.pullbackTensorPowIso (wittTypeι p n S) _ m).symm
  refine ⟨m, hm, PointModule.mapSection φ.hom (PointModule.pullbackSection e.hom s),
    PointModule.mapSection φ.hom (PointModule.pullbackSection e.hom t), ?_⟩
  simp only [PointModule.eval_mapSection]
  refine appAt_tmul_ne φ φ ?_
  simp only [PointModule.eval_pullbackSection]
  exact h

/-- Separation of points, one pair at a time. -/
theorem exists_sections_separating {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) {K : PerfAlg.{u} p} (hK : IsField K.obj)
    (Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K) (hne : Λ ≠ Λ') :
    ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
      PointModule.eval s Λ ≠ 0 ∧
      (PointModule.eval s Λ ⊗ₜ[K.obj] PointModule.eval t Λ' :
        _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ') ≠
        PointModule.eval t Λ ⊗ₜ[K.obj] PointModule.eval s Λ' := by
  have hgen := exists_section_ne_zero hS hmod hμ hμS hK
  refine separating_symm ?_
  have key : ∀ {Λ Λ' : (wittTypeSubfunctor p n (insert μ S)).toFunctor.obj K},
      Λ.val ∈ (wittTypeSubfunctor p n S).obj K → HasExactType μ Λ'.val →
      ∃ m > 0, ∃ s t : (schubertDetPow.{u} p n (insert μ S) m).sections,
        (PointModule.eval s Λ' ⊗ₜ[K.obj] PointModule.eval t Λ :
          _ ⊗[K.obj] (schubertDetPow p n (insert μ S) m).value Λ) ≠
          PointModule.eval t Λ' ⊗ₜ[K.obj] PointModule.eval s Λ := by
    intro Λ Λ' h h'
    obtain ⟨m, hm, w, hw, hw'⟩ := exists_section_ne_zero_of_hasExactType hS hμS hK Λ' h'
    obtain ⟨m', hm', v, hv⟩ := hgen Λ
    exact exists_separating_of_eq_zero hK hm hm' hw (hw' K Λ h) hv
  obtain h | h := mem_or_hasExactType hμ hK Λ <;> obtain h' | h' := mem_or_hasExactType hμ hK Λ'
  · obtain ⟨m, hm, s, t, hst⟩ := exists_tmul_ne_of_hasAmpleModel hmod hK
      (Λ := ⟨Λ.val, h⟩) (Λ' := ⟨Λ'.val, h'⟩) fun e ↦ hne (Subtype.ext
        (congrArg (fun z : (wittTypeSubfunctor p n S).toFunctor.obj K ↦ z.val) e))
    obtain ⟨e, ⟨w, hw⟩, w', hw'⟩ := ((eventually_exists_section_eq_pow hS hmod hμ hμS hm s).and
      (eventually_exists_section_eq_pow hS hmod hμ hμS hm t)).exists
    refine ⟨m * p ^ e, by have := (Fact.out : p.Prime).pos; positivity, w, w', ?_⟩
    rw [hw K Λ h, hw K Λ' h', hw' K Λ h, hw' K Λ' h']
    have hD := (isVectorBundle_wittDetLine.{u} (p := p) (n := n)).tensorPow m
    exact appAt_tmul_ne (tensorPowMulIso (wittDetLine p n) m (p ^ e))
      (tensorPowMulIso (wittDetLine p n) m (p ^ e)) (pow_tmul_ne hD hD hK hst e)
  · obtain ⟨m, hm, s, t, hst⟩ := key h h'
    refine ⟨m, hm, s, t, fun e ↦ hst ?_⟩
    have := congrArg (TensorProduct.comm K.obj _ _) e
    rw [TensorProduct.comm_tmul, TensorProduct.comm_tmul] at this
    exact this.symm
  · exact key h' h
  · obtain ⟨m, hm, s, t, -, hst⟩ := exists_sections_separating_of_hasExactType hS hμS hK h h' hne
    exact ⟨m, hm, s, t, hst⟩

/-! ## P7c. One degree and finitely many sections suffice -/

/-- There are a degree and finitely many sections of this degree that separate all points. -/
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

/-! ## P8a. The map to projective space -/

/-- Generating sections define a map to projective space, natural in the lattice. -/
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

/-! ## P8b. The induction step -/

/-- An ample model for `S` gives one for `S ∪ {μ}`, if all types below `μ` other than `μ` are below `S`. -/
theorem HasAmpleModel.insert {S : Set (Fin n → ℕ)} (hS : S.Finite)
    (hmod : HasAmpleModel.{u} p n S) {μ : Fin n → ℕ} (hμ : ∀ ν ∈ lowerTypes {μ}, ν ∈ lowerTypes S ∨
      TypeLE μ ν) (hμS : ∀ ν ∈ S, ¬ TypeLE μ ν) :
    HasAmpleModel.{u} p n (insert μ S) := sorry

/-! ## P8c. The induction and Theorem 8.3 -/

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

/-- Finite unions of Schubert bounds are represented by perfections of projective schemes. -/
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
