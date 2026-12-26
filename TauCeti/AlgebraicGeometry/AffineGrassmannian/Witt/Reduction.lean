/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Modification
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
public import TauCeti.RingTheory.Perfect.PointModule.Basic
public import Mathlib.RingTheory.Grassmannian
import TauCeti.Algebra.Module.ProjectiveLattice.Rank
import TauCeti.Algebra.Module.ProjectiveLattice.Reduction
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Quotient

/-!
# The reduction modulo `p` of Witt vector lattices

Let `p` be a prime. For a finite projective `W(A)`-lattice `Λ` in `W(A)[1/p]ⁿ`, where `A` is a
perfect ring with `p = 0`, the reduction `Λ ⧸ p Λ` is a module over `W(A) ⧸ p = A`. This file
defines the module `Λ ↦ Λ ⧸ p Λ` on the Witt vector affine Grassmannian of `GL_n`, in the sense of
`TauCeti.PointModule`. Its transition map along `A → B` is given by the coordinatewise map
`W(A)[1/p]ⁿ → W(B)[1/p]ⁿ`. It is a vector bundle of rank `n`.

The elementary modifications of `Λ` of rank `r`, that is, the lattices `Λ'` with `p Λ ⊆ Λ' ⊆ Λ` for
which `Λ ⧸ Λ'` is projective of rank `r` over `A`, are the quotients of rank `r` of `Λ ⧸ p Λ`. In
this way the space of modifications of a varying lattice is the relative Grassmannian of the vector
bundle `Λ ↦ Λ ⧸ p Λ`. This is how Bhatt and Scholze construct their Demazure resolutions as
iterated Grassmannian bundles.

## Main definitions

* `TauCeti.AffineGrassmannian.latticeReduction p n`: the module `Λ ↦ Λ ⧸ p Λ`.
* `TauCeti.AffineGrassmannian.latticeReductionMk Λ`: the projection `Λ → Λ ⧸ p Λ`.
* `TauCeti.AffineGrassmannian.modificationEquiv r Λ`: modifications of `Λ` of rank `r` are the
  points of the Grassmannian of quotients of rank `r` of `Λ ⧸ p Λ`.

## Main results

* `TauCeti.AffineGrassmannian.latticeReductionMk_surjective`,
  `TauCeti.AffineGrassmannian.latticeReductionMk_eq_zero_iff`: the projection is surjective with
  kernel `p Λ`.
* `TauCeti.AffineGrassmannian.restrict_latticeReductionMk`: the transition maps are the
  coordinatewise maps.
* `TauCeti.AffineGrassmannian.isVectorBundle_latticeReduction`: the reduction is a vector bundle of
  rank `n`.
* `TauCeti.AffineGrassmannian.latticeReductionMk_mem_modificationEquiv_iff`: the class of `x ∈ Λ`
  lies in the submodule given by a modification `Λ'` exactly when `x ∈ Λ'`.
* `TauCeti.AffineGrassmannian.toSubmodule_modificationEquiv_eq_span`: the correspondence commutes
  with base change.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8, in particular the proof of Proposition 8.6.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B C : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### Definition of the reduction -/

/-- `A` as a `W(A)`-algebra by the zeroth Witt coordinate. -/
private noncomputable abbrev residueAlgebra (A : PerfAlg.{u} p) : Algebra (𝕎 A.obj) A.obj :=
  (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj).toAlgebra

attribute [local instance] residueAlgebra

/-- The coordinatewise map from a lattice to its base change along `f : A ⟶ B`. -/
private noncomputable def latticeMap (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') :
    Λ.toSubmodule →ₛₗ[(WittVector.map f.hom.hom : 𝕎 A.obj →+* 𝕎 B.obj)] Λ'.toSubmodule :=
  ((Localization.awayNatCastSemilinearMap p (WittVector.map f.hom.hom)).compLeftSemilinear
    (Fin n)).restrict fun v hv ↦ by
      rw [Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap, ← h]
      exact compLeft_mem_awayNatCastBaseChange _ hv

/-- The map between lattices is the coordinatewise map. -/
private theorem coe_latticeMap (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') (x : Λ.toSubmodule) :
    (latticeMap f h x : Fin n → _) =
      (Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n)
        (x : Fin n → Localization.Away (p : 𝕎 A.obj)) :=
  congrFun (Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap ..) _

/-- The reduction `A ⊗ Λ` of a lattice `Λ`, for the zeroth Witt coordinate `W(A) → A`. -/
private noncomputable abbrev reductionModule (Λ : WittLattice n A) : ModuleCat.{u} A.obj :=
  .of A.obj (A.obj ⊗[𝕎 A.obj] Λ.toSubmodule)

/-- The transition map `A ⊗ Λ → B ⊗ Λ'` of the reduction along `f : A ⟶ B`. -/
private noncomputable def reductionMap (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') :
    A.obj ⊗[𝕎 A.obj] Λ.toSubmodule →ₛₗ[f.hom.hom] B.obj ⊗[𝕎 B.obj] Λ'.toSubmodule :=
  LinearMap.liftBaseChangeSemilinear
    { toFun x := 1 ⊗ₜ latticeMap f h x
      map_add' x y := by rw [map_add, TensorProduct.tmul_add]
      map_smul' a x := by
        rw [map_smulₛₗ, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
          mul_one, smul_eq_mul, mul_one]
        simp [RingHom.algebraMap_toAlgebra] }

/-- The transition map carries `1 ⊗ x` to `1 ⊗ y`, where `y` is the coordinatewise image of `x`. -/
private theorem reductionMap_one_tmul (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') (x : Λ.toSubmodule) :
    reductionMap f h ((1 : A.obj) ⊗ₜ x) = (1 : B.obj) ⊗ₜ latticeMap f h x := by
  rw [reductionMap, LinearMap.liftBaseChangeSemilinear_tmul, map_one, one_smul]
  rfl

/-- The map between lattices along the identity is the identity. -/
private theorem latticeMap_id {Λ : WittLattice n A}
    (h : (perfectWittLatticeFunctor p n).map (𝟙 A) Λ = Λ) (x : Λ.toSubmodule) :
    latticeMap (𝟙 A) h x = x := by
  have h : WittVector.map (p := p) (𝟙 A : A ⟶ A).hom.hom = RingHom.id _ := WittVector.map_id A.obj
  refine Subtype.ext ((coe_latticeMap ..).trans ?_)
  rw [h, Localization.awayNatCastMap_id]
  rfl

/-- The maps between lattices are compatible with composition. -/
private theorem latticeMap_comp (f : A ⟶ B) (g : B ⟶ C) {Λ : WittLattice n A} {Λ' : WittLattice n B}
    {Λ'' : WittLattice n C} (h : (perfectWittLatticeFunctor p n).map f Λ = Λ')
    (h' : (perfectWittLatticeFunctor p n).map g Λ' = Λ'')
    (h'' : (perfectWittLatticeFunctor p n).map (f ≫ g) Λ = Λ'') (x : Λ.toSubmodule) :
    latticeMap (f ≫ g) h'' x = latticeMap g h' (latticeMap f h x) := by
  have h : WittVector.map (p := p) (f ≫ g).hom.hom =
      (WittVector.map g.hom.hom).comp (WittVector.map f.hom.hom) := WittVector.map_comp ..
  refine Subtype.ext ((coe_latticeMap ..).trans ?_)
  rw [h, Localization.awayNatCastMap_comp, coe_latticeMap, coe_latticeMap]
  rfl

variable (p n) in
/-- **The reduction of lattices** `Λ ↦ Λ ⧸ p Λ`, as a module on the Witt vector affine Grassmannian
of `GL_n`. The value is the base change of `Λ` along the zeroth Witt coordinate `W(A) → A`. Its
elements are the images of the elements of `Λ` under
`TauCeti.AffineGrassmannian.latticeReductionMk`. -/
noncomputable def latticeReduction : PointModule (perfectWittLatticeFunctor.{u} p n) where
  obj X := reductionModule X.unop.unop.val
  map {X Y} g := ModuleCat.semilinearMapAddEquiv _ _ _
    (reductionMap g.unop.unop.hom g.unop.unop.map_val)
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext_one_tmul fun x ↦ ?_)
    exact (reductionMap_one_tmul _ _ x).trans (congrArg _ (latticeMap_id _ x))
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext_one_tmul fun x ↦ ?_)
    refine (reductionMap_one_tmul _ _ x).trans ((congrArg _ (latticeMap_comp _ _
      f.unop.unop.map_val g.unop.unop.map_val _ x)).trans ?_)
    exact ((congrArg (reductionMap _ _) (reductionMap_one_tmul _ _ x)).trans
      (reductionMap_one_tmul _ _ _)).symm

/-! ### The projection onto the reduction -/

/-- The projection `Λ → Λ ⧸ p Λ`, semilinear over the zeroth Witt coordinate `W(A) → A`. -/
noncomputable def latticeReductionMk (Λ : WittLattice n A) :
    Λ.toSubmodule →ₛₗ[(WittVector.constantCoeff : 𝕎 A.obj →+* A.obj)]
      (latticeReduction p n).value Λ :=
  TensorProduct.mkSemilinear (𝕎 A.obj) A.obj

/-- The projection sends `x` to `1 ⊗ x`. -/
private theorem latticeReductionMk_eq (Λ : WittLattice n A) (x : Λ.toSubmodule) :
    latticeReductionMk Λ x = (1 : A.obj) ⊗ₜ[𝕎 A.obj] x :=
  TensorProduct.mkSemilinear_apply ..

/-- The projection `Λ → Λ ⧸ p Λ` is surjective. -/
theorem latticeReductionMk_surjective (Λ : WittLattice n A) :
    Function.Surjective (latticeReductionMk Λ) := fun y ↦ by
  obtain ⟨x, hx⟩ := TensorProduct.mk_surjective (𝕎 A.obj) Λ.toSubmodule A.obj
    (WittVector.constantCoeff_surjective p) y
  exact ⟨x, (latticeReductionMk_eq Λ x).trans hx⟩

/-- The kernel of the zeroth Witt coordinate `W(A) → A` is `(p)`. -/
private theorem ker_algebraMap (A : PerfAlg.{u} p) :
    RingHom.ker (algebraMap (𝕎 A.obj) A.obj) = Ideal.span {(p : 𝕎 A.obj)} :=
  WittVector.ker_constantCoeff_of_natCast_eq_zero A.natCast_eq_zero

/-- The kernel of the projection `Λ → Λ ⧸ p Λ` is `p Λ`. -/
@[simp]
theorem latticeReductionMk_eq_zero_iff (Λ : WittLattice n A) (x : Λ.toSubmodule) :
    latticeReductionMk Λ x = 0 ↔ ∃ y ∈ Λ, (x : Fin n → _) = (p : 𝕎 A.obj) • y := by
  have h := SetLike.ext_iff.mp (TensorProduct.ker_mk_one_of_surjective (M := Λ.toSubmodule)
    (WittVector.constantCoeff_surjective p : Function.Surjective (algebraMap (𝕎 A.obj) A.obj))) x
  rw [ker_algebraMap, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h
  rw [latticeReductionMk_eq]
  refine h.trans ⟨fun ⟨y, _, hy⟩ ↦ ⟨y, y.property, congrArg Subtype.val hy.symm⟩,
    fun ⟨y, hy, hxy⟩ ↦ ⟨⟨y, hy⟩, trivial, Subtype.ext hxy.symm⟩⟩

/-- **The transition maps of the reduction are the coordinatewise maps.** Let `Λ'` be the base
change of `Λ` along `f : A ⟶ B`. The transition map `Λ ⧸ p Λ → Λ' ⧸ p Λ'` carries the class of `x`
to the class of its image under the coordinatewise map `W(A)[1/p]ⁿ → W(B)[1/p]ⁿ`. -/
@[simp]
theorem restrict_latticeReductionMk (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') (x : Λ.toSubmodule) :
    (latticeReduction p n).restrict f h (latticeReductionMk Λ x) =
      latticeReductionMk Λ'
        ⟨(Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n) x,
          h ▸ compLeft_mem_awayNatCastBaseChange _ x.property⟩ := by
  subst h
  rw [latticeReductionMk_eq, latticeReductionMk_eq, PointModule.restrict_eq_map]
  exact (reductionMap_one_tmul f rfl x).trans (congrArg _ (Subtype.ext (coe_latticeMap f rfl x)))

/-! ### The reduction is a vector bundle -/

/-- Let `W → R` and `W' → S` be compatible with `W → W'` and `R → S`. If `M'` is the base change of
a `W`-module `M` to `W'`, then `S ⊗[W'] M'` is the base change of `R ⊗[W] M` to `S`. -/
private theorem isBaseChange_of_one_tmul {W W' R S M M' : Type*} [CommRing W] [CommRing W']
    [CommRing R] [CommRing S] [Algebra W W'] [Algebra W R] [Algebra W' S] [Algebra R S]
    [Algebra W S] [IsScalarTower W W' S] [IsScalarTower W R S] [AddCommGroup M] [Module W M]
    [AddCommGroup M'] [Module W M'] [Module W' M'] [IsScalarTower W W' M'] {g : M →ₗ[W] M'}
    (hg : IsBaseChange W' g) {l : R ⊗[W] M →ₗ[R] S ⊗[W'] M'} (hl : ∀ x, l (1 ⊗ₜ x) = 1 ⊗ₜ g x) :
    IsBaseChange S l := by
  refine (TensorProduct.isBaseChange W M R).of_comp ?_
  convert hg.comp (TensorProduct.isBaseChange W' M' S) using 1
  ext x
  simp [hl]

/-- The reduction is Cartesian: `B ⊗[A] (A ⊗ Λ) = B ⊗ (W(B) ⊗[W(A)] Λ)`. -/
private theorem isCartesian_latticeReduction : (latticeReduction.{u} p n).IsCartesian := by
  refine PointModule.isCartesian_iff.mpr fun A B f (Λ : WittLattice n A) (Λ' : WittLattice n B) h ↦
    ?_
  let := f.hom.hom.toAlgebra
  let := (WittVector.map f.hom.hom : 𝕎 A.obj →+* 𝕎 B.obj).toAlgebra
  let := (f.hom.hom.comp (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj)).toAlgebra
  have : IsScalarTower (𝕎 A.obj) A.obj B.obj := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (𝕎 A.obj) (𝕎 B.obj) B.obj := .of_algebraMap_eq fun a ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  let g : Λ.toSubmodule →ₗ[𝕎 A.obj] Λ'.toSubmodule :=
    { toFun := latticeMap f h
      map_add' := map_add _
      map_smul' a x := by
        rw [map_smulₛₗ]
        exact algebraMap_smul (𝕎 B.obj) a (latticeMap f h x) }
  have hg : IsBaseChange (𝕎 B.obj) g := by
    subst h
    refine .of_equiv (Λ.awayNatCastBaseChangeEquiv _) fun x ↦ Subtype.ext ?_
    rw [awayNatCastBaseChangeEquiv_tmul, one_smul]
    exact (coe_latticeMap f rfl x).symm
  let l : A.obj ⊗[𝕎 A.obj] Λ.toSubmodule →ₗ[A.obj] B.obj ⊗[𝕎 B.obj] Λ'.toSubmodule :=
    { toFun := reductionMap f h
      map_add' := map_add _
      map_smul' a x := by
        rw [map_smulₛₗ]
        exact algebraMap_smul B.obj a (reductionMap f h x) }
  let : Module A.obj ((latticeReduction p n).value Λ') :=
    (inferInstance : Module A.obj (B.obj ⊗[𝕎 B.obj] Λ'.toSubmodule))
  have : IsScalarTower A.obj B.obj ((latticeReduction p n).value Λ') :=
    (inferInstance : IsScalarTower A.obj B.obj (B.obj ⊗[𝕎 B.obj] Λ'.toSubmodule))
  refine (PointModule.isIso_homEquiv_symm_restrict_iff _ f h rfl (l := l) fun _ ↦ ?_).mpr
    (isBaseChange_of_one_tmul hg fun x ↦ reductionMap_one_tmul f h x)
  rw [PointModule.restrict_eq_map]
  rfl

/-- **The reduction is a vector bundle.** The module `Λ ↦ Λ ⧸ p Λ` on the Witt vector affine
Grassmannian of `GL_n` is a vector bundle of rank `n`. -/
theorem isVectorBundle_latticeReduction : (latticeReduction.{u} p n).IsVectorBundle n where
  isCartesian := isCartesian_latticeReduction
  finite {A} (Λ : WittLattice n A) :=
    inferInstanceAs (Module.Finite A.obj (A.obj ⊗[𝕎 A.obj] Λ.toSubmodule))
  projective {A} (Λ : WittLattice n A) :=
    inferInstanceAs (Module.Projective A.obj (A.obj ⊗[𝕎 A.obj] Λ.toSubmodule))
  rank {A} (Λ : WittLattice n A) q := by
    refine (Module.rankAtStalk_baseChange (R := 𝕎 A.obj) (M := Λ.toSubmodule) q).trans ?_
    have := PrimeSpectrum.nontrivial (q.comap (algebraMap (𝕎 A.obj) A.obj))
    have := (FaithfulSMul.algebraMap_injective (𝕎 A.obj)
      (Localization.Away (p : 𝕎 A.obj))).nontrivial
    rw [Λ.rankAtStalk_toSubmodule (.powers (p : 𝕎 A.obj)), Module.finrank_fin_fun]

/-! ### Modifications -/

/-- **Modifications are quotients of the reduction.** The elementary modifications of rank `r` of a
lattice `Λ` correspond to the quotients of rank `r` of `Λ ⧸ p Λ`: the modification `Λ'` to the
submodule `Λ' ⧸ p Λ` (`TauCeti.AffineGrassmannian.latticeReductionMk_mem_modificationEquiv_iff`),
with quotient `Λ ⧸ Λ'`. This is the case of the Witt vectors of
`TauCeti.ProjectiveLattice.modificationEquiv`. -/
noncomputable def modificationEquiv (r : ℕ) (Λ : WittLattice n A) :
    {Λ' // IsModification (p : 𝕎 A.obj) r Λ Λ'} ≃
      Module.Grassmannian A.obj ((latticeReduction p n).value Λ) r :=
  ProjectiveLattice.modificationEquiv (C := A.obj) (WittVector.constantCoeff_surjective p)
    (ker_algebraMap A) WittVector.p_mem_nonZeroDivisors_of_isReduced
    (IsLocalization.Away.algebraMap_isUnit _) r Λ

/-- The class of `x ∈ Λ` lies in the submodule of `Λ ⧸ p Λ` given by a modification `Λ'` exactly
when `x ∈ Λ'`. -/
@[simp]
theorem latticeReductionMk_mem_modificationEquiv_iff {r : ℕ} {Λ : WittLattice n A}
    (Λ' : {Λ' // IsModification (p : 𝕎 A.obj) r Λ Λ'}) (x : Λ.toSubmodule) :
    latticeReductionMk Λ x ∈ (modificationEquiv r Λ Λ').toSubmodule ↔ (x : Fin n → _) ∈ Λ'.val := by
  rw [latticeReductionMk_eq]
  exact ProjectiveLattice.one_tmul_mem_modificationEquiv_iff ..

/-- A vector `x ∈ Λ` lies in the modification of `Λ` given by a submodule `N` of `Λ ⧸ p Λ` exactly
when its class lies in `N`. -/
@[simp]
theorem coe_mem_modificationEquiv_symm_apply_iff {r : ℕ} {Λ : WittLattice n A}
    (N : Module.Grassmannian A.obj ((latticeReduction p n).value Λ) r) (x : Λ.toSubmodule) :
    (x : Fin n → _) ∈ ((modificationEquiv r Λ).symm N).val ↔
      latticeReductionMk Λ x ∈ N.toSubmodule := by
  rw [← latticeReductionMk_mem_modificationEquiv_iff, Equiv.apply_symm_apply]

/-- **Modifications and their submodules commute with base change.** Let `M` and `M'` be the base
changes along `f : A ⟶ B` of a lattice `Λ` and of a modification `Λ'` of `Λ`. The submodule of
`M ⧸ p M` given by `M'` is spanned by the image of the submodule of `Λ ⧸ p Λ` given by `Λ'`. For
given `Λ'`, the lattice `M'` is a modification of `M` by
`TauCeti.ProjectiveLattice.IsModification.awayNatCastBaseChange`. -/
theorem toSubmodule_modificationEquiv_eq_span (f : A ⟶ B) {r : ℕ} {Λ : WittLattice n A}
    {M : WittLattice n B} (h : (perfectWittLatticeFunctor p n).map f Λ = M)
    (Λ' : {Λ' // IsModification (p : 𝕎 A.obj) r Λ Λ'})
    (M' : {M' // IsModification (p : 𝕎 B.obj) r M M'})
    (h' : (perfectWittLatticeFunctor p n).map f Λ'.val = M'.val) :
    (modificationEquiv r M M').toSubmodule =
      Submodule.span B.obj ((latticeReduction p n).restrict f h ''
        (modificationEquiv r Λ Λ').toSubmodule) := by
  have hΛ' {x : Fin n → Localization.Away (p : 𝕎 A.obj)} (hx : x ∈ Λ'.val) :
      (Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n) x ∈ M'.val := by
    rw [← h']
    exact compLeft_mem_awayNatCastBaseChange _ hx
  refine le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.mpr ?_)
  · -- The lattice `M'` is spanned by the images of the elements of `Λ'`.
    have hM : M'.val.toSubmodule ≤ ((Submodule.span B.obj
        ((latticeReduction p n).restrict f h '' (modificationEquiv r Λ Λ').toSubmodule)).comap
          (latticeReductionMk M)).map M.toSubmodule.subtype := by
      rw [← h']
      refine (toSubmodule_awayNatCastBaseChange_le_iff _).mpr fun x hx ↦
        ⟨⟨_, M'.property.le (hΛ' hx)⟩, Submodule.subset_span
          ⟨_, (latticeReductionMk_mem_modificationEquiv_iff Λ' ⟨x, Λ'.property.le hx⟩).mpr hx,
            restrict_latticeReductionMk f h _⟩, rfl⟩
    obtain ⟨x, rfl⟩ := latticeReductionMk_surjective M y
    obtain ⟨x', hx', hxx'⟩ := hM ((latticeReductionMk_mem_modificationEquiv_iff M' x).mp hy)
    exact Subtype.ext hxx' ▸ hx'
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := latticeReductionMk_surjective Λ y
    rw [SetLike.mem_coe, latticeReductionMk_mem_modificationEquiv_iff] at hy
    rw [restrict_latticeReductionMk]
    exact (latticeReductionMk_mem_modificationEquiv_iff M' _).mpr (hΛ' hy)

end TauCeti.AffineGrassmannian
