/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import TauCeti.RingTheory.CotangentComplex.Model
public import TauCeti.RingTheory.CotangentComplex.DifferentialSequence
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence

/-!
# The differential sequence of a simplicial tower

Let `P → Q` be a map of simplicial commutative `A`-algebras, with `Q` augmented to `C`.
The relative differentials form the simplicial `C`-module
`[n] ↦ C ⊗[Qₙ] Ω[Qₙ⁄Pₙ]`. Together with the differentials of `P` and `Q` over `A`, these
give the transitivity sequence of cochain complexes `differentialTower.complexSequence`.

If every `Pₙ → Qₙ` is formally smooth, this sequence is short exact. In particular this
applies when the upper maps are polynomial extensions. The resulting distinguished triangle
uses the alternating face map complexes, with the terms of simplicial degree `n` in degree
`-n`. Identifying them with cotangent complexes of discrete rings requires comparison
results on the augmented simplicial algebras.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology ComplexShape Pretriangulated TauCeti

universe u w

namespace CategoryTheory.SimplicialObject.Augmented.differentialTower

variable {A : Type u} [CommRing A] {P : SimplicialObject (CommAlgCat.{u} A)}
  (Q : SimplicialObject.Augmented (CommAlgCat.{u} A)) (φ : P ⟶ Q.left)

/-- The augmentation of the source obtained by composing with the augmentation of `Q`. -/
abbrev source : SimplicialObject.Augmented (CommAlgCat.{u} A) where
  left := P
  right := Q.right
  hom := φ ≫ Q.hom

/-- The transitivity sequence at the simplex `n`, with the same coefficient ring in all
degrees. -/
abbrev termAux (n : SimplexCategoryᵒᵖ) : ShortComplex (ModuleCat.{u} Q.right) :=
  letI := (φ.app n).hom.toRingHom.toAlgebra
  haveI : IsScalarTower A (P.obj n) (Q.left.obj n) :=
    .of_algebraMap_eq' (φ.app n).hom.comp_algebraMap.symm
  tensorDifferentials.tower A (P.obj n) (Q.augmentation n).toRingHom

/-- Identification of the source differential term with the left tensor product. -/
@[expose] def leftIso (n : SimplexCategoryᵒᵖ) :
    (source Q φ).differentials.obj n ≅ (termAux Q φ n).X₁ :=
  differentials.objIso (source Q φ) n

/-- Identification of the middle differential term with the middle tensor product. -/
@[expose] def middleIso (n : SimplexCategoryᵒᵖ) :
    Q.differentials.obj n ≅ (termAux Q φ n).X₂ :=
  differentials.objIso Q n

/-- The degreewise differential sequence using the terms of the augmented simplicial
differential modules. -/
abbrev term (n : SimplexCategoryᵒᵖ) : ShortComplex (ModuleCat.{u} Q.right) where
  X₁ := (source Q φ).differentials.obj n
  X₂ := Q.differentials.obj n
  X₃ := (termAux Q φ n).X₃
  f := (leftIso Q φ n).hom ≫ (termAux Q φ n).f ≫
    (middleIso Q φ n).inv
  g := (middleIso Q φ n).hom ≫ (termAux Q φ n).g
  zero := by simp

/-- The termwise sequence is the ordinary one with coefficients. -/
def termIso (n : SimplexCategoryᵒᵖ) : term Q φ n ≅ termAux Q φ n :=
  ShortComplex.isoMk (leftIso Q φ n) (middleIso Q φ n)
    (Iso.refl _) (by simp [term]) (by simp [term])

lemma term_exact (n : SimplexCategoryᵒᵖ) : (term Q φ n).Exact := by
  let := (φ.app n).hom.toRingHom.toAlgebra
  have : IsScalarTower A (P.obj n) (Q.left.obj n) :=
    .of_algebraMap_eq' (φ.app n).hom.comp_algebraMap.symm
  exact (ShortComplex.exact_iff_of_iso (termIso Q φ n)).mpr
    (tensorDifferentials.tower_exact A (P.obj n) (Q.augmentation n).toRingHom)

instance term_epi (n : SimplexCategoryᵒᵖ) : Epi (term Q φ n).g := by
  let := (φ.app n).hom.toRingHom.toAlgebra
  have : IsScalarTower A (P.obj n) (Q.left.obj n) :=
    .of_algebraMap_eq' (φ.app n).hom.comp_algebraMap.symm
  have : Epi (termAux Q φ n).g :=
    tensorDifferentials.tower_epi A (P.obj n) (Q.augmentation n).toRingHom
  exact epi_comp (middleIso Q φ n).hom (termAux Q φ n).g

/-- A termwise splitting. It need not be compatible with the simplicial operators. -/
def termSplitting (n : SimplexCategoryᵒᵖ)
    (h : letI := (φ.app n).hom.toRingHom.toAlgebra
         Algebra.FormallySmooth (P.obj n) (Q.left.obj n)) :
    (term Q φ n).Splitting :=
  letI := (φ.app n).hom.toRingHom.toAlgebra
  haveI : IsScalarTower A (P.obj n) (Q.left.obj n) :=
    .of_algebraMap_eq' (φ.app n).hom.comp_algebraMap.symm
  haveI : Algebra.FormallySmooth (P.obj n) (Q.left.obj n) := h
  (tensorDifferentials.towerSplitting A (P.obj n) (Q.augmentation n).toRingHom).ofIso
    (termIso Q φ n).symm

@[simp]
lemma term_f_D (n : SimplexCategoryᵒᵖ) (t : P.obj n) :
    (term Q φ n).f.hom (differentials.D (source Q φ) n t) =
      differentials.D Q n ((φ.app n).hom t) := by
  let := (φ.app n).hom.toRingHom.toAlgebra
  have : IsScalarTower A (P.obj n) (Q.left.obj n) :=
    .of_algebraMap_eq' (φ.app n).hom.comp_algebraMap.symm
  exact (congrArg ((termAux Q φ n).f ≫ (differentials.objIso Q n).inv).hom
    (differentials.objIso_hom_D (source Q φ) n t)).trans
      ((congrArg (differentials.objIso Q n).inv.hom
        (tensorDifferentials.tower_f_D A (P.obj n) (Q.augmentation n).toRingHom t)).trans
          (differentials.objIso_inv_D Q n _))

/-- Naturality of the first map of the differential sequence. -/
@[reassoc]
lemma term_f_naturality {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (source Q φ).differentials.map θ ≫ (term Q φ m).f =
      (term Q φ n).f ≫ Q.differentials.map θ := by
  apply differentials.hom_ext
  intro t
  have h : (φ.app m).hom ((P.map θ).hom t) = (Q.left.map θ).hom ((φ.app n).hom t) :=
    congrArg (fun ψ ↦ ψ.hom t) (φ.naturality θ)
  exact (congrArg (term Q φ m).f.hom ((source Q φ).differentials_map_D θ t)).trans
    ((term_f_D Q φ m _).trans ((congrArg (differentials.D Q m) h).trans
      ((congrArg (Q.differentials.map θ).hom (term_f_D Q φ n t)).trans
        (Q.differentials_map_D θ _)).symm))

/-- The map on relative differentials descends along the canonical quotient in each degree. -/
def relativeMap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (term Q φ n).X₃ ⟶ (term Q φ m).X₃ :=
  (term_exact Q φ n).desc (Q.differentials.map θ ≫ (term Q φ m).g) (by
    rw [← Category.assoc, ← term_f_naturality, Category.assoc, ShortComplex.zero,
      Limits.comp_zero])

@[reassoc (attr := simp)]
lemma term_g_relativeMap {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (term Q φ n).g ≫ relativeMap Q φ θ = Q.differentials.map θ ≫ (term Q φ m).g :=
  (term_exact Q φ n).g_desc _ _

/-- The relative differentials, with degree `n` term `C ⊗[Qₙ] Ω[Qₙ⁄Pₙ]`. -/
@[expose] def relativeDifferentials : SimplicialObject (ModuleCat.{u} Q.right) where
  obj n := (term Q φ n).X₃
  map θ := relativeMap Q φ θ
  map_id n := by rw [← cancel_epi (term Q φ n).g, term_g_relativeMap, Functor.map_id,
    Category.id_comp, Category.comp_id]
  map_comp {n m k} θ θ' := by
    rw [← cancel_epi (term Q φ n).g, term_g_relativeMap, Functor.map_comp,
      ← Category.assoc (term Q φ n).g, term_g_relativeMap,
      Category.assoc, Category.assoc, term_g_relativeMap]

/-- The element `1 ⊗ d_{Pₙ} t` in the relative differentials. -/
@[expose] def D (n : SimplexCategoryᵒᵖ) (t : Q.left.obj n) : (relativeDifferentials Q φ).obj n :=
  (term Q φ n).g.hom (differentials.D Q n t)

lemma D_eq_tensorDifferentials_D (n : SimplexCategoryᵒᵖ) (t : Q.left.obj n) :
    letI := (φ.app n).hom.toRingHom.toAlgebra
    D Q φ n t = tensorDifferentials.D (P.obj n) (Q.augmentation n).toRingHom t := by
  let := (φ.app n).hom.toRingHom.toAlgebra
  have : IsScalarTower A (P.obj n) (Q.left.obj n) :=
    .of_algebraMap_eq' (φ.app n).hom.comp_algebraMap.symm
  exact (congrArg (termAux Q φ n).g.hom (differentials.objIso_hom_D Q n t)).trans
    (tensorDifferentials.tower_g_D A (P.obj n) (Q.augmentation n).toRingHom t)

/-- The relative differentials are generated by `1 ⊗ d_{Pₙ} t`. -/
lemma relativeDifferentials_hom_ext {n : SimplexCategoryᵒᵖ} {M : ModuleCat.{u} Q.right}
    {f g : (relativeDifferentials Q φ).obj n ⟶ M}
    (h : ∀ t, f.hom (D Q φ n t) = g.hom (D Q φ n t)) : f = g :=
  (cancel_epi (term Q φ n).g).mp (differentials.hom_ext h)

@[simp]
lemma relativeDifferentials_map_D {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : Q.left.obj n) :
    ((relativeDifferentials Q φ).map θ).hom (D Q φ n t) =
      D Q φ m ((Q.left.map θ).hom t) :=
  (ConcreteCategory.congr_hom (term_g_relativeMap Q φ θ) (differentials.D Q n t)).trans
    (congrArg (term Q φ m).g.hom (Q.differentials_map_D θ t))

/-- The short complex of simplicial modules given by the transitivity maps. -/
@[expose] def sequence : ShortComplex (SimplicialObject (ModuleCat.{u} Q.right)) where
  X₁ := (source Q φ).differentials
  X₂ := Q.differentials
  X₃ := relativeDifferentials Q φ
  f := { app := fun n ↦ (term Q φ n).f
         naturality := fun _ _ θ ↦ term_f_naturality Q φ θ }
  g := { app := fun n ↦ (term Q φ n).g
         naturality := fun _ _ θ ↦ (term_g_relativeMap Q φ θ).symm }
  zero := by ext n : 1; exact (term Q φ n).zero

/-- The cochain complex of relative differentials. -/
@[expose] def relativeComplex : CochainComplex (ModuleCat.{u} Q.right) ℤ :=
  ((alternatingFaceMapComplex _).obj (relativeDifferentials Q φ)).extend embeddingDownNat

/-- The transitivity sequence before localization in the derived category. -/
@[expose] def complexSequence : ShortComplex (CochainComplex (ModuleCat.{u} Q.right) ℤ) :=
  ((sequence Q φ).map (alternatingFaceMapComplex _)).map (embeddingDownNat.extendFunctor _)

variable (h : ∀ n, letI := (φ.app n).hom.toRingHom.toAlgebra
                   Algebra.FormallySmooth (P.obj n) (Q.left.obj n))

include h in
/-- For a degreewise formally smooth map the sequence of differential complexes is short
exact. -/
lemma complexSequence_shortExact : (complexSequence Q φ).ShortExact :=
  (HomologicalComplex.shortExact_of_degreewise_shortExact
    ((sequence Q φ).map (alternatingFaceMapComplex _))
    fun n ↦ (termSplitting Q φ (op (.mk n)) (h _)).shortExact).extend embeddingDownNat

variable [HasDerivedCategory.{w} (ModuleCat.{u} Q.right)]

/-- The distinguished triangle of differential complexes for a degreewise formally smooth
simplicial tower. -/
@[expose] def triangle : Triangle (DerivedCategory (ModuleCat.{u} Q.right)) :=
  DerivedCategory.triangleOfSES (complexSequence_shortExact Q φ h)

lemma triangle_distinguished : triangle Q φ h ∈ distTriang _ :=
  DerivedCategory.triangleOfSES_distinguished (complexSequence_shortExact Q φ h)

end CategoryTheory.SimplicialObject.Augmented.differentialTower
