/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.RingTheory.Prismatic.Relative.Reduction

/-!
# The oriented Bockstein on Hodge–Tate Čech cohomology

Use the connecting map of the exact sequence given by multiplication by an orientation
`d`, followed by reduction. Exactness makes its square zero. Naturality of the connecting
map gives comparison of presentations and the change of orientation formula. The base
ideal kills cohomology, so the Bockstein complex is defined over the quotient ring.

This constructs the differential of Bhatt and Scholze, *Prisms and prismatic cohomology*,
Construction 4.9, on the oriented Čech model.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v w

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ τ : Type w}
  {s : σ → R} {t : τ → R} (X : CechDiagram P s) (Y : CechDiagram P t)
  (d : P.Orientation)

/-- The connecting map for reduction modulo the generator. -/
@[expose] def connecting (n : ℕ) :
    X.reducedComplex.homology n ⟶ X.complex.homology (n + 1) :=
  (X.shortExact_coefficientSequence d).δ n (n + 1) rfl

/-- The Bockstein on the underlying `A`-modules. -/
@[expose] def bockstein (n : ℕ) :
    X.reducedComplex.homology n ⟶ X.reducedComplex.homology (n + 1) :=
  X.connecting d n ≫ homologyMap X.reductionMap (n + 1)

@[reassoc (attr := simp)]
theorem reductionMap_connecting (n : ℕ) :
    homologyMap X.reductionMap n ≫ X.connecting d n = 0 :=
  (X.shortExact_coefficientSequence d).comp_δ n (n + 1) rfl

/-- A class admitting an integral lift has zero Bockstein. -/
@[reassoc (attr := simp)]
theorem reductionMap_bockstein (n : ℕ) :
    homologyMap X.reductionMap n ≫ X.bockstein d n = 0 := by
  rw [bockstein, reductionMap_connecting_assoc, Limits.zero_comp]

/-- The Bockstein is a differential. -/
@[reassoc (attr := simp)]
theorem bockstein_sq (n : ℕ) :
    X.bockstein d n ≫ X.bockstein d (n + 1) = 0 := by
  rw [bockstein, Category.assoc, reductionMap_bockstein, Limits.comp_zero]

/-- Comparison maps on the reduced complexes commute with the connecting map. -/
@[reassoc]
theorem connecting_naturality (f : X.base.obj ⟶ Y.base.obj) (n : ℕ) :
    X.connecting d n ≫ homologyMap (X.nerve.complexMap Y.nerve (structureModule P R) f) (n + 1) =
      homologyMap (X.nerve.complexMap Y.nerve (reductionModule P R) f) n ≫ Y.connecting d n :=
  HomologySequence.δ_naturality (X.coefficientMap Y d f) (X.shortExact_coefficientSequence d)
    (Y.shortExact_coefficientSequence d) n (n + 1) rfl

/-- Naturality of the Bockstein for the comparison between presentations. -/
@[reassoc]
theorem bockstein_naturality (f : X.base.obj ⟶ Y.base.obj) (n : ℕ) :
    X.bockstein d n ≫
        homologyMap (X.nerve.complexMap Y.nerve (reductionModule P R) f) (n + 1) =
      homologyMap (X.nerve.complexMap Y.nerve (reductionModule P R) f) n ≫ Y.bockstein d n := by
  have h : X.nerve.complexMap Y.nerve (structureModule P R) f ≫ Y.reductionMap =
      X.reductionMap ≫ X.nerve.complexMap Y.nerve (reductionModule P R) f :=
    X.nerve.complexMap_naturality Y.nerve (reduce P R) f
  rw [bockstein, bockstein, Category.assoc, ← homologyMap_comp, ← h, homologyMap_comp,
    connecting_naturality_assoc]

/-- Multiplication by the orientation is scalar multiplication on the complex. -/
theorem multiplyMap_eq_smul : X.multiplyMap d = d.gen • 𝟙 X.complex := by
  ext n x
  rfl

/-- If the generator is multiplied by `a`, the connecting map changes by the inverse
factor. The equality makes sense even without choosing an inverse. -/
theorem connecting_change (e : P.Orientation) {a : A} (ha : a * d.gen = e.gen) (n : ℕ) :
    a • X.connecting e n = X.connecting d n := by
  let φ : X.coefficientSequence e ⟶ X.coefficientSequence d :=
    ShortComplex.homMk (a • 𝟙 X.complex) (𝟙 X.complex) (𝟙 X.reducedComplex) (by
      change (a • 𝟙 X.complex) ≫ X.multiplyMap d = X.multiplyMap e ≫ 𝟙 X.complex
      rw [Linear.smul_comp, Category.id_comp, Category.comp_id, multiplyMap_eq_smul,
        multiplyMap_eq_smul, smul_smul, ha]) (by
      change 𝟙 X.complex ≫ X.reductionMap = X.reductionMap ≫ 𝟙 X.reducedComplex
      rw [Category.id_comp, Category.comp_id])
  have h := HomologySequence.δ_naturality φ (X.shortExact_coefficientSequence e)
    (X.shortExact_coefficientSequence d) n (n + 1) rfl
  change X.connecting e n ≫ homologyMap (a • 𝟙 X.complex) (n + 1) =
    homologyMap (𝟙 X.reducedComplex) n ≫ X.connecting d n at h
  rwa [homologyMap_smul, homologyMap_id, homologyMap_id, Linear.comp_smul, Category.comp_id,
    Category.id_comp] at h

/-- Change of trivialization of the oriented Bockstein. -/
theorem bockstein_change (e : P.Orientation) {a : A} (ha : a * d.gen = e.gen) (n : ℕ) :
    a • X.bockstein e n = X.bockstein d n := by
  rw [bockstein, bockstein, ← Linear.smul_comp, connecting_change X d e ha]

/-- The prism ideal annihilates the reduction complex. -/
theorem smul_reduced_id_eq_zero {a : A} (ha : a ∈ P.ideal) :
    a • 𝟙 X.reducedComplex = 0 := by
  ext n x
  let T := (X.term n).obj
  change T.D ⧸ T.D.prism.ideal at x
  change Ideal.Quotient.mk T.D.prism.ideal (T.base a) * x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (T.base.map_mem ha), zero_mul]

/-- The natural `A`-action on reduced cohomology factors through the quotient. -/
theorem torsion_reduced_homology (n : ℕ) :
    Module.IsTorsionBySet A (X.reducedComplex.homology n) P.ideal := by
  intro x a
  have h := congrArg (fun f ↦ homologyMap f n) (X.smul_reduced_id_eq_zero a.property)
  rw [homologyMap_smul, homologyMap_id, homologyMap_zero] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- Reduced Čech cohomology as a module over the reduction of the base prism. -/
@[expose] def hodgeTate (n : ℕ) : ModuleCat.{max u w} (A ⧸ P.ideal) :=
  let _ := (X.torsion_reduced_homology n).module
  ModuleCat.of _ (X.reducedComplex.homology n)

/-- The Bockstein is linear over the reduction of the base. -/
@[expose] def beta (n : ℕ) : X.hodgeTate n ⟶ X.hodgeTate (n + 1) :=
  ModuleCat.ofHom (X := X.hodgeTate n) (Y := X.hodgeTate (n + 1))
    { toFun := (X.bockstein d n).hom
      map_add' := map_add (X.bockstein d n).hom
      map_smul' := fun a x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        change X.reducedComplex.homology n at x
        exact map_smul (X.bockstein d n).hom b x }

@[reassoc (attr := simp)]
theorem beta_sq (n : ℕ) : X.beta d n ≫ X.beta d (n + 1) = 0 := by
  ext x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.bockstein_sq d n)) x

/-- The oriented Hodge–Tate Bockstein complex. -/
@[expose] def bocksteinComplex : CochainComplex (ModuleCat.{max u w} (A ⧸ P.ideal)) ℕ :=
  CochainComplex.of X.hodgeTate (X.beta d) (X.beta_sq d)

/-- Transformation rule over the quotient ring when the generator is rescaled. -/
theorem beta_change (e : P.Orientation) {a : A} (ha : a * d.gen = e.gen) (n : ℕ) :
    Ideal.Quotient.mk P.ideal a • X.beta e n = X.beta d n := by
  ext x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.bockstein_change d e ha n)) x

end TauCeti.Prism.Relative.CechDiagram
