/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.Prismatic.Orientation.Map
public import TauCeti.RingTheory.Prismatic.Relative.Frobenius

/-!
# Reduction of the prismatic Čech complex

An orientation `d` of the base prism induces compatible generators of all the prism ideals.
For any diagram of prismatic presentations, multiplication by `d` and reduction give a short
exact sequence of Čech complexes. We prove exactness on the actual envelopes in every degree.
The sequence is natural for comparison maps between presentations.
-/

public noncomputable section

open CategoryTheory ModuleCat

universe u v w

namespace TauCeti.Prism.Relative

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  (P : Prism p A) (R : Type v) [CommRing R] [Algebra A R]

/-- The reduction of the relative prism, viewed as a module via the base map. -/
@[expose] def reducedModule (X : Relative.{u, v, w} P R) : ModuleCat.{w} A :=
  let _ := Module.compHom (X.D ⧸ X.D.prism.ideal)
    ((Ideal.Quotient.mk X.D.prism.ideal).comp X.base.toRingHom)
  ModuleCat.of A (X.D ⧸ X.D.prism.ideal)

/-- Hodge–Tate structure presheaf with its underlying base module structure. -/
@[expose] def reductionModule : Relative.{u, v, w} P R ⥤ ModuleCat.{w} A where
  obj X := reducedModule P R X
  map {X Y} f := ofHom (X := reducedModule P R X) (Y := reducedModule P R Y)
    { toFun := ((reductionPresheaf P R).map f).hom
      map_add' := map_add ((reductionPresheaf P R).map f).hom
      map_smul' := fun a x ↦ by
        let g : (X.D ⧸ X.D.prism.ideal) →+* Y.D ⧸ Y.D.prism.ideal :=
          ((reductionPresheaf P R).map f).hom
        change X.D ⧸ X.D.prism.ideal at x
        change g (Ideal.Quotient.mk _ (X.base a) * x) =
          Ideal.Quotient.mk _ (Y.base a) * g x
        have e : g (Ideal.Quotient.mk _ (X.base a)) = Ideal.Quotient.mk _ (Y.base a) := by
          rw [← hom_base f]
          rfl
        rw [map_mul, e] }
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun x ↦ DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom ((reductionPresheaf P R).map_id X)) x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦ DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom ((reductionPresheaf P R).map_comp f g)) x)

/-- The quotient map on the structure presheaf in base modules. -/
@[expose] def reduce : structureModule.{u, v, w} P R ⟶ reductionModule P R where
  app X := ofHom (X := (structureModule P R).obj X) (Y := reducedModule P R X)
    { toFun := Ideal.Quotient.mk X.D.prism.ideal
      map_add' := map_add (Ideal.Quotient.mk X.D.prism.ideal)
      map_smul' := fun a x ↦ map_mul (Ideal.Quotient.mk X.D.prism.ideal) (X.base a) x }
  naturality _ _ _ := rfl

/-- Scalar multiplication on the structure presheaf. -/
@[expose] def multiply (a : A) : structureModule.{u, v, w} P R ⟶ structureModule P R where
  app X := ofHom (X := (structureModule P R).obj X) (Y := (structureModule P R).obj X)
    (LinearMap.lsmul A ((structureModule P R).obj X) a)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    (map_smul ((structureModule P R).map f).hom a x).symm)

namespace CechDiagram

variable {P R} {σ τ : Type w} {s : σ → R} {t : τ → R} (X : CechDiagram P s)
  (Y : CechDiagram P t) (d : P.Orientation)

/-- The Čech–Alexander complex of the reduction presheaf. -/
abbrev reducedComplex := X.nerve.complex.obj (reductionModule P R)

/-- Reduction of the Čech–Alexander complex. -/
@[expose] def reductionMap : X.complex ⟶ X.reducedComplex :=
  X.nerve.complex.map (reduce P R)

/-- Multiplication by a chosen generator on the Čech complex. -/
@[expose] def multiplyMap : X.complex ⟶ X.complex :=
  X.nerve.complex.map (multiply P R d.gen)

/-- Multiples of the generator vanish in the reduction. -/
@[reassoc (attr := simp)]
theorem multiplyMap_reductionMap : X.multiplyMap d ≫ X.reductionMap = 0 := by
  ext n x
  let T := (X.term n).obj
  change T.D at x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right (x : T.D) T.D.prism.ideal (T.base.map_mem d.gen_mem))

/-- The coefficient sequence defined by an orientation. -/
@[expose] def coefficientSequence : ShortComplex (CochainComplex (ModuleCat.{max u w} A) ℕ) :=
  ShortComplex.mk (X.multiplyMap d) X.reductionMap (X.multiplyMap_reductionMap d)

/-- Reduction modulo the generator is exact on the Čech complex. -/
theorem shortExact_coefficientSequence : (X.coefficientSequence d).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := (X.term n).obj
  let h := d.mapHom T.base
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change T.D at x
    change Ideal.Quotient.mk T.D.prism.ideal x = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, h.ideal_eq, Ideal.mem_span_singleton] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy.symm⟩
  · rw [ModuleCat.mono_iff_injective]
    exact h.isRegular.left
  · rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.mk_surjective (I := T.D.prism.ideal)

/-- Comparison of presentations gives a morphism of the coefficient sequences. -/
@[expose] def coefficientMap (f : X.base.obj ⟶ Y.base.obj) :
    X.coefficientSequence d ⟶ Y.coefficientSequence d :=
  ShortComplex.homMk (X.nerve.complexMap Y.nerve (structureModule P R) f)
    (X.nerve.complexMap Y.nerve (structureModule P R) f)
    (X.nerve.complexMap Y.nerve (reductionModule P R) f)
    (X.nerve.complexMap_naturality Y.nerve (multiply P R d.gen) f)
    (X.nerve.complexMap_naturality Y.nerve (reduce P R) f)

end CechDiagram

end TauCeti.Prism.Relative
