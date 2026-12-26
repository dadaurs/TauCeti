/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Relative.Bockstein

/-!
# Change of presentation and orientation for the Bockstein complex

The comparison maps on reduced Čech cohomology commute with the Bockstein. They are
independent of the chosen lift and assemble into a canonical isomorphism of complexes
for any two presentations. Replacing the generator `d` by `u * d` identifies the new
complex with the old one by multiplication by `u ^ n` in degree `n`.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

universe u v w

namespace TauCeti.Prism.Relative.CechDiagram

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A]
  {P : Prism p A} {R : Type v} [CommRing R] [Algebra A R] {σ τ ι : Type w}
  {s : σ → R} {t : τ → R} {r : ι → R} (X : CechDiagram P s) (Y : CechDiagram P t)
  (Z : CechDiagram P r) (d e : P.Orientation)

/-- The comparison on reduced cohomology, linear over the quotient ring. -/
@[expose] def hodgeTateMap (f : X.base.obj ⟶ Y.base.obj) (n : ℕ) :
    X.hodgeTate n ⟶ Y.hodgeTate n :=
  let g := homologyMap (X.nerve.complexMap Y.nerve (reductionModule P R) f) n
  ModuleCat.ofHom (X := X.hodgeTate n) (Y := Y.hodgeTate n)
    { toFun := g.hom
      map_add' := map_add g.hom
      map_smul' := fun a x ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
        change X.reducedComplex.homology n at x
        exact map_smul g.hom b x }

/-- The comparison on reduced cohomology commutes with the quotient-linear differential. -/
@[reassoc]
theorem beta_naturality (f : X.base.obj ⟶ Y.base.obj) (n : ℕ) :
    X.beta d n ≫ X.hodgeTateMap Y f (n + 1) = X.hodgeTateMap Y f n ≫ Y.beta d n := by
  ext x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (X.bockstein_naturality Y d f n)) x

/-- The induced map of Bockstein complexes. -/
@[expose] def bocksteinMap (f : X.base.obj ⟶ Y.base.obj) :
    X.bocksteinComplex d ⟶ Y.bocksteinComplex d :=
  CochainComplex.ofHom (X.hodgeTateMap Y f) fun n ↦ by
    simp only [bocksteinComplex, CochainComplex.of_d]
    exact X.beta_naturality Y d f n

/-- The cochain map is independent of the choice of a map between the presentations. -/
theorem bocksteinMap_eq (f g : X.base.obj ⟶ Y.base.obj) :
    X.bocksteinMap Y d f = X.bocksteinMap Y d g := by
  ext n x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (X.nerve.homologyMap_eq Y.nerve (reductionModule P R) f g n)) x

@[simp]
theorem bocksteinMap_id : X.bocksteinMap X d (𝟙 X.base.obj) = 𝟙 (X.bocksteinComplex d) := by
  ext n x
  have h : homologyMap (X.nerve.complexMap X.nerve (reductionModule P R) (𝟙 X.base.obj)) n =
      𝟙 (X.reducedComplex.homology n) := by rw [CechCoproduct.complexMap_id, homologyMap_id]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

theorem bocksteinMap_comp (f : X.base.obj ⟶ Y.base.obj) (g : Y.base.obj ⟶ Z.base.obj) :
    X.bocksteinMap Z d (f ≫ g) = X.bocksteinMap Y d f ≫ Y.bocksteinMap Z d g := by
  ext n x
  have h := congrArg (fun φ ↦ homologyMap φ n)
    (X.nerve.complexMap_comp Y.nerve Z.nerve (reductionModule P R) f g)
  rw [homologyMap_comp] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x

/-- The canonical comparison of the two Bockstein complexes. -/
@[expose] def bocksteinIso : X.bocksteinComplex d ≅ Y.bocksteinComplex d where
  hom := X.bocksteinMap Y d (X.base.weaklyInitial _).some
  inv := Y.bocksteinMap X d (Y.base.weaklyInitial _).some
  hom_inv_id := by
    rw [← bocksteinMap_comp, X.bocksteinMap_eq X d _ (𝟙 _), bocksteinMap_id]
  inv_hom_id := by
    rw [← bocksteinMap_comp, Y.bocksteinMap_eq Y d _ (𝟙 _), bocksteinMap_id]

/-- Comparison is transitive without any compatibility choices on lifts. -/
theorem bocksteinIso_trans :
    (X.bocksteinIso Y d).trans (Y.bocksteinIso Z d) = X.bocksteinIso Z d := by
  apply Iso.ext
  change X.bocksteinMap Y d _ ≫ Y.bocksteinMap Z d _ = X.bocksteinMap Z d _
  rw [← bocksteinMap_comp]
  exact X.bocksteinMap_eq Z d _ _

/-- Rescale the degree-`n` component by the `n`-th power of the change of generator. -/
@[expose] def rescale {a : A} (ha : a * d.gen = e.gen) :
    X.bocksteinComplex e ⟶ X.bocksteinComplex d :=
  CochainComplex.ofHom (fun n ↦ Ideal.Quotient.mk P.ideal a ^ n • 𝟙 (X.hodgeTate n))
    fun n ↦ by
      simp only [bocksteinComplex, CochainComplex.of_d]
      rw [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp, pow_succ,
        mul_smul, X.beta_change d e ha]

/-- Changing orientations gives an isomorphism of Bockstein complexes. -/
@[expose] def orientationIso (a : Aˣ) (ha : (a : A) * d.gen = e.gen) :
    X.bocksteinComplex e ≅ X.bocksteinComplex d where
  hom := X.rescale d e ha
  inv := X.rescale e d (a := ↑a⁻¹) (by rw [← ha, ← mul_assoc, Units.inv_mul, one_mul])
  hom_inv_id := by
    ext n : 1
    change (_ ^ n • 𝟙 (X.hodgeTate n)) ≫ (_ ^ n • 𝟙 (X.hodgeTate n)) = 𝟙 (X.hodgeTate n)
    erw [Linear.smul_comp, Category.id_comp, smul_smul, ← mul_pow, ← map_mul,
      Units.mul_inv, map_one, one_pow, one_smul]
  inv_hom_id := by
    ext n : 1
    change (_ ^ n • 𝟙 (X.hodgeTate n)) ≫ (_ ^ n • 𝟙 (X.hodgeTate n)) = 𝟙 (X.hodgeTate n)
    erw [Linear.smul_comp, Category.id_comp, smul_smul, ← mul_pow, ← map_mul,
      Units.inv_mul, map_one, one_pow, one_smul]

/-- Rescaling commutes with comparison between presentations. -/
@[reassoc]
theorem rescale_naturality {a : A} (ha : a * d.gen = e.gen) (f : X.base.obj ⟶ Y.base.obj) :
    X.rescale d e ha ≫ X.bocksteinMap Y d f = X.bocksteinMap Y e f ≫ Y.rescale d e ha := by
  ext n : 1
  change (Ideal.Quotient.mk P.ideal a ^ n • 𝟙 (X.hodgeTate n)) ≫ X.hodgeTateMap Y f n =
    X.hodgeTateMap Y f n ≫ (Ideal.Quotient.mk P.ideal a ^ n • 𝟙 (Y.hodgeTate n))
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Two successive changes of generator act by the powers of the product. -/
theorem rescale_comp (c : P.Orientation) {a b : A} (ha : a * d.gen = e.gen)
    (hb : b * e.gen = c.gen) :
    X.rescale e c hb ≫ X.rescale d e ha =
      X.rescale d c (a := b * a) (by rw [mul_assoc, ha, hb]) := by
  ext n : 1
  change (Ideal.Quotient.mk P.ideal b ^ n • 𝟙 (X.hodgeTate n)) ≫
    (Ideal.Quotient.mk P.ideal a ^ n • 𝟙 (X.hodgeTate n)) =
      Ideal.Quotient.mk P.ideal (b * a) ^ n • 𝟙 (X.hodgeTate n)
  rw [Linear.smul_comp, Category.id_comp, smul_smul, ← mul_pow, map_mul]

end TauCeti.Prism.Relative.CechDiagram
