/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransportGrade
public import TauCeti.RingTheory.Prismatic.GoodFiltration
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Transport of divided Frobenius

A comparison for the Frobenius twist of the ring that respects multiplication
by the chosen generator induces a comparison modulo that generator. The
formula for divided Frobenius follows by cancellation. In particular no
comparison of Nygaard steps is part of the input.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]

/-- A Frobenius twist, viewed as a module over the source of Frobenius. -/
abbrev twist (φ : A →+* A) (X : Type u) [AddCommGroup X] [Module A X] :=
  (ModuleCat.restrictScalars φ).obj (ModuleCat.of A X)

/-- Frobenius as a linear map into its twist. -/
def toTwist (φ : A →+* A) : ModuleCat.of A A ⟶ twist φ A :=
  ModuleCat.semilinearMapAddEquiv φ (.of A A) (.of A A)
    { toFun := φ
      map_add' := map_add φ
      map_smul' := map_mul φ }

theorem toTwist_apply (φ : A →+* A) (x : A) : toTwist φ x = φ x := by
  rfl

/-- Multiplication on the underlying ring of the twist. -/
abbrev twistMul (φ : A →+* A) (a : A) : twist φ A ⟶ twist φ A :=
  (ModuleCat.restrictScalars φ).map (ModuleCat.ofHom (LinearMap.mulLeft A a))

/-- Reduction on the underlying ring of the twist. -/
abbrev twistMod (φ : A →+* A) (d : A) : twist φ A ⟶ twist φ (A ⧸ span {d}) :=
  (ModuleCat.restrictScalars φ).map (ModuleCat.ofHom (span {d}).mkQ)

/-- A comparison on the unit and its Frobenius twist, respecting Frobenius and
multiplication by the generator. -/
structure FrobeniusTransport (G : ModuleCat.{u} A ⥤ ModuleCat.{u} B)
    (φ : A →+* A) (ψ : B →+* B) (d : A) (b : B) where
  unit : G.obj (.of A A) ≅ ModuleCat.of B B
  twisted : G.obj (twist φ A) ≅ twist ψ B
  comm : G.map (toTwist φ) ≫ twisted.hom = unit.hom ≫ toTwist ψ
  mul : G.map (twistMul φ d) ≫ twisted.hom = twisted.hom ≫ twistMul ψ b

variable {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}

/-- Divided Frobenius with the scalar twist explicit. -/
abbrev dividedToTwist (φ : A →+* A) (hd : IsRegular d) (i : ℕ) :
    ModuleCat.of A (fil φ (span {d}) i) ⟶ twist φ A :=
  ModuleCat.semilinearMapAddEquiv φ (.of A _) (.of A A) (dividedFrobenius φ hd i)

/-- Graded divided Frobenius with the scalar twist explicit. -/
abbrev gradeToTwist (φ : A →+* A) (hd : IsRegular d) (i : ℕ) :
    ModuleCat.of A (gr φ (span {d}) i) ⟶ twist φ (A ⧸ span {d}) :=
  ModuleCat.semilinearMapAddEquiv φ (.of A _) (.of A _) (grDividedFrobenius φ hd i)

namespace FrobeniusTransport

variable {G : ModuleCat.{u} A ⥤ ModuleCat.{u} B} (c : FrobeniusTransport G φ ψ d b)

theorem mul_pow (i : ℕ) :
    G.map (twistMul φ (d ^ i)) ≫ c.twisted.hom = c.twisted.hom ≫ twistMul ψ (b ^ i) := by
  have aux {R : Type u} [CommRing R] (σ : R →+* R) (x y : R) :
      twistMul σ (x * y) = twistMul σ y ≫ twistMul σ x := by
    ext z
    exact mul_assoc x y z
  have one {R : Type u} [CommRing R] (σ : R →+* R) : twistMul σ 1 = 𝟙 _ := by
    ext z
    exact one_mul (show R from z)
  induction i with
  | zero => rw [pow_zero, pow_zero, one, one, G.map_id, Category.id_comp, Category.comp_id]
  | succ i ih =>
    rw [pow_succ, pow_succ, aux, aux, Functor.map_comp, Category.assoc, ih,
      ← Category.assoc, c.mul, Category.assoc]

theorem pow_mul_divided (hd : IsRegular d) (i : ℕ) (x : G.obj (.of A (fil φ (span {d}) i))) :
    b ^ i * (show B from c.twisted.hom (G.map (dividedToTwist φ hd i) x)) =
      ψ (c.unit.hom (G.map (ModuleCat.ofHom (fil φ (span {d}) i).subtype) x)) := by
  have he : dividedToTwist φ hd i ≫ twistMul φ (d ^ i) =
      ModuleCat.ofHom (fil φ (span {d}) i).subtype ≫ toTwist φ := by
    ext z
    exact pow_mul_dividedFrobenius hd z
  have H := congrArg (fun f ↦ G.map f ≫ c.twisted.hom) he
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, c.mul_pow, c.comm] at H
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom H) x

section Reduction

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B)}
  [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]
  (a : FrobeniusTransport (transportH0 F) φ ψ d b)

local notation "H" => transportH0 F

omit [HasDerivedCategory (ModuleCat.{u} A)] in
private theorem twist_exact (φ : A →+* A) (hd : IsRegular d) :
    ((mulQuotientSpanSingletonShortComplex d).map (ModuleCat.restrictScalars φ)).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (Ideal.exact_mulLeft_mkₐ_span_singleton d) hd.left
    (Ideal.Quotient.mkₐ_surjective A (span {d}))

omit [F.RightTExact t t] in
include a in
/-- Regularity in the target ensures that the derived transport of the twisted
reduction is discrete from below whenever the twisted ring is. -/
theorem isGE_twistMod (hd : IsRegular d) (hb : IsRegular b)
    (ht : ((transport F).obj (twist φ A)).IsGE 0) :
    ((transport F).obj (twist φ (A ⧸ span {d}))).IsGE 0 := by
  refine isGE_transport_of_mono F (twist_exact φ hd) ht ht ?_
  change Mono ((H).map (twistMul φ d))
  have hm : Mono (twistMul ψ b) := (ModuleCat.mono_iff_injective _).mpr hb.left
  exact mono_of_mono_fac a.mul

omit [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t] in
private theorem exact_mod :
    Function.Exact (((H).map (twistMul φ d)).hom)
      (a.twisted.hom ≫ twistMod ψ b).hom := by
  intro x
  let v : B := a.twisted.hom x
  change Ideal.Quotient.mk (span {b}) v = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have mul (y) : a.twisted.hom ((H).map (twistMul φ d) y) =
      b * (show B from a.twisted.hom y) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom a.mul) y
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := a.twisted.toLinearEquiv.surjective y
    refine ⟨z, a.twisted.toLinearEquiv.injective ?_⟩
    exact (mul z).trans ((congrArg (b * ·) hz).trans hy.symm)
  · rintro ⟨z, rfl⟩
    exact ⟨_, mul z⟩

/-- The comparison modulo the prism generator, deduced by right exactness. -/
def modEquiv (hd : IsRegular d) :
    (H).obj (twist φ (A ⧸ span {d})) ≃ₗ[B] twist ψ (B ⧸ span {b}) :=
  transportCokernelEquiv F (twist_exact φ hd) (a.twisted.hom ≫ twistMod ψ b).hom
    (Ideal.Quotient.mk_surjective.comp a.twisted.toLinearEquiv.surjective) a.exact_mod

theorem modEquiv_apply (hd : IsRegular d) (x : (H).obj (twist φ A)) :
    a.modEquiv hd ((H).map (twistMod φ d) x) = twistMod ψ b (a.twisted.hom x) :=
  transportCokernelEquiv_apply F (twist_exact φ hd) _ _ _ x

omit [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t] in
/-- The transported filtration satisfies the Nygaard divisibility bound. -/
theorem le_fil (hd : IsRegular d) (i : ℕ) :
    transportIdeal F a.unit (fil φ (span {d}) i) ≤ fil ψ (span {b}) i := by
  rintro _ ⟨x, rfl⟩
  exact mem_fil_span_singleton_iff.mpr ⟨_, (a.pow_mul_divided hd i x).symm⟩

variable (hd : IsRegular d) (hb : IsRegular b)
  (hgr : ∀ i, ((transport F).obj (.of A (gr φ (span {d}) i))).IsGE 0)

local notation "M" => fil φ (span (singleton d))
local notation "N" => transportIdeal F a.unit ∘ M
local notation "E" => transportGradeEquiv F a.unit M fil_zero fil_antitone hgr

/-- The graded comparison intertwines the two divided Frobenius maps. -/
theorem grade_comm (i : ℕ) (x : (H).obj (.of A (gr φ (span {d}) i))) :
    grDividedFrobeniusOfLE ψ hb N (a.le_fil hd) i (E i x) =
      a.modEquiv hd ((H).map (gradeToTwist φ hd i) x) := by
  let D := Submodule.comap (M i).subtype (M (i + 1))
  have he : ModuleCat.ofHom D.mkQ ≫ gradeToTwist φ hd i =
      dividedToTwist φ hd i ≫ twistMod φ d := by
    ext z
    exact grDividedFrobenius_mk φ hd z
  obtain ⟨z, rfl⟩ := (rightExact_transportH0 F D.shortExact_quotientShortComplex).2 x
  change grDividedFrobeniusOfLE ψ hb N (a.le_fil hd) i
    (E i (((H).map (ModuleCat.ofHom D.mkQ)).hom z)) =
      a.modEquiv hd (((H).map (ModuleCat.ofHom D.mkQ) ≫ (H).map (gradeToTwist φ hd i)) z)
  rw [transportGradeEquiv_apply, grDividedFrobeniusOfLE_mk, ← Functor.map_comp,
    he, Functor.map_comp, ModuleCat.comp_apply, modEquiv_apply]
  exact congrArg (Submodule.Quotient.mk (p := span {b}))
    ((dividedFrobenius_eq_iff hb).mpr (a.pow_mul_divided hd i z))

include hgr in
/-- The image is the transported image in the twisted reduction, without an
injectivity assumption on the transported graded map. -/
theorem range_grade (i : ℕ) :
    Set.range (grDividedFrobeniusOfLE ψ hb N (a.le_fil hd) i) =
      Set.range (fun x ↦ (show B ⧸ span {b} from
        a.modEquiv hd ((H).map (gradeToTwist φ hd i) x))) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (E i).surjective z
    exact ⟨x, (a.grade_comm hd hb hgr i x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨E i x, a.grade_comm hd hb hgr i x⟩

include hgr hb in
/-- Injectivity after transport recognizes the Nygaard filtration. -/
theorem eq_fil (hinj : ∀ i, Function.Injective ((H).map (gradeToTwist φ hd i))) :
    N = fil ψ (span {b}) := by
  have hz : (N) 0 = ⊤ := by
    simp only [Function.comp_apply, fil_zero, transportIdeal_top]
  refine (eq_fil_iff_grDividedFrobeniusOfLE_injective ψ hb N (a.le_fil hd) hz).mpr ?_
  intro i x y
  obtain ⟨x, rfl⟩ := (E i).surjective x
  obtain ⟨y, rfl⟩ := (E i).surjective y
  rw [a.grade_comm hd hb hgr, a.grade_comm hd hb hgr]
  exact fun h ↦ congrArg (E i) (hinj i ((a.modEquiv hd).injective h))

end Reduction

end FrobeniusTransport

end TauCeti.Prismatic.Nygaard
