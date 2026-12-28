/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardFlatGradesTransport
public import TauCeti.RingTheory.QuotSMulTop
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Transport of the reductions by powers of a regular parameter

If the transported special fibre has no negative cohomology, the same holds for
the reductions modulo all powers, by a finite filtration. For a natural-number
parameter the resulting degree-zero comparison commutes with the projection maps.
This applies to the divided images and their cokernels in the Nygaard comparison.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure
open scoped Pointwise

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  [F.CommShift ℤ] [F.IsTriangulated]
  {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B}

/-- The short exact sequences with left term `X / x X` and right term
`X / xⁿ X` propagate the lower bound through the tower. -/
theorem isGE_transport_mod_pow {x : A} (hx : IsSMulRegular X x)
    (hm : ((transport F).obj (.of A (QuotSMulTop x X))).IsGE 0) (n : ℕ) :
    ((transport F).obj (.of A (QuotSMulTop (x ^ n) X))).IsGE 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply t.isGE_of_isZero
    apply (transport F).map_isZero
    apply ModuleCat.isZero_iff_subsingleton.mpr
    exact QuotSMulTop.subsingleton_iff_smul_right_surjective.mpr
      (fun y ↦ ⟨y, one_smul A y⟩)
  | succ n ih =>
    have he := QuotSMulTop.exact_mulPow (M := X) x n
    have hs := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero _ _ he.linearMap_comp_eq_zero)
      he (QuotSMulTop.mulPow_injective hx n) (Submodule.factor_surjective
        (Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow x (n.le_add_right 1))))
    exact t.isGE₂ _ (F.map_distinguished _ hs.singleTriangle_distinguished) 0 hm ih

variable [F.RightTExact t t] (p : ℕ) (hx : IsSMulRegular X (p : A))
  (e : (transportH0 F).obj X ≅ Y)

local notation "G" => transportH0 F

omit [F.RightTExact t t] [F.CommShift ℤ] [F.IsTriangulated] in
private theorem map_act_pow_of_additive [F.Additive] (n : ℕ) :
    (G).map (act X ((p : A) ^ n)) = act ((G).obj X) ((p : B) ^ n) := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, act_natCast, act_natCast, Functor.map_nsmul,
    CategoryTheory.Functor.map_id]

omit [F.RightTExact t t] in
private theorem exact_mod_pow (n : ℕ) :
    Function.Exact ((G).map (act X ((p : A) ^ n))).hom
      (e.hom ≫ modAct Y ((p : B) ^ n)).hom := by
  rw [map_act_pow_of_additive]
  intro z
  change Submodule.Quotient.mk (e.hom z) = (0 : QuotSMulTop ((p : B) ^ n) Y) ↔
    ∃ y : (G).obj X, (p : B) ^ n • y = z
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, _, hw⟩
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective w
    exact ⟨y, e.toLinearEquiv.injective ((map_smul _ _ _).trans hw)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨e.hom y, Submodule.mem_top, (map_smul e.hom.hom _ _).symm⟩

/-- Identify degree-zero cohomology of each reduction by a power with the
corresponding reduction of the transported module. -/
def modPowH0Equiv (n : ℕ) :
    (G).obj (.of A (QuotSMulTop ((p : A) ^ n) X)) ≃ₗ[B] QuotSMulTop ((p : B) ^ n) Y :=
  transportCokernelEquiv F (actComplex_shortExact X (hx.pow n))
    (e.hom ≫ modAct Y ((p : B) ^ n)).hom
    ((Submodule.mkQ_surjective _).comp e.toLinearEquiv.surjective) (exact_mod_pow F p e n)

/-- The comparison on H⁰ commutes with the quotient map. -/
theorem modPowH0Equiv_apply (n : ℕ) (z : (G).obj X) :
    modPowH0Equiv F p hx e n ((G).map (modAct X ((p : A) ^ n)) z) =
      modAct Y ((p : B) ^ n) (e.hom z) :=
  transportCokernelEquiv_apply F (actComplex_shortExact X (hx.pow n)) _ _
    (exact_mod_pow F p e n) z

variable (hm : ((transport F).obj (.of A (QuotSMulTop (p : A) X))).IsGE 0)

local notation "QX" n => ModuleCat.of A (QuotSMulTop ((p : A) ^ n) X)
local notation "N" n => ModuleCat.of B (QuotSMulTop ((p : B) ^ n) Y)
local notation "S" => singleFunctor (ModuleCat B) 0

/-- Derived comparison at every finite level, including the zero module at level zero. -/
def transportModPowIso (n : ℕ) : (transport F).obj (QX n) ≅ (S).obj (N n) :=
  have := isGE_transport_mod_pow F hx hm n
  have := isLE_transport F (QX n)
  isoSingleFunctorHomology _ 0 ≪≫ (S).mapIso (modPowH0Equiv F p hx e n).toModuleIso

local notation "E" => transportModPowIso F p hx e hm

/-- The derived comparisons commute with every transition in the tower. -/
theorem transportModPowIso_naturality {m n : ℕ} (h : m ≤ n) :
    (transport F).map (ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow (p : A) h)))) ≫ (E m).hom =
    (E n).hom ≫ (S).map (ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow (p : B) h)))) := by
  let π := ModuleCat.ofHom (Submodule.factor
    (Submodule.smul_top_le_smul_top_of_dvd (R := A) (M := X) (pow_dvd_pow (p : A) h)))
  have he : modAct X ((p : A) ^ n) ≫ π = modAct X ((p : A) ^ m) := rfl
  have := isLE_transport F (QX n)
  apply (homAddEquivOfIsLE (N m)).injective
  rw [homAddEquivOfIsLE_comp, homAddEquivOfIsLE_apply, homAddEquivOfIsLE_apply,
    Functor.map_comp, Category.assoc]
  simp only [transportModPowIso, Iso.trans_hom, Functor.mapIso_hom,
    homologyFunctor_map_isoSingleFunctorHomology_hom_comp]
  have : Epi ((G).map (modAct X ((p : A) ^ n))) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (rightExact_transportH0 F (actComplex_shortExact X (hx.pow n))).2
  apply (cancel_epi ((G).map (modAct X ((p : A) ^ n)))).mp
  rw [← Category.assoc]
  erw [← Functor.map_comp, he]
  ext z
  exact (modPowH0Equiv_apply F p hx e m z).trans
    (congrArg (Submodule.factor (Submodule.smul_top_le_smul_top_of_dvd
      (pow_dvd_pow (p : B) h))) (modPowH0Equiv_apply F p hx e n z)).symm

end TauCeti.Prismatic.Nygaard
