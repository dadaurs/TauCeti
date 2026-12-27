/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardConjugateComparison

/-!
# One step of the Nygaard comparison

Only right exactness on H⁰ enters this calculation. At any index
where the transported ideal is the Nygaard ideal we compute the
image of the divided map. Injectivity on that transported grade
then identifies the next ideal. This order matters for descent,
where the comparison for the grades is itself to be proved.
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure Ideal

universe w w' u

namespace TauCeti.Prismatic.Nygaard.FrobeniusTransport

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  {φ : A →+* A} {ψ : B →+* B} {d : A} {b : B}
  {F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B)}
  [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]
  (a : FrobeniusTransport (transportH0 F) φ ψ d b)
  (hd : IsRegular d) (hb : IsRegular b) (i : ℕ)

local notation "G" => transportH0 F
local notation "M" => fil φ (span (singleton d))
local notation "L" => fil ψ (span (singleton b))
local notation "D" => Submodule.comap (Submodule.subtype (M i)) (M (i + 1))
local notation "N" => transportIdeal F a.unit ∘ M
local notation "U" => transportInclusion F a.unit (M i)

omit [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t] in
include hd in
theorem mem_of_transport (x : (G).obj (.of A (M i))) : U x ∈ L i :=
  a.le_fil hd i ⟨x, rfl⟩

/-- Compatibility on representatives, without discreteness of any transported quotient. -/
theorem grade_comm_mk (x : (G).obj (.of A (M i))) :
    gradeToTwist ψ hb i (Submodule.Quotient.mk
      (⟨U x, a.mem_of_transport hd i x⟩ : L i)) =
      a.modEquiv hd ((G).map (gradeToTwist φ hd i) ((G).map (ModuleCat.ofHom (D).mkQ) x)) := by
  have he : ModuleCat.ofHom (D).mkQ ≫ gradeToTwist φ hd i =
      dividedToTwist φ hd i ≫ twistMod φ d := by
    ext z
    exact grDividedFrobenius_mk φ hd z
  conv_rhs =>
    rw [← ModuleCat.comp_apply, ← Functor.map_comp, he, Functor.map_comp, ModuleCat.comp_apply,
      modEquiv_apply]
  refine (grDividedFrobenius_mk ψ hb (⟨U x, a.mem_of_transport hd i x⟩ : L i)).trans ?_
  exact congrArg (Submodule.Quotient.mk (p := span {b}))
    ((dividedFrobenius_eq_iff hb (x := (⟨U x, a.mem_of_transport hd i x⟩ : L i))
      (y := a.twisted.hom ((G).map (dividedToTwist φ hd i) x))).mpr (a.pow_mul_divided hd i x))

variable (hi : transportIdeal F a.unit (fil φ (span {d}) i) = fil ψ (span {b}) i)

include hi in
/-- Agreement of ideals at index `i` suffices for the image comparison at `i`. -/
theorem range_grade_of_step :
    ((gradeToTwist ψ hb i).hom.range : Set _) =
      Set.range (fun x ↦ a.modEquiv hd ((G).map (gradeToTwist φ hd i) x)) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
    obtain ⟨x, hx⟩ := hi.ge v.property
    have he : (⟨U x, a.mem_of_transport hd i x⟩ : L i) = v := Subtype.ext hx
    exact ⟨_, (a.grade_comm_mk hd hb i x).symm.trans
      (congrArg (fun t : L i ↦ gradeToTwist ψ hb i (Submodule.Quotient.mk t)) he)⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := (rightExact_transportH0 F (D).shortExact_quotientShortComplex).2 z
    exact ⟨_, a.grade_comm_mk hd hb i x⟩

include hi hb in
/-- Recognition at a successor uses only the injectivity at the preceding grade. -/
theorem eq_fil_succ (hinj : Function.Injective ((G).map (gradeToTwist φ hd i))) :
    N (i + 1) = L (i + 1) := by
  refine le_antisymm (a.le_fil hd _) fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hi.ge (fil_antitone (Nat.le_succ i) hy)
  have hzero : (Submodule.Quotient.mk
      (⟨U x, a.mem_of_transport hd i x⟩ : L i) : gr ψ (span {b}) i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hy
  have hx : (G).map (ModuleCat.ofHom (D).mkQ) x = 0 := by
    apply hinj
    apply (a.modEquiv hd).injective
    rw [← a.grade_comm_mk hd hb i x, hzero, map_zero, map_zero, map_zero]
  obtain ⟨z, hz⟩ := ((rightExact_transportH0 F (D).shortExact_quotientShortComplex).1 x).mp hx
  let c := (Submodule.comapSubtypeEquivOfLe
    (show M (i + 1) ≤ M i from fil_antitone (Nat.le_succ i))).toModuleIso
  have hcomp : ModuleCat.ofHom (D).subtype ≫ ModuleCat.ofHom (M i).subtype =
      c.hom ≫ ModuleCat.ofHom (M (i + 1)).subtype := rfl
  change (G).map (ModuleCat.ofHom (D).subtype) z = x at hz
  refine ⟨(G).map c.hom z, ?_⟩
  change a.unit.hom ((G).map _ ((G).map _ z)) = a.unit.hom ((G).map _ x)
  apply congrArg a.unit.hom
  rw [← hz, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, hcomp]

include hi hb in
/-- Equality with a compatible step forces agreement at the next index. -/
theorem eq_fil_succ_of_step {C : Submodule A (twist φ (A ⧸ span {d}))}
    {C' : Submodule B (twist ψ (B ⧸ span {b}))} (e : StepComparison a hd C C')
    (he : (gradeToTwist φ hd i).hom.range = C) : N (i + 1) = L (i + 1) := by
  let l := ((LinearEquiv.ofInjective (gradeToTwist φ hd i).hom
    (grDividedFrobenius_injective φ hd i)).trans (LinearEquiv.ofEq _ _ he)).toModuleIso
  have hl : gradeToTwist φ hd i = l.hom ≫ ModuleCat.ofHom C.subtype := by ext; rfl
  have : Mono (ModuleCat.ofHom C'.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr C'.subtype_injective
  have : Mono ((G).map (ModuleCat.ofHom C.subtype)) := mono_of_mono_fac e.comm
  apply a.eq_fil_succ hd hb i hi
  rw [hl, Functor.map_comp]
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

end TauCeti.Prismatic.Nygaard.FrobeniusTransport
