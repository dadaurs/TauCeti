/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.BicartesianSquare
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.HomotopyCategory
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.OfBiproducts

/-!
# The homotopy category of a stable quasicategory is additive

Let `C` be a stable quasicategory. We show that its homotopy category is preadditive
(`SSet.HomotopyCategory.preadditive`) and has finite biproducts
(`SSet.HomotopyCategory.hasFiniteBiproducts`).

The main step is a splitting lemma (`SSet.HomotopyCategory.IsBicartesian.of_retraction`): if
`i : Y ⟶ V` has a retraction `u`, then the cofibre `κ : V ⟶ K` of `i` and `u` exhibit `V` as the
product of `K` and `Y`. Indeed, let `K'` be the pushout of `κ` and `u`. Pasting this pushout square
to the cofibre square of `i` shows that `K'` is a cobase change of a zero object along the
identity `u ∘ i`, so it is a zero object. This gives the biproduct of `X` and `Y`: it is their
coproduct `Q`, and the cofibre of `X ⟶ Q` is `Y`. It also gives additive inverses: the splitting of
`Y ⊕ Y` by the codiagonal contains a morphism `Y ⟶ Y ⊕ Y` with components `-1` and `1`.

The construction of biproducts and of additive inverses by splittings follows the formalization in
the Golden Library (`Canon/Lemmas/InfinityCat/Stable/Additive`,
github.com/formal-math-library/quantum-topology, Apache 2.0).

## References

* J. Lurie, *Higher Algebra*, Lemma 1.1.2.9.
-/

public section

universe u

open CategoryTheory Limits Simplicial ZeroObject

namespace SSet.HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory] [C.IsStable] {X Y V K O : C.HomotopyCategory}

/-- **The splitting lemma.** Let `κ : V ⟶ K` be the cofibre of `i : Y ⟶ V`, and let `u` be a
retraction of `i`. Then `κ` and `u` form a bicartesian square over a zero object, so they exhibit
`V` as the product of `K` and `Y`. -/
theorem IsBicartesian.of_retraction {i : Y ⟶ V} {t : Y ⟶ O} {κ : V ⟶ K} {z : O ⟶ K}
    (h : IsBicartesian i t κ z) (hO : IsZero O) {u : V ⟶ Y} (hu : i ≫ u = 𝟙 Y) :
    ∃ (Z : C.HomotopyCategory) (f : K ⟶ Z) (g : Y ⟶ Z), IsZero Z ∧ IsBicartesian κ u f g := by
  obtain ⟨Z, f, g, h'⟩ := exists_of_span κ u
  have hp := h.paste_horiz h'.flip
  rw [hu] at hp
  have := hp.isIso_of_isIso'
  exact ⟨Z, f, g, hO.of_iso (asIso (z ≫ f)).symm, h'⟩

/-- The cofibre of the inclusion of a retract is an epimorphism. -/
lemma IsBicartesian.epi_of_retraction {i : Y ⟶ V} {t : Y ⟶ O} {κ : V ⟶ K} {z : O ⟶ K}
    (h : IsBicartesian i t κ z) (hO : IsZero O) {u : V ⟶ Y} (hu : i ≫ u = 𝟙 Y) : Epi κ := by
  obtain ⟨Z, f, g, hZ, h'⟩ := h.of_retraction hO hu
  have := hZ.hasZeroObject
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := C.HomotopyCategory)
  obtain ⟨s, hs, -⟩ := h'.exists_lift (p := 𝟙 K) (q := 0) (hZ.eq_of_tgt _ _)
  exact ⟨fun a b hab ↦ by simpa [reassoc_of% hs] using congrArg (s ≫ ·) hab⟩

section

attribute [local instance] HasZeroObject.zeroMorphismsOfZeroObject

private lemma exists_isBilimit (X Y : C.HomotopyCategory) :
    ∃ B : BinaryBicone X Y, Nonempty B.IsBilimit := by
  have hO := isZero_zero C.HomotopyCategory
  obtain ⟨Q, i, j, hQ⟩ := IsBicartesian.exists_of_span (0 : 0 ⟶ X) (0 : 0 ⟶ Y)
  obtain ⟨K, κ, z, hK⟩ := IsBicartesian.exists_of_span i (0 : X ⟶ 0)
  obtain ⟨p, hip, hjp⟩ := hQ.exists_desc (p := 𝟙 X) (q := 0) (hO.eq_of_src _ _)
  -- The cofibre `K` of `i` is `Y`.
  have : IsIso (j ≫ κ) := (hQ.paste_horiz hK.flip).isIso_of_isIso'
  have hiκ : i ≫ κ = 0 := by rw [hK.w, zero_comp]
  obtain ⟨Z, f, g, hZ, h⟩ := hK.of_retraction hO hip
  let B : BinaryBicone X Y :=
    { pt := Q
      fst := p
      snd := κ ≫ inv (j ≫ κ)
      inl := i
      inr := j
      inl_fst := hip
      inl_snd := by rw [reassoc_of% hiκ, zero_comp]
      inr_fst := hjp
      inr_snd := by rw [← Category.assoc, IsIso.hom_inv_id] }
  have hκ : B.snd ≫ j ≫ κ = κ := by simp [B]
  have hκ' (T : C.HomotopyCategory) (m : T ⟶ Q) : m ≫ κ = (m ≫ B.snd) ≫ j ≫ κ := by
    rw [Category.assoc, hκ]
  have hl (T : C.HomotopyCategory) (a : T ⟶ X) (b : T ⟶ Y) :
      ∃ m : T ⟶ Q, m ≫ B.fst = a ∧ m ≫ B.snd = b := by
    obtain ⟨m, hm, hm'⟩ := h.exists_lift (p := b ≫ j ≫ κ) (q := a) (hZ.eq_of_tgt _ _)
    exact ⟨m, hm', by rw [← cancel_mono (j ≫ κ), Category.assoc, hκ, hm]⟩
  have hc (T : C.HomotopyCategory) (a : X ⟶ T) (b : Y ⟶ T) :
      ∃ m : Q ⟶ T, B.inl ≫ m = a ∧ B.inr ≫ m = b := hQ.exists_desc (hO.eq_of_src _ _)
  exact ⟨B, ⟨{
    isLimit := BinaryFan.IsLimit.mk _ (fun a b ↦ (hl _ a b).choose)
      (fun a b ↦ (hl _ a b).choose_spec.1) (fun a b ↦ (hl _ a b).choose_spec.2)
      (fun a b m h₁ h₂ ↦ h.hom_ext hZ
        (by
          have h₃ : m ≫ B.snd = (hl _ a b).choose ≫ B.snd :=
            h₂.trans (hl _ a b).choose_spec.2.symm
          exact (hκ' _ m).trans ((congrArg (· ≫ j ≫ κ) h₃).trans (hκ' _ _).symm))
        (h₁.trans (hl _ a b).choose_spec.1.symm))
    isColimit := BinaryCofan.IsColimit.mk _ (fun a b ↦ (hc _ a b).choose)
      (fun a b ↦ (hc _ a b).choose_spec.1) (fun a b ↦ (hc _ a b).choose_spec.2)
      (fun a b m h₁ h₂ ↦ hQ.hom_ext' hO (h₁.trans (hc _ a b).choose_spec.1.symm)
        (h₂.trans (hc _ a b).choose_spec.2.symm)) }⟩⟩

private lemma hasBinaryBiproducts_aux : HasBinaryBiproducts C.HomotopyCategory :=
  ⟨fun X Y ↦ ⟨⟨(exists_isBilimit X Y).choose, (exists_isBilimit X Y).choose_spec.some⟩⟩⟩

attribute [local instance] hasBinaryBiproducts_aux
  SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

/-- There is a morphism `Y ⟶ Y ⊕ Y` whose second component is the identity and whose components have
sum zero. -/
private lemma exists_complement (Y : C.HomotopyCategory) :
    ∃ w : Y ⟶ Y ⊞ Y, w ≫ biprod.snd = 𝟙 Y ∧ w ≫ biprod.desc (𝟙 Y) (𝟙 Y) = 0 := by
  have hO := isZero_zero C.HomotopyCategory
  obtain ⟨K, κ, z, hK⟩ := IsBicartesian.exists_of_span (biprod.inl : Y ⟶ Y ⊞ Y) (0 : Y ⟶ 0)
  obtain ⟨Z, f, g, hZ, h⟩ := hK.of_retraction hO (u := biprod.desc (𝟙 Y) (𝟙 Y)) (by simp)
  obtain ⟨r, hr, -⟩ := hK.exists_desc (p := biprod.snd) (q := 0) (by simp)
  obtain ⟨w, hw, hw'⟩ := h.exists_lift (p := biprod.inr ≫ κ) (q := (0 : Y ⟶ Y)) (hZ.eq_of_tgt _ _)
  exact ⟨w, by rw [← hr, reassoc_of% hw, hr, biprod.inr_snd], hw'⟩

private lemma exists_add_eq_zero (f : X ⟶ Y) : ∃ g : X ⟶ Y, g + f = 0 := by
  obtain ⟨w, hw, hw'⟩ := exists_complement Y
  have e : (w ≫ biprod.fst) + 𝟙 Y = 0 := by
    rw [SemiadditiveOfBinaryBiproducts.add_eq_left_addition, ← hw']
    congr 1
    ext <;> simp [hw]
  refine ⟨f ≫ w ≫ biprod.fst, ?_⟩
  calc (f ≫ w ≫ biprod.fst) + f = f ≫ (w ≫ biprod.fst) + f ≫ 𝟙 Y := by rw [Category.comp_id]
    _ = f ≫ ((w ≫ biprod.fst) + 𝟙 Y) := (SemiadditiveOfBinaryBiproducts.comp_add _ _ _).symm
    _ = 0 := by rw [e, comp_zero]

variable (C) in
/-- The homotopy category of a stable quasicategory has a preadditive structure. The sum of two
morphisms is given by the biproducts. -/
theorem nonempty_preadditive : Nonempty (Preadditive C.HomotopyCategory) := ⟨{
  homGroup X Y :=
    let M : AddCommMonoid (X ⟶ Y) :=
      SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts X Y
    { M with
      neg f := (exists_add_eq_zero f).choose
      neg_add_cancel f := (exists_add_eq_zero f).choose_spec
      zsmul := letI : Neg (X ⟶ Y) := ⟨fun f ↦ (exists_add_eq_zero f).choose⟩; zsmulRec }
  add_comp _ _ _ f f' g := SemiadditiveOfBinaryBiproducts.add_comp f f' g
  comp_add _ _ _ f g g' := SemiadditiveOfBinaryBiproducts.comp_add f g g' }⟩

end

variable (C) in
/-- **The homotopy category of a stable quasicategory is preadditive.** -/
noncomputable instance preadditive : Preadditive C.HomotopyCategory :=
  Classical.choice (nonempty_preadditive C)

variable (C) in
/-- The homotopy category of a stable quasicategory has finite biproducts. -/
instance hasFiniteBiproducts : HasFiniteBiproducts C.HomotopyCategory := by
  have : HasBinaryProducts C.HomotopyCategory := by
    let := HasZeroObject.zeroMorphismsOfZeroObject (C := C.HomotopyCategory)
    have : HasBinaryBiproducts C.HomotopyCategory := hasBinaryBiproducts_aux
    infer_instance
  have : HasFiniteProducts C.HomotopyCategory := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end SSet.HomotopyCategory
