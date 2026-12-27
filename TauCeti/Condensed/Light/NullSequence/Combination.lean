/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Families
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sets.Closeds

import TauCeti.Condensed.Light.Basic
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Multiples of the generators of the null-sequence module

Let `eₘ` be the generators of the null-sequence module. For a light profinite set `S` and a
sequence of clopen subsets `Aₘ` of `S`, the family over `S` of null sequences which is `eₘ` at the
index `m` on `Aₘ` and zero elsewhere is a section of `nullSeq R` over `ℕ∪{∞} × S`
(`TauCeti.indicatorNullFamily`). No uniformity in `m` is needed: the terms at `m` tend to zero
because the `eₘ` do.

These families are additive in the sets `Aₘ`. Hence, for a sequence of locally constant functions
`cₘ : S → R` which take only finitely many values altogether, the family `m ↦ cₘ • eₘ` is a well
defined section of `nullSeq R` over `ℕ∪{∞} × S`, namely `∑ᵢ r i • 1_{ℓₘ = i} eₘ` for any finite
labelling `ℓ` with `cₘ = r (ℓₘ)`. That this does not depend on the labelling is
`TauCeti.sum_smul_indicatorNullFamily_eq`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite TopologicalSpace

namespace TauCeti

section Maps

variable {S T : LightProfinite.{u}}

open Classical in
/-- For clopen subsets `Aₘ` of `S`, the map `ℕ∪{∞} × S ⟶ ℕ∪{∞}` that sends `(m, s)` to `m` when `s`
lies in `Aₘ` and every other point to `∞`. -/
noncomputable def sequenceIndicator (A : ℕ → Clopens S) : liftedSequence.{u} ⊗ S ⟶ liftedSequence :=
  CompHausLike.ofHom _
    ⟨fun p ↦ if ∃ m, fst liftedSequence S p = sequencePoint m ∧ snd liftedSequence S p ∈ A m then
      fst liftedSequence S p else sequenceInfty, continuous_of_isClopen_preimage_sequencePoint
        fun k ↦ by
      refine (congrArg IsClopen ?_).mpr (((isClopen_singleton_sequencePoint k).preimage
        (fst liftedSequence S).hom.hom.continuous).inter
          ((A k).isClopen.preimage (snd liftedSequence S).hom.hom.continuous))
      refine Set.ext fun p ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        split_ifs at h with hp
        · obtain ⟨m, hm, hm'⟩ := hp
          obtain rfl := sequencePoint_injective (hm.symm.trans h)
          exact ⟨h, hm'⟩
        · exact absurd h (sequenceInfty_ne_sequencePoint k)
      · intro h
        rw [ite_eq_left ⟨k, h.1, h.2⟩]
        exact h.1⟩

open Classical in
/-- The map `sequenceIndicator A` at a finite index. -/
@[simp]
lemma sequenceIndicator_prodMk_sequencePoint (A : ℕ → Clopens S) (m : ℕ) (s : S) :
    sequenceIndicator A (prodMk (sequencePoint m) s) =
      if s ∈ A m then sequencePoint m else sequenceInfty := by
  have h : (∃ k, sequencePoint.{u} m = sequencePoint k ∧ s ∈ A k) ↔ s ∈ A m :=
    ⟨fun ⟨k, hk, hs⟩ ↦ sequencePoint_injective hk ▸ hs, fun h ↦ ⟨m, rfl, h⟩⟩
  exact if_congr h rfl rfl

/-- The map `sequenceIndicator A` keeps infinity. -/
@[simp]
lemma sequenceIndicator_prodMk_sequenceInfty (A : ℕ → Clopens S) (s : S) :
    sequenceIndicator A (prodMk sequenceInfty s) = sequenceInfty :=
  ite_self _

/-- The maps `sequenceIndicator A` are compatible with restriction of the parameter. -/
lemma whiskerLeft_comp_sequenceIndicator (f : T ⟶ S) (A : ℕ → Clopens S) :
    liftedSequence ◁ f ≫ sequenceIndicator A =
      sequenceIndicator fun m ↦ ⟨f ⁻¹' A m, (A m).isClopen.preimage f.hom.hom.continuous⟩ := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h m s
  rw [ConcreteCategory.comp_apply, whiskerLeft_prodMk]
  induction m using liftedSequence_cases with
  | hpoint m =>
    rw [sequenceIndicator_prodMk_sequencePoint, sequenceIndicator_prodMk_sequencePoint]
    rfl
  | hinfty => simp

end Maps

section Module

variable {R : Type u} [CommRing R] {S T W : LightProfinite.{u}}

/-- Restriction of a null sequence along a map `γ` that agrees pointwise with one of two maps `α`
and `β` while the other one is at infinity is the sum of the restrictions along `α` and `β`. -/
lemma map_eq_map_add_map_of_sequence {M : LightCondMod R} {y : M.obj.obj (op liftedSequence.{u})}
    (hy : M.obj.map inftyPoint.op y = 0) (α β γ : W ⟶ liftedSequence)
    (h : ∀ w, (α w = sequenceInfty ∧ γ w = β w) ∨ (β w = sequenceInfty ∧ γ w = α w)) :
    M.obj.map γ.op y = M.obj.map α.op y + M.obj.map β.op y := by
  have h' (f : W ⟶ liftedSequence) : M.obj.map f.op y =
      M.obj.map (lift f (𝟙 W)).op (M.obj.map (fst liftedSequence W).op y) := by
    rw [LightCondMod.map_map, lift_fst]
  rw [h' α, h' β, h' γ]
  refine map_eq_map_add_map ?_ _ _ _ fun w ↦ ?_
  · rw [LightCondMod.map_map, whiskerRight_fst, ← LightCondMod.map_map, hy, map_zero]
  · simp only [LightProfinite.lift_apply, fst_prodMk]
    rcases h w with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨h₁, by rw [h₂]⟩
    · exact .inr ⟨h₁, by rw [h₂]⟩

variable (R) in
/-- The universal null sequence: the section over `ℕ∪{∞}` of the null-sequence module whose terms
are the generators. -/
noncomputable def nullSeqSection : (nullSeq R).obj.obj (op liftedSequence.{u}) :=
  (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) (nullSeq R) (𝟙 _)).val

/-- The universal null sequence vanishes at infinity. -/
@[simp]
lemma map_inftyPoint_nullSeqSection :
    (nullSeq R).obj.map inftyPoint.op (nullSeqSection R) = 0 :=
  AddMonoidHom.mem_ker.mp (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) _ (𝟙 _)).property

/-- The image of the universal null sequence under a morphism out of the null-sequence module is the
section represented by the morphism. -/
lemma hom_app_nullSeqSection {M : LightCondMod R} (f : nullSeq R ⟶ M) :
    f.hom.app _ (nullSeqSection R) =
      (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M f).val := by
  have h := reducedLightFreeHomEquiv_postcomp_val R (Under.mk inftyPoint.{u}) (𝟙 _) f
  rw [Category.id_comp] at h
  exact h.symm

/-- Morphisms out of the null-sequence module are determined by the image of the universal null
sequence. -/
lemma nullSeq_hom_ext {M : LightCondMod R} {f g : nullSeq R ⟶ M}
    (h : f.hom.app _ (nullSeqSection R) = g.hom.app _ (nullSeqSection R)) : f = g := by
  rw [hom_app_nullSeqSection, hom_app_nullSeqSection] at h
  exact (reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M).injective (Subtype.ext h)

/-- Every section over `ℕ∪{∞}` that vanishes at infinity is the image of the universal null
sequence under a morphism out of the null-sequence module. -/
lemma exists_nullSeqSection_eq {M : LightCondMod R} (y : M.obj.obj (op liftedSequence.{u}))
    (hy : M.obj.map inftyPoint.op y = 0) :
    ∃ f : nullSeq R ⟶ M, f.hom.app _ (nullSeqSection R) = y := by
  let e := reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M
  exact ⟨e.symm ⟨y, AddMonoidHom.mem_ker.mpr hy⟩, by
    rw [hom_app_nullSeqSection, AddEquiv.apply_symm_apply]⟩

/-- For clopen subsets `Aₘ` of `S`, the family over `S` of null sequences in the null-sequence
module with terms the generators `eₘ` on `Aₘ`, and zero outside of `Aₘ`. -/
noncomputable def indicatorNullFamily (R : Type u) [CommRing R] (A : ℕ → Clopens S) :
    (nullSeq R).obj.obj (op (liftedSequence ⊗ S)) :=
  (nullSeq R).obj.map (sequenceIndicator A).op (nullSeqSection R)

/-- The family `indicatorNullFamily R A` is the restriction of the universal null sequence. -/
lemma indicatorNullFamily_def (A : ℕ → Clopens S) : indicatorNullFamily R A =
    (nullSeq R).obj.map (sequenceIndicator A).op (nullSeqSection R) := (rfl)

/-- The families `indicatorNullFamily R A` vanish at infinity. -/
@[simp]
lemma map_inftyPoint_indicatorNullFamily (A : ℕ → Clopens S) :
    (nullSeq R).obj.map (inftyPoint ▷ S).op (indicatorNullFamily R A) = 0 := by
  have h : inftyPoint ▷ S ≫ sequenceIndicator A = fst _ _ ≫ inftyPoint := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    induction p using prodMk_induction with | h m s
    simp
  rw [indicatorNullFamily, LightCondMod.map_map, h, ← LightCondMod.map_map,
    map_inftyPoint_nullSeqSection, map_zero]

/-- Restriction of the parameter in the families `indicatorNullFamily R A`. -/
lemma map_indicatorNullFamily (f : T ⟶ S) (A : ℕ → Clopens S) :
    (nullSeq R).obj.map (liftedSequence ◁ f).op (indicatorNullFamily R A) =
      indicatorNullFamily R fun m ↦ ⟨f ⁻¹' A m, (A m).isClopen.preimage f.hom.hom.continuous⟩ := by
  rw [indicatorNullFamily, LightCondMod.map_map, whiskerLeft_comp_sequenceIndicator,
    indicatorNullFamily]

/-- The family of null sequences of the empty sets is zero. -/
lemma indicatorNullFamily_eq_zero {A : ℕ → Clopens S} (hA : ∀ m s, s ∉ A m) :
    indicatorNullFamily R A = 0 := by
  have h := map_eq_map_add_map_of_sequence (map_inftyPoint_nullSeqSection (R := R))
    (sequenceIndicator A) (sequenceIndicator A) (sequenceIndicator A) fun p ↦ by
      induction p using prodMk_induction with | h m s
      induction m using liftedSequence_cases with
      | hpoint m => simp [hA m s]
      | hinfty => simp
  exact left_eq_add.1 h

/-- The families of null sequences `indicatorNullFamily R A` are additive in `A`. -/
lemma indicatorNullFamily_eq_add {A B C : ℕ → Clopens S}
    (h : ∀ m s, s ∈ A m ↔ (s ∈ B m ∧ s ∉ C m) ∨ (s ∉ B m ∧ s ∈ C m))
    (h' : ∀ m s, s ∈ B m → s ∉ C m) :
    indicatorNullFamily R A = indicatorNullFamily R B + indicatorNullFamily R C := by
  refine map_eq_map_add_map_of_sequence (map_inftyPoint_nullSeqSection (R := R)) _ _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h m s
  induction m using liftedSequence_cases with
  | hpoint m =>
    have _h₁ := h m s
    have _h₂ := h' m s
    by_cases hB : s ∈ B m <;> by_cases hC : s ∈ C m <;> simp_all
  | hinfty => simp

/-- The clopen subset of the points of `A` with label `i`. -/
private def labelled {J : Type*} (A : Clopens S) (ℓ : LocallyConstant S J) (i : J) : Clopens S :=
  A ⊓ ⟨ℓ ⁻¹' {i}, ℓ.isLocallyConstant.isClopen_fiber i⟩

private lemma mem_labelled {J : Type*} {A : Clopens S} {ℓ : LocallyConstant S J} {i : J} {s : S} :
    s ∈ labelled A ℓ i ↔ s ∈ A ∧ ℓ s = i := Iff.rfl

/-- A family of null sequences is the sum of its restrictions to the parts of a finite clopen
partition. -/
private lemma indicatorNullFamily_eq_sum {J : Type*} (ℓ : ℕ → LocallyConstant S J) (I : Finset J)
    (A : ℕ → Clopens S) (hA : ∀ m, ∀ s ∈ A m, ℓ m s ∈ I) :
    indicatorNullFamily R A =
      ∑ i ∈ I, indicatorNullFamily R fun m ↦ labelled (A m) (ℓ m) i := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty => simpa using indicatorNullFamily_eq_zero fun m s hs ↦ by simpa using hA m s hs
  | insert i I hi ih =>
    let C (m : ℕ) : Clopens S := A m ⊓ (labelled (A m) (ℓ m) i)ᶜ
    have hC (m : ℕ) (s : S) : s ∈ C m ↔ s ∈ A m ∧ ¬ (s ∈ A m ∧ ℓ m s = i) := Iff.rfl
    have h₁ : indicatorNullFamily R A =
        indicatorNullFamily R (fun m ↦ labelled (A m) (ℓ m) i) + indicatorNullFamily R C := by
      refine indicatorNullFamily_eq_add (fun m s ↦ ?_) fun m s hs hs' ↦ ?_
      · rw [hC, mem_labelled]
        grind
      · rw [hC] at hs'
        exact hs'.2 (mem_labelled.1 hs)
    rw [Finset.sum_insert hi, h₁, ih C fun m s hs ↦ ?_]
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ congrArg _ (funext fun m ↦ SetLike.ext fun s ↦ ?_)
      have hij : j ≠ i := fun h ↦ hi (h ▸ hj)
      rw [mem_labelled, mem_labelled, hC]
      grind
    · rw [hC] at hs
      have := hA m s hs.1
      grind

/-- The clopen fibre of a locally constant function. -/
def fibreClopens {J : Type*} (ℓ : LocallyConstant S J) (i : J) : Clopens S :=
  ⟨ℓ ⁻¹' {i}, ℓ.isLocallyConstant.isClopen_fiber i⟩

@[simp]
lemma mem_fibreClopens {J : Type*} {ℓ : LocallyConstant S J} {i : J} {s : S} :
    s ∈ fibreClopens ℓ i ↔ ℓ s = i := Iff.rfl

/-- **Linear combinations of families of generators do not depend on the labelling.** Let `ℓ` and
`ℓ'` be sequences of locally constant labellings of `S` with labels in finite sets `I` and `I'`, and
let `r` and `r'` be coefficients on the labels such that `r (ℓₘ s) = r' (ℓ'ₘ s)` for all `m` and
`s`. Then the families `∑ᵢ r i • 1_{ℓₘ = i} eₘ` and `∑ᵢ r' i • 1_{ℓ'ₘ = i} eₘ` agree. -/
lemma sum_smul_indicatorNullFamily_eq {J J' : Type*} {ℓ : ℕ → LocallyConstant S J}
    {ℓ' : ℕ → LocallyConstant S J'} {I : Finset J} {I' : Finset J'}
    (hI : ∀ m s, ℓ m s ∈ I) (hI' : ∀ m s, ℓ' m s ∈ I') (r : J → R) (r' : J' → R)
    (h : ∀ m s, r (ℓ m s) = r' (ℓ' m s)) :
    ∑ i ∈ I, r i • indicatorNullFamily R (fun m ↦ fibreClopens (ℓ m) i) =
      ∑ i ∈ I', r' i • indicatorNullFamily R (fun m ↦ fibreClopens (ℓ' m) i) := by
  simp_rw [fun i ↦ indicatorNullFamily_eq_sum (R := R) ℓ' I' (fun m ↦ fibreClopens (ℓ m) i)
      fun m s _ ↦ hI' m s,
    fun i ↦ indicatorNullFamily_eq_sum (R := R) ℓ I (fun m ↦ fibreClopens (ℓ' m) i)
      fun m s _ ↦ hI m s, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : (fun m ↦ labelled (fibreClopens (ℓ m) i) (ℓ' m) j) =
      fun m ↦ labelled (fibreClopens (ℓ' m) j) (ℓ m) i :=
    funext fun m ↦ SetLike.ext fun s ↦ and_comm
  rw [hs]
  by_cases hij : ∃ m s, ℓ m s = i ∧ ℓ' m s = j
  · obtain ⟨m, s, rfl, rfl⟩ := hij
    rw [h]
  · rw [indicatorNullFamily_eq_zero fun m s hm ↦ hij ⟨m, s, (mem_labelled.1 hm).2,
      mem_fibreClopens.1 (mem_labelled.1 hm).1⟩, smul_zero, smul_zero]

end Module

end TauCeti
