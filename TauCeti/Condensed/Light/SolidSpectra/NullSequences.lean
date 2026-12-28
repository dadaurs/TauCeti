/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Preadditive
public import TauCeti.Condensed.Light.SolidSpectra.Basic
public import TauCeti.Topology.Category.LightProfinite.SequenceHalves
import TauCeti.AlgebraicTopology.Quasicategory.Stable.ConePreservation
import TauCeti.AlgebraicTopology.Quasicategory.Stable.SplitSquare
import TauCeti.Condensed.Light.ClosedCovers

/-!
# Solidity and null sequences

Let `C = ℕ ∪ {∞}` be the convergent sequence with its shift `σ : n ↦ n + 1`, let `M` be a hypersheaf
on light profinite sets with values in a stable quasicategory, and let `T` be a light profinite set.
The object `Null(M)(T)` of *null sequences* is the fibre of the restriction `M(C × T) ⟶ M(T)` to the
limit point. Since `σ` fixes the limit point, it induces an endomorphism `σ*` of `Null(M)(T)`. We
show that `M` is solid, that is, takes solid squares to pullback squares, if and only if the
endomorphism `1 - σ*` of `Null(M)(T)` is invertible for every light profinite set `T`
(`LightProfinite.preservesCones_solidCones_iff_isIso`). For a light condensed spectrum this is the
usual definition of solidity (`LightProfinite.condensedSpectra.isSolid_iff_isIso`).

The object `Null(M)(T)` and its endomorphism are formed in the homotopy category of the quasicategory
of coefficients. The former is unique up to isomorphism, and the latter is unique since the inclusion
of null sequences into convergent sequences is a split monomorphism.

For the proof, let `B = M(C × T)` and `A = M(T)`. By descent for the even and the odd terms of a
sequence, `B` is the fibre product `B ×_A B`. The solid square over `T` is taken to a square with
edges `A ⟶ B` and `B ⟶ B`, to which the criterion
`SSet.HomotopyCategory.isPullbackSquare_iff_isIso_id_sub` applies.

## Main definitions

* `LightProfinite.nullSequences M T`: the object `Null(M)(T)`.
* `LightProfinite.nullSequencesShift M T`: the endomorphism `σ*`.

## Main results

* `LightProfinite.preservesCones_solidCones_iff_isIso`, `LightProfinite.condensedSpectra.isSolid_iff_isIso`:
  solidity in terms of null sequences.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 5 and 6.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet
  TauCeti

namespace LightProfinite

variable {C : SSet.{u + 1}} (M : nerve LightProfinite.{u}ᵒᵖ ⟶ C)
  (T : LightProfinite.{u})

open HomotopyCategory

private lemma map_op_comp {X Y Z : LightProfinite.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ofNerveMap M).map g.op ≫ (ofNerveMap M).map f.op = (ofNerveMap M).map (f ≫ g).op :=
  ((ofNerveMap M).map_comp _ _).symm

private lemma map_snd_comp_map_sequenceLimit :
    (ofNerveMap M).map (snd liftedSequence T).op ≫ (ofNerveMap M).map (sequenceLimit T).op =
      𝟙 _ := by
  rw [map_op_comp, sequenceLimit_snd]
  exact (ofNerveMap M).map_id _

variable [Quasicategory C] [C.IsStable]

private lemma exists_nullSequences : ∃ (N : C.HomotopyCategory)
    (ι : N ⟶ (ofNerveMap M).obj (op (liftedSequence ⊗ T))) (O : C.HomotopyCategory) (t : N ⟶ O)
      (z : O ⟶ (ofNerveMap M).obj (op T)), IsZero O ∧
        IsBicartesian ι t ((ofNerveMap M).map (sequenceLimit T).op) z := by
  have hO := (IsStable.isZeroVertex_zeroVertex C).isZero_mk
  obtain ⟨N, ι, t, h⟩ := IsBicartesian.exists_of_cospan
    ((ofNerveMap M).map (sequenceLimit T).op) (hO.to_ _)
  exact ⟨N, ι, _, t, _, hO, h⟩

/-- The object of **null sequences** in `M` over `T`: the fibre of the restriction of `M(C × T)` to
the limit point of the convergent sequence `C`. -/
noncomputable def nullSequences : C.HomotopyCategory :=
  (exists_nullSequences M T).choose

/-- The inclusion of null sequences into convergent sequences. -/
noncomputable def nullSequencesι :
    nullSequences M T ⟶ (ofNerveMap M).obj (op (liftedSequence ⊗ T)) :=
  (exists_nullSequences M T).choose_spec.choose

/-- Null sequences are the fibre of the restriction to the limit point. -/
lemma exists_isBicartesian_nullSequencesι : ∃ (O : C.HomotopyCategory) (t : nullSequences M T ⟶ O)
    (z : O ⟶ (ofNerveMap M).obj (op T)), IsZero O ∧
      IsBicartesian (nullSequencesι M T) t ((ofNerveMap M).map (sequenceLimit T).op) z :=
  (exists_nullSequences M T).choose_spec.choose_spec

/-- The restriction of a null sequence to the limit point is zero. -/
@[reassoc (attr := simp)]
lemma nullSequencesι_comp_map_sequenceLimit :
    nullSequencesι M T ≫ (ofNerveMap M).map (sequenceLimit T).op = 0 := by
  obtain ⟨O, t, z, hO, h⟩ := exists_isBicartesian_nullSequencesι M T
  rw [h.w, hO.eq_of_tgt t 0, zero_comp]

/-- The inclusion of null sequences into convergent sequences is a monomorphism of the homotopy
category. -/
instance : Mono (nullSequencesι M T) := by
  obtain ⟨O, t, z, hO, h⟩ := exists_isBicartesian_nullSequencesι M T
  exact h.mono_of_section hO (map_snd_comp_map_sequenceLimit M T)

private lemma exists_nullSequencesShift : ∃ ν : nullSequences M T ⟶ nullSequences M T,
    ν ≫ nullSequencesι M T =
      nullSequencesι M T ≫ (ofNerveMap M).map (natShift ▷ T).op := by
  obtain ⟨O, t, z, -, h⟩ := exists_isBicartesian_nullSequencesι M T
  obtain ⟨ν, hν, -⟩ := h.exists_lift
    (p := nullSequencesι M T ≫ (ofNerveMap M).map (natShift ▷ T).op) (q := 0) (by
      rw [Category.assoc, map_op_comp, sequenceLimit_whiskerRight T natShift_apply_infty,
        nullSequencesι_comp_map_sequenceLimit, zero_comp])
  exact ⟨ν, hν⟩

/-- The endomorphism `σ*` of the object of null sequences induced by the shift `n ↦ n + 1`. -/
noncomputable def nullSequencesShift : nullSequences M T ⟶ nullSequences M T :=
  (exists_nullSequencesShift M T).choose

@[reassoc (attr := simp)]
lemma nullSequencesShift_ι : nullSequencesShift M T ≫ nullSequencesι M T =
    nullSequencesι M T ≫ (ofNerveMap M).map (natShift ▷ T).op :=
  (exists_nullSequencesShift M T).choose_spec

variable {M}

/-- A hypersheaf takes a solid square over `T` to a pullback square if and only if `1 - σ*` is
invertible on null sequences over `T`. -/
private lemma isPullbackSquare_iff (hM : PreservesCones coverCones M) {T : LightProfinite.{u}}
    {D A B : LightProfinite.{u}} {f : D ⟶ A} {g : D ⟶ B} {p : A ⟶ T} {q : B ⟶ T}
    (h : IsSolidSquare f g p q) {τ : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ nerve LightProfinite.{u}ᵒᵖ}
    (hτ : square.HasEdges τ (nerve.edgeMk p.op) (nerve.edgeMk q.op) (nerve.edgeMk f.op)
      (nerve.edgeMk g.op)) :
    IsPullbackSquare (τ ≫ M) ↔ IsIso (𝟙 _ - nullSequencesShift M T) := by
  obtain ⟨w, d, a, b, hd, hd', ha, hb, hD⟩ := h
  -- The terms of the square are products of the convergent sequence with `T`.
  have key {X : LightProfinite.{u}} {x : X ⟶ liftedSequence.{u}} {y : X ⟶ T}
      (hx : IsPullback x y (toUnit _) (toUnit _)) : ∃ α : liftedSequence ⊗ T ≅ X,
        α.hom ≫ x = fst _ _ ∧ α.hom ≫ y = snd _ _ :=
    ⟨(isPullback_fst_snd _ _).isoIsPullback _ _ hx, IsPullback.isoIsPullback_hom_fst _ _ _ _,
      IsPullback.isoIsPullback_hom_snd _ _ _ _⟩
  obtain ⟨α, hα, hα'⟩ := key ha
  obtain ⟨β, hβ, hβ'⟩ := key hb
  obtain ⟨δ, hδ, hδ'⟩ := key hD
  have hf : δ.hom ≫ f = natHalf ▷ T ≫ α.hom := by
    refine ha.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ← hd, reassoc_of% hδ, hα, whiskerRight_fst]
    · rw [Category.assoc, Category.assoc, hδ', hα', whiskerRight_snd]
  have hg : δ.hom ≫ g = (natShift ≫ natHalf) ▷ T ≫ β.hom := by
    refine hb.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ← hd', reassoc_of% hδ, hβ, whiskerRight_fst]
    · rw [Category.assoc, Category.assoc, ← w, hδ', hβ', whiskerRight_snd]
  let i {X Y : LightProfinite.{u}} (e : X ≅ Y) :
      (ofNerveMap M).obj (op Y) ≅ (ofNerveMap M).obj (op X) := (ofNerveMap M).mapIso e.op
  obtain ⟨O, t, z, hO, hN⟩ := exists_isBicartesian_nullSequencesι M T
  have hh {k l : liftedSequence.{u} ⟶ liftedSequence.{u}} {m : liftedSequence.{u} ⟶ liftedSequence.{u}}
      (hk : k ≫ l = m) : (ofNerveMap M).map (l ▷ T).op ≫ (ofNerveMap M).map (k ▷ T).op =
        (ofNerveMap M).map (m ▷ T).op := by
    rw [map_op_comp, ← comp_whiskerRight, hk]
  have h₁ : (ofNerveMap M).map (𝟙 liftedSequence ▷ T).op = 𝟙 _ := by
    rw [id_whiskerRight]
    exact (ofNerveMap M).map_id _
  have : Mono (natDouble.{u} ▷ T) :=
    inferInstanceAs (Mono ((tensorRight T).map natDouble))
  have : Mono (natDoubleSucc.{u} ▷ T) :=
    inferInstanceAs (Mono ((tensorRight T).map natDoubleSucc))
  have hdesc := isBicartesian_of_isPullback hM (isPullback_natDouble_natDoubleSucc T) fun x ↦ by
    induction x using prodMk_induction with | h x t
    obtain ⟨y, hy⟩ | ⟨y, hy⟩ := mem_range_natDouble_or x
    · exact .inl ⟨prodMk y t, congrArg (prodMk · t) hy⟩
    · exact .inr ⟨prodMk y t, congrArg (prodMk · t) hy⟩
  exact isPullbackSquare_iff_isIso_id_sub (hτ.map M) (s := (ofNerveMap M).map (snd _ T).op)
    (f := (ofNerveMap M).map (natHalf ▷ T).op)
    (g := (ofNerveMap M).map ((natShift ≫ natHalf) ▷ T).op) (Iso.refl _) (i α) (i β) (i δ)
    ((map_op_comp M _ _).trans (by rw [hα']; exact (Category.id_comp _).symm))
    ((map_op_comp M _ _).trans (by rw [hβ']; exact (Category.id_comp _).symm))
    ((map_op_comp M _ _).trans (by rw [hf]; exact (map_op_comp M _ _).symm))
    ((map_op_comp M _ _).trans (by rw [hg]; exact (map_op_comp M _ _).symm))
    (map_snd_comp_map_sequenceLimit M T) ((hh natDouble_comp_natHalf).trans h₁)
    ((hh natDoubleSucc_comp_natHalf).trans h₁)
    ((hh natDouble_comp_natShift_comp_natHalf).trans h₁)
    (hh natDoubleSucc_comp_natShift_comp_natHalf) hdesc hN hO (nullSequencesShift_ι M T)

/-- **Solidity in terms of null sequences.** Let `M` be a hypersheaf on light profinite sets with
values in a stable quasicategory. Then `M` takes solid squares to pullback squares if and only if
the endomorphism `1 - σ*` of the object of null sequences in `M` over `T` is invertible for every
light profinite set `T`. -/
theorem preservesCones_solidCones_iff_isIso (hM : PreservesCones coverCones M) :
    PreservesCones solidCones M ↔
      ∀ T : LightProfinite.{u}, IsIso (𝟙 _ - nullSequencesShift M T) := by
  rw [preservesCones_solidCones_iff]
  refine ⟨fun h T ↦ ?_, fun h D A B T f g p q hs τ hτ ↦ (isPullbackSquare_iff hM hs hτ).2 (h T)⟩
  have hs := isSolidSquare_whiskerRight T
  obtain ⟨τ, hτ⟩ := nerve.exists_square_hasEdges (a := (snd liftedSequence T).op)
    (b := (snd liftedSequence T).op) (f := (natHalf ▷ T).op) (g := ((natShift ≫ natHalf) ▷ T).op)
    (congrArg Quiver.Hom.op hs.w)
  exact (isPullbackSquare_iff hM hs hτ).1 (h hs τ hτ)

/-- **A light condensed spectrum `M` is solid if and only if `1 - σ*` is invertible on null
sequences in `M`**, over every light profinite set `T`. -/
theorem condensedSpectra.isSolid_iff_isIso (M : (condensedSpectra.{u} : SSet) _⦋0⦌) :
    IsSolid M ↔ ∀ T : LightProfinite.{u},
      IsIso (𝟙 _ - nullSequencesShift (ihomObj₀Equiv _ _ M.val) T) :=
  (isSolid_iff M).trans
    (preservesCones_solidCones_iff_isIso ((conePreserving.mem_iff _).1 M.property))

end LightProfinite
