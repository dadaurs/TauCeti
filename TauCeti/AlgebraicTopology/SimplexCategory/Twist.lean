/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# The functor `⦋n⦌ ↦ ⦋n⦌ᵒᵖ ⋆ ⦋n⦌`

The functor `SimplexCategory.twist` sends `⦋n⦌` to the ordinal sum `⦋n⦌ᵒᵖ ⋆ ⦋n⦌ = ⦋2 n + 1⦌`.
Composition with it sends a simplicial set to its twisted arrow simplicial set. A vertex `i` of
`⦋n⦌` has two images, the vertex `twistLeft i` in the first factor and the vertex `twistRight i` in
the second. Their order is `twistLeft n < ⋯ < twistLeft 0 < twistRight 0 < ⋯ < twistRight n`.

## Main definitions

* `SimplexCategory.twist`: the functor.
* `SimplexCategory.twistLeft`, `SimplexCategory.twistRight`: the two images of a vertex.
* `SimplexCategory.twistInl`, `SimplexCategory.twistInr`: the inclusions of the two factors.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

/-- The image of the vertex `i` of `⦋n⦌` in the first factor of `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`. -/
@[expose]
def twistLeft {n : ℕ} (i : Fin (n + 1)) : Fin (2 * n + 1 + 1) := ⟨n - i, by omega⟩

/-- The image of the vertex `i` of `⦋n⦌` in the second factor of `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`. -/
@[expose]
def twistRight {n : ℕ} (i : Fin (n + 1)) : Fin (2 * n + 1 + 1) := ⟨n + 1 + i, by omega⟩

section

variable {n : ℕ}

lemma eq_twistLeft_or_eq_twistRight (k : Fin (2 * n + 1 + 1)) :
    (∃ i, k = twistLeft i) ∨ ∃ i, k = twistRight i := by
  by_cases h : (k : ℕ) ≤ n
  · exact .inl ⟨⟨n - k, by omega⟩, Fin.ext (by simp only [twistLeft]; omega)⟩
  · exact .inr ⟨⟨k - n - 1, by omega⟩, Fin.ext (by simp only [twistRight]; omega)⟩

@[simp]
lemma twistLeft_le_twistLeft_iff {i j : Fin (n + 1)} : twistLeft i ≤ twistLeft j ↔ j ≤ i := by
  simp only [twistLeft, Fin.le_def]
  omega

@[simp]
lemma twistRight_le_twistRight_iff {i j : Fin (n + 1)} : twistRight i ≤ twistRight j ↔ i ≤ j := by
  simp only [twistRight, Fin.le_def]
  omega

lemma twistLeft_lt_twistRight (i j : Fin (n + 1)) : twistLeft i < twistRight j := by
  simp only [twistLeft, twistRight, Fin.lt_def]
  omega

@[simp]
lemma twistLeft_last : twistLeft (Fin.last n) = 0 := by
  simp [twistLeft]

lemma twistLeft_injective : Function.Injective (twistLeft (n := n)) := fun _ _ h ↦
  le_antisymm (twistLeft_le_twistLeft_iff.1 h.ge) (twistLeft_le_twistLeft_iff.1 h.le)

lemma twistRight_injective : Function.Injective (twistRight (n := n)) := fun _ _ h ↦
  le_antisymm (twistRight_le_twistRight_iff.1 h.le) (twistRight_le_twistRight_iff.1 h.ge)

@[simp]
lemma twistLeft_inj {i j : Fin (n + 1)} : twistLeft i = twistLeft j ↔ i = j :=
  twistLeft_injective.eq_iff

@[simp]
lemma twistRight_inj {i j : Fin (n + 1)} : twistRight i = twistRight j ↔ i = j :=
  twistRight_injective.eq_iff

@[simp]
lemma twistLeft_ne_twistRight (i j : Fin (n + 1)) : twistLeft i ≠ twistRight j :=
  (twistLeft_lt_twistRight i j).ne

@[simp]
lemma twistRight_ne_twistLeft (i j : Fin (n + 1)) : twistRight i ≠ twistLeft j :=
  (twistLeft_lt_twistRight j i).ne'

end

/-- The action of `twist` on vertices. -/
def twistFun {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (k : Fin (2 * n + 1 + 1)) :
    Fin (2 * m + 1 + 1) :=
  if (k : ℕ) ≤ n then twistLeft (f ⟨n - k, by omega⟩) else twistRight (f ⟨k - n - 1, by omega⟩)

@[simp]
lemma twistFun_twistLeft {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (i : Fin (n + 1)) :
    twistFun f (twistLeft i) = twistLeft (f i) := by
  rw [twistFun, ite_eq_left (by simp [twistLeft])]
  congr 2
  exact Fin.ext (by simp only [twistLeft]; omega)

@[simp]
lemma twistFun_twistRight {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (i : Fin (n + 1)) :
    twistFun f (twistRight i) = twistRight (f i) := by
  rw [twistFun, ite_eq_right (by simp only [twistRight]; omega)]
  congr 2
  exact Fin.ext (by simp only [twistRight]; omega)

/-- The functor `⦋n⦌ ↦ ⦋n⦌ᵒᵖ ⋆ ⦋n⦌ = ⦋2 n + 1⦌`. -/
@[expose]
def twist : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋2 * n.len + 1⦌
  map {n m} f := Hom.mk ⟨twistFun f.toOrderHom, fun k l hkl ↦ by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_twistLeft_or_eq_twistRight k <;>
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight l
    · simpa using f.toOrderHom.monotone (twistLeft_le_twistLeft_iff.1 hkl)
    · simpa using (twistLeft_lt_twistRight _ _).le
    · exact absurd hkl (twistLeft_lt_twistRight j i).not_ge
    · simpa using f.toOrderHom.monotone (twistRight_le_twistRight_iff.1 hkl)⟩
  map_id n := by
    ext k : 3
    change twistFun id k = k
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_twistLeft_or_eq_twistRight k <;> simp
  map_comp f g := by
    ext k : 3
    change twistFun (g.toOrderHom ∘ f.toOrderHom) k =
      twistFun g.toOrderHom (twistFun f.toOrderHom k)
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_twistLeft_or_eq_twistRight k <;> simp

/-- The functor `twist` on morphisms, with its source and target written as `⦋2 n + 1⦌`. -/
@[expose]
def twistMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : ⦋2 * n + 1⦌ ⟶ ⦋2 * m + 1⦌ := twist.map f

lemma twist_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) : twist.map f = twistMap f := (rfl)

lemma twistMap_comp {n m k : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋k⦌) :
    twistMap (f ≫ g) = twistMap f ≫ twistMap g :=
  twist.map_comp f g

@[simp]
lemma twistMap_twistLeft {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    (twistMap f).toOrderHom (twistLeft i) = twistLeft (f.toOrderHom i) :=
  twistFun_twistLeft _ _

@[simp]
lemma twistMap_twistRight {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    (twistMap f).toOrderHom (twistRight i) = twistRight (f.toOrderHom i) :=
  twistFun_twistRight _ _

lemma mono_twistMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Mono f] : Mono (twistMap f) := by
  have hf := mono_iff_injective.1 ‹Mono f›
  rw [mono_iff_injective]
  intro k l hkl
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_twistLeft_or_eq_twistRight k <;>
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight l
  · rw [twistMap_twistLeft, twistMap_twistLeft] at hkl
    exact congrArg twistLeft (hf (twistLeft_injective hkl))
  · rw [twistMap_twistLeft, twistMap_twistRight] at hkl
    exact absurd hkl (twistLeft_ne_twistRight _ _)
  · rw [twistMap_twistLeft, twistMap_twistRight] at hkl
    exact absurd hkl (twistRight_ne_twistLeft _ _)
  · rw [twistMap_twistRight, twistMap_twistRight] at hkl
    exact congrArg twistRight (hf (twistRight_injective hkl))

/-- The inclusion of the first factor in `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`. The source is `⦋n⦌`, and the vertex `i` is
sent to the vertex `i.rev` of the first factor. -/
def twistInl (n : ℕ) : ⦋n⦌ ⟶ ⦋2 * n + 1⦌ :=
  Hom.mk ⟨fun i ↦ twistLeft i.rev, fun _ _ hij ↦
    twistLeft_le_twistLeft_iff.2 (Fin.rev_le_rev.2 hij)⟩

/-- The inclusion of the second factor in `⦋n⦌ᵒᵖ ⋆ ⦋n⦌`. -/
def twistInr (n : ℕ) : ⦋n⦌ ⟶ ⦋2 * n + 1⦌ :=
  Hom.mk ⟨twistRight, fun _ _ hij ↦ twistRight_le_twistRight_iff.2 hij⟩

@[simp]
lemma twistInl_apply {n : ℕ} (i : Fin (n + 1)) :
    (twistInl n).toOrderHom i = twistLeft i.rev := (rfl)

@[simp]
lemma twistInr_apply {n : ℕ} (i : Fin (n + 1)) :
    (twistInr n).toOrderHom i = twistRight i := (rfl)

instance (n : ℕ) : Mono (twistInl n) :=
  mono_iff_injective.2 fun _ _ h ↦ Fin.rev_injective (twistLeft_injective h)

instance (n : ℕ) : Mono (twistInr n) := mono_iff_injective.2 fun _ _ h ↦ twistRight_injective h

lemma twistInl_comp_twistMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    twistInl n ≫ twistMap f = rev.map f ≫ twistInl m := by
  ext i : 3
  change (twistMap f).toOrderHom (twistLeft i.rev) = twistLeft ((f.toOrderHom i.rev).rev.rev)
  rw [twistMap_twistLeft, Fin.rev_rev]

lemma twistInr_comp_twistMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    twistInr n ≫ twistMap f = f ≫ twistInr m := by
  ext i : 3
  exact twistMap_twistRight f i

/-- A monotone map whose values lie in the image of a monomorphism `g` factors through `g`. -/
lemma exists_comp_eq_of_mono {n m d : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) [Mono g] (x : ⦋d⦌ ⟶ ⦋m⦌)
    (h : ∀ k, ∃ j, g.toOrderHom j = x.toOrderHom k) : ∃ y : ⦋d⦌ ⟶ ⦋n⦌, y ≫ g = x := by
  have hg : StrictMono g.toOrderHom :=
    g.toOrderHom.monotone.strictMono_of_injective (mono_iff_injective.1 ‹_›)
  choose y hy using h
  refine ⟨Hom.mk ⟨y, fun i j hij ↦ ?_⟩, ?_⟩
  · rw [← hg.le_iff_le, hy, hy]
    exact x.toOrderHom.monotone hij
  · ext k : 3
    exact hy k

/-- A map to `⦋m⦌ᵒᵖ ⋆ ⦋m⦌` whose values only involve vertices in the image of a monomorphism `g`
factors through `twistMap g`. -/
lemma exists_comp_twistMap_eq {n m d : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) [Mono g] (x : ⦋d⦌ ⟶ ⦋2 * m + 1⦌)
    (h : ∀ k i, x.toOrderHom k = twistLeft i ∨ x.toOrderHom k = twistRight i →
      ∃ j, g.toOrderHom j = i) :
    ∃ y : ⦋d⦌ ⟶ ⦋2 * n + 1⦌, y ≫ twistMap g = x := by
  have := mono_twistMap g
  refine exists_comp_eq_of_mono (twistMap g) x fun k ↦ ?_
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ := eq_twistLeft_or_eq_twistRight (x.toOrderHom k)
  · obtain ⟨j, rfl⟩ := h k i (.inl hi)
    exact ⟨twistLeft j, (twistMap_twistLeft g j).trans hi.symm⟩
  · obtain ⟨j, rfl⟩ := h k i (.inr hi)
    exact ⟨twistRight j, (twistMap_twistRight g j).trans hi.symm⟩

end SimplexCategory
