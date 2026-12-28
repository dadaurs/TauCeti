/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.CategoryTheory.Cartesianization.Shape
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Finite
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder

/-!
# Limits over nonempty upper sets

A quasicategory with pullbacks admits limits over any finite poset with a greatest element.
In particular it admits limits over all nonempty upper sets in a finite grid, the pointwise
indexing shapes for cartesianization. The induction splits an upper set into two smaller upper
sets. Their nerves cover the whole nerve, since a chain is contained in the same piece as its
least element. The pushout of shapes therefore reduces the induction step to a pullback.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, Lemma 4.23 and Remark 5.22.
-/

public section

universe u

open CategoryTheory Limits Simplicial CategoryTheory.Cartesianization

namespace SSet.slice

variable {A B D K C : SSet.{u}} [Quasicategory C]

/-- Existence of limits is unchanged when restricting along a left anodyne map. -/
theorem exists_isLimit_iff_of_leftAnodyneExtensions {i : A ⟶ K} (hi : leftAnodyneExtensions i)
    (p : K ⟶ C) : (∃ c, IsLimit (i ≫ p) c) ↔ ∃ c, IsLimit p c := by
  have h := rlp_map_of_leftAnodyneExtensions p hi
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨d, rfl⟩ := exists_app_eq_of_rlp h c
    exact ⟨d, (isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms h d).1
      ((isLimit_iff _).1 hc))⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, (isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms h c).2
      ((isLimit_iff _).1 hc))⟩

variable (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsLimit q c)

include hpull in
/-- A diagram on a pushout along a monomorphism has a limit if the three restrictions have
limits and the target admits pullbacks. -/
theorem exists_isLimit_of_isPushout {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ K} {b : D ⟶ K}
    [Mono l] (sq : IsPushout t l r b) (p : K ⟶ C)
    (hB : ∃ c, IsLimit (r ≫ p) c) (hD : ∃ c, IsLimit (b ≫ p) c)
    (hA : ∃ c, IsLimit (l ≫ b ≫ p) c) : ∃ c, IsLimit p c := by
  rw [exists_isLimit_iff_exists_isColimit_op] at hB hD hA ⊢
  obtain ⟨cB, hcB⟩ := hB
  obtain ⟨cD, hcD⟩ := hD
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨F, h₁, h₂, h₃⟩ := coslice.ComparisonSpan.exists_of_isColimit
    (opFunctor.{u}.map_isPushout sq) (opFunctor.{u}.map p) cB cD hcA
  have : Mono (opFunctor.{u}.map l) := Functor.map_mono opFunctor.{u} _
  refine (F.exists_isColimit_iff (h₁ ▸ hcB) (h₂ ▸ hcD) (h₃ ▸ hcA)).2 ?_
  let e := horn.opIsoLast.{u} 2
  let q := opFunctor.{u}.preimage (e.hom ≫ F.pointSpan)
  have h := (exists_isLimit_iff_exists_isColimit_op q).1 (hpull q)
  have hq : opFunctor.{u}.map q = e.hom ≫ F.pointSpan := Functor.map_preimage _ _
  rw [hq] at h
  exact (coslice.exists_isColimit_iff_of_isIso (p := F.pointSpan) (q := e.hom ≫ F.pointSpan)
    e.hom (𝟙 C.op) (by simp)).1 h

variable {P : Type u} [PartialOrder P] [OrderTop P]

private def upperNerve (U : Shape P) : (nerve P).Subcomplex :=
  Subcomplex.range (nerveMap (OrderEmbedding.subtype (· ∈ U.val)).monotone.functor)

private lemma mem_upperNerve_iff (U : Shape P) {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (upperNerve U).obj _ ↔ s.obj 0 ∈ U.val := by
  change s ∈ Set.range ((nerveMap (OrderEmbedding.subtype (· ∈ U.val)).monotone.functor).app _)
    ↔ _
  rw [nerve.mem_range_nerveMap_app_iff]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h 0
    exact hx ▸ x.property
  · exact fun h i ↦ ⟨⟨s.obj i, U.val.upper (s.map (homOfLE (Fin.zero_le i))).le h⟩, rfl⟩

private lemma upperNerve_bicartSq (U V : Shape P) :
    Subcomplex.BicartSq (upperNerve (U ⊔ V)) (upperNerve U) (upperNerve V)
      (upperNerve (U ⊓ V)) := by
  constructor <;> ext ⟨⟨n⟩⟩ s
  · change (s ∈ (upperNerve U).obj _ ∨ s ∈ (upperNerve V).obj _) ↔ _
    rw [mem_upperNerve_iff, mem_upperNerve_iff, mem_upperNerve_iff]
    rfl
  · change (s ∈ (upperNerve U).obj _ ∧ s ∈ (upperNerve V).obj _) ↔ _
    rw [mem_upperNerve_iff, mem_upperNerve_iff, mem_upperNerve_iff]
    rfl

include hpull in
private theorem exists_isLimit_upperNerve [Finite P] (U : Shape P)
    (p : (upperNerve U : SSet) ⟶ C) : ∃ c, IsLimit p c := by
  induction U using Shape.induction with
  | pr x =>
    let i := nerveMap (OrderEmbedding.subtype (· ∈ (Shape.principal P x).val)).monotone.functor
    have : Mono i := nerve.mono_nerveMap_orderEmbedding _
    change (Subcomplex.range i : SSet) ⟶ C at p
    have : IsIso (Subcomplex.toRange i) := inferInstance
    let y : {z : P // z ∈ (Shape.principal P x).val} := ⟨x, le_rfl⟩
    have hy := (nerve.isInitialVertex_iff y).2
      ⟨.ofUniqueHom (fun z ↦ homOfLE z.property) (fun _ _ ↦ Subsingleton.elim _ _)⟩
    refine (exists_isLimit_iff_of_isIso (p := p) (q := Subcomplex.toRange i ≫ p)
      (Subcomplex.toRange i) (𝟙 C) (by rw [Category.comp_id])).1 ?_
    exact (exists_isLimit_iff_of_leftAnodyneExtensions hy.leftAnodyneExtensions_const _).1
      (exists_isLimit_stdSimplex _)
  | step U V hU hV hUV =>
    exact exists_isLimit_of_isPushout hpull (Subcomplex.BicartSq.isPushout
      (upperNerve_bicartSq U V)) p (hU _) (hV _) (hUV _)

include hpull in
/-- Limits indexed by a finite poset with a greatest element exist in any quasicategory
admitting pullbacks. No terminal object of the target is required. -/
theorem exists_isLimit_nerve_of_orderTop [Finite P] (p : nerve P ⟶ C) :
    ∃ c, IsLimit p c := by
  have ht : upperNerve (⊥ : Shape P) = ⊤ := by
    ext ⟨⟨n⟩⟩ s
    rw [mem_upperNerve_iff]
    exact iff_of_true trivial trivial
  have : IsIso (upperNerve (⊥ : Shape P)).ι := (Subfunctor.eq_top_iff_isIso _).1 ht
  exact (exists_isLimit_iff_of_isIso (p := p) (q := (upperNerve ⊥).ι ≫ p)
    (upperNerve ⊥).ι (𝟙 C) (by simp)).1 (exists_isLimit_upperNerve hpull _ _)

end SSet.slice
