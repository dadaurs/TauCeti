/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InsertClosed
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Domain

/-!
# The twisted arrow left fibration

If `A` is a quasicategory, then the map `twistedArrow A ⟶ Aᵒᵖ ⊗ A` is a left fibration
(`SSet.twistedArrow.leftFibration_proj`).

To extend a horn `Λ[m, i]` with `i < m`, one has to extend to `Δ[2 m + 1]` a map defined on the
subcomplex of the simplices which avoid both copies of some vertex `j ≠ i`, or lie in one of the two
factors. This inclusion is inner anodyne: first one adds the face opposite to the second copy of
`m`, by joining the first copy of `i`, then the remaining simplices, by joining the second copy of
`i`.

## References

* J. Lurie, *Higher Algebra*, Proposition 5.2.1.3.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 5.6.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplexCategory

namespace SSet.twistedArrow

variable {m : ℕ} {i : Fin (m + 1)}

private lemma face_le_domain_horn_iff {I : Finset (Fin (2 * m + 1 + 1))} (hI : I.Nonempty) :
    stdSimplex.face.{u} I ≤ domain Λ[m, i] True ↔
      (∃ j ≠ i, twistLeft j ∉ I ∧ twistRight j ∉ I) ∨ (∀ k ∈ I, ∃ j, k = twistLeft j) ∨
        ∀ k ∈ I, ∃ j, k = twistRight j := by
  classical
  rw [face_le_domain_iff hI, true_and]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨J, hJ, hJ'⟩
    obtain rfl | hJ₀ := J.eq_empty_or_nonempty
    · obtain ⟨k, hk⟩ := hI
      obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight k
      · exact absurd (hJ' j (.inl hk)) (Finset.notMem_empty _)
      · exact absurd (hJ' j (.inr hk)) (Finset.notMem_empty _)
    obtain ⟨d, x, -, hx⟩ := stdSimplex.exists_strictMono J hJ₀
    have h := hJ (op ⦋d⦌) (a := stdSimplex.objEquiv.symm x) (by
      rw [stdSimplex.mem_face_iff]
      exact fun j ↦ (hx _).2 ⟨j, rfl⟩)
    rw [mem_horn_iff_notMem_range] at h
    obtain ⟨j, hj, hj'⟩ := h
    have hjJ : j ∉ J := fun h ↦ hj' ((hx j).1 h)
    exact ⟨j, hj, fun h ↦ hjJ (hJ' j (.inl h)), fun h ↦ hjJ (hJ' j (.inr h))⟩
  · rintro ⟨j, hj, hj₁, hj₂⟩
    refine ⟨{j}ᶜ, ?_, fun k hk ↦ ?_⟩
    · rintro ⟨⟨d⟩⟩ x hx
      rw [stdSimplex.mem_face_iff] at hx
      rw [mem_horn_iff_notMem_range]
      exact ⟨j, hj, fun ⟨t, ht⟩ ↦ by simpa [ht] using hx t⟩
    · rw [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact hk.elim hj₁ hj₂

/-- The inclusion of the domain of the map to be extended is inner anodyne. -/
private lemma innerAnodyneExtensions_domain_horn_ι (hi : i < Fin.last m) :
    innerAnodyneExtensions (domain (Λ[m, i] : (Δ[m] : SSet.{u}).Subcomplex) True).ι := by
  classical
  let B : (Δ[2 * m + 1] : SSet.{u}).Subcomplex := stdSimplex.face {twistRight (Fin.last m)}ᶜ
  have hB {I : Finset (Fin (2 * m + 1 + 1))} :
      stdSimplex.face I ≤ B ↔ twistRight (Fin.last m) ∉ I := by
    rw [stdSimplex.face_le_face_iff]
    exact Finset.subset_compl_singleton
  have h₀ {A : (Δ[2 * m + 1] : SSet.{u}).Subcomplex} {I : Finset (Fin (2 * m + 1 + 1))}
      (h : I.Nonempty → stdSimplex.face I ≤ A) : stdSimplex.face I ≤ A := by
    obtain rfl | hI := I.eq_empty_or_nonempty
    · simp
    · exact h hI
  -- First add the face opposite to the second copy of `m`.
  have h₁ : innerAnodyneExtensions
      (Subcomplex.homOfLE (inf_le_right : domain Λ[m, i] True ⊓ B ≤ B)) := by
    refine innerAnodyneExtensions_homOfLE_of_insert (twistLeft i) _ ?_ ?_ ?_ ?_
    · intro I hI hI'
      refine h₀ fun hI₀ ↦ le_inf ((face_le_domain_horn_iff hI₀).2 (.inr (.inl fun k hk ↦ ?_))) hI'
      obtain h | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight k
      · exact h
      · exact absurd (hI _ hk) (twistLeft_lt_twistRight _ _).not_ge
    · intro I hI hI'
      refine h₀ fun hI₀ ↦ le_inf ((face_le_domain_horn_iff hI₀).2
        (.inl ⟨Fin.last m, hi.ne', fun h ↦ ?_, hB.1 hI'⟩)) hI'
      exact (twistLeft_le_twistLeft_iff.1 (hI _ h)).not_gt hi
    · intro I hI₀ hI
      obtain ⟨hI, hI'⟩ := le_inf_iff.1 hI
      have hI'' : twistRight (Fin.last m) ∉ insert (twistLeft i) I := by
        simpa using hB.1 hI'
      refine le_inf ((face_le_domain_horn_iff (Finset.insert_nonempty _ _)).2 ?_) (hB.2 hI'')
      obtain ⟨j, hj, hj₁, hj₂⟩ | h | h := (face_le_domain_horn_iff hI₀).1 hI
      · exact .inl ⟨j, hj, by simp [hj, hj₁], by simp [hj₂]⟩
      · exact .inr (.inl fun k hk ↦ (Finset.mem_insert.1 hk).elim (fun hk ↦ ⟨i, hk⟩) (h k))
      · refine .inl ⟨Fin.last m, hi.ne', fun h' ↦ ?_, hI''⟩
        obtain h' | h' := Finset.mem_insert.1 h'
        · exact hi.ne' (twistLeft_injective h')
        · obtain ⟨j, hj⟩ := h _ h'
          exact twistLeft_ne_twistRight _ _ hj
    · intro I _ hI
      exact hB.2 (by simpa using hB.1 hI)
  -- Then add the remaining simplices.
  have h₂ : innerAnodyneExtensions (Subcomplex.homOfLE (le_top : domain Λ[m, i] True ⊔ B ≤ ⊤)) := by
    refine innerAnodyneExtensions_homOfLE_of_insert (twistRight i) _ ?_ ?_ ?_ fun _ _ _ ↦ le_top
    · intro I hI _
      refine (hB.2 fun h ↦ ?_).trans le_sup_right
      exact (twistRight_le_twistRight_iff.1 (hI _ h)).not_gt hi
    · intro I hI _
      refine h₀ fun hI₀ ↦ le_trans ((face_le_domain_horn_iff hI₀).2 (.inr (.inr fun k hk ↦ ?_)))
        le_sup_left
      obtain ⟨j, rfl⟩ | h := eq_twistLeft_or_eq_twistRight k
      · exact absurd (hI _ hk) (twistLeft_lt_twistRight _ _).not_ge
      · exact h
    · intro I hI₀ hI
      have hB' (h : twistRight (Fin.last m) ∉ I) :
          stdSimplex.face (insert (twistRight i) I) ≤ domain Λ[m, i] True ⊔ B :=
        (hB.2 (by simp [h, hi.ne'])).trans le_sup_right
      obtain hI | hI := (stdSimplex.face_le_sup_iff hI₀).1 hI
      swap
      · exact hB' (hB.1 hI)
      obtain ⟨j, hj, hj₁, hj₂⟩ | h | h := (face_le_domain_horn_iff hI₀).1 hI
      · exact le_trans ((face_le_domain_horn_iff (Finset.insert_nonempty _ _)).2
          (.inl ⟨j, hj, by simp [hj₁], by simp [hj, hj₂]⟩)) le_sup_left
      · refine hB' fun h' ↦ ?_
        obtain ⟨j, hj⟩ := h _ h'
        exact twistRight_ne_twistLeft _ _ hj
      · exact le_trans ((face_le_domain_horn_iff (Finset.insert_nonempty _ _)).2
          (.inr (.inr fun k hk ↦ (Finset.mem_insert.1 hk).elim (fun hk ↦ ⟨i, hk⟩) (h k))))
          le_sup_left
  have hsq : Subcomplex.BicartSq (domain Λ[m, i] True ⊓ B) (domain Λ[m, i] True) B
      (domain Λ[m, i] True ⊔ B) :=
    ⟨rfl, rfl⟩
  have h₃ := innerAnodyneExtensions.comp_mem _ _
    (innerAnodyneExtensions.of_isPushout hsq.isPushout h₁) h₂
  have h₄ := innerAnodyneExtensions.comp_mem _ (⊤ : (Δ[2 * m + 1] : SSet.{u}).Subcomplex).ι h₃
    (.of_isIso _)
  exact h₄

/-- The twisted arrow simplicial set of a quasicategory `A` is a left fibration over `Aᵒᵖ ⊗ A`. -/
instance leftFibration_proj (A : SSet.{u}) [Quasicategory A] : LeftFibration (proj A) := by
  rw [leftFibration_iff_hasLiftingProperty]
  refine fun m i hi ↦ ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨φ, -, -, hφ⟩ := exists_domain_map True a (b ≫ fst _ _) (b ≫ snd _ _)
    (by simpa using sq.w =≫ fst _ _) fun _ ↦ by simpa using sq.w =≫ snd _ _
  have : HasLiftingProperty (domain Λ[m, i] True).ι (terminal.from A) :=
    innerAnodyneExtensions_domain_horn_ι hi _ (mem_innerFibrations _)
  have sq' : CommSq φ (domain Λ[m, i] True).ι (terminal.from A) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  obtain ⟨h₁, h₂, h₃⟩ := hφ sq'.lift sq'.fac_left
  refine ⟨⟨ofMap sq'.lift, h₁, ?_⟩⟩
  ext1
  · simpa using h₂
  · simpa using h₃ trivial

end SSet.twistedArrow
