/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Domain
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

import TauCeti.AlgebraicTopology.Quasicategory.OuterHorn.InsertClosed
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InsertClosed

/-!
# Identities are initial in the twisted arrow simplicial set

Let `a` be a vertex of a quasicategory `A`. The part of `twistedArrow A` over `{a} × A` is a left
fibration over `A` whose vertices are the edges starting at `a`. We show that the identity of `a` is
an initial vertex of it, in the form of an extension property
(`SSet.twistedArrow.exists_ext_boundary`). In other words, `twistedArrow A` represents the functor
of maps in `A`.

A map `∂Δ[m] ⟶ twistedArrow A` over `{a} × A` is a map to `A` from the subcomplex of `Δ[2 m + 1]` of
the simplices which avoid both copies of some vertex, or lie in the first copy of `Δ[m]`. First one
extends it to the simplices which do not contain the second copy of `m`. This is an inner anodyne
extension: let `j` be the largest vertex whose second copy lies in a simplex, then the missing
simplices come in pairs which differ by the first copy of `j`. The remaining simplices are attached
by joining the first copy of `m`, which is the first vertex of `Δ[2 m + 1]`. This gives outer horns
whose initial edges are equivalences, because `0` is sent to the identity of `a`.

## References

* J. Lurie, *Higher Algebra*, Proposition 5.2.1.10.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 5.6.9.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite SimplexCategory

namespace SSet.twistedArrow

variable {m : ℕ}

private lemma face_le_domain_boundary_iff {I : Finset (Fin (2 * m + 1 + 1))} (hI : I.Nonempty) :
    stdSimplex.face.{u} I ≤ domain ∂Δ[m] False ↔
      (∃ j, twistLeft j ∉ I ∧ twistRight j ∉ I) ∨ ∀ k ∈ I, ∃ j, k = twistLeft j := by
  classical
  rw [face_le_domain_iff hI, false_and, or_false]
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
    rw [mem_boundary_iff_notMem_range] at h
    obtain ⟨j, hj'⟩ := h
    have hjJ : j ∉ J := fun h ↦ hj' ((hx j).1 h)
    exact ⟨j, fun h ↦ hjJ (hJ' j (.inl h)), fun h ↦ hjJ (hJ' j (.inr h))⟩
  · rintro ⟨j, hj₁, hj₂⟩
    refine ⟨{j}ᶜ, ?_, fun k hk ↦ ?_⟩
    · rintro ⟨⟨d⟩⟩ x hx
      rw [stdSimplex.mem_face_iff] at hx
      rw [mem_boundary_iff_notMem_range]
      exact ⟨j, fun ⟨t, ht⟩ ↦ by simpa [ht] using hx t⟩
    · rw [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl
      exact hk.elim hj₁ hj₂

open scoped Classical in
/-- The face of `Δ[2 m + 1]` on the first copy of `Δ[m]` and the second copies of the vertices
`j < c`. -/
private noncomputable def face (m c : ℕ) : (Δ[2 * m + 1] : SSet.{u}).Subcomplex :=
  stdSimplex.face (Finset.univ.filter fun k ↦ ∀ j : Fin (m + 1), k = twistRight j → (j : ℕ) < c)

private lemma face_le_face_iff {c : ℕ} {I : Finset (Fin (2 * m + 1 + 1))} :
    stdSimplex.face.{u} I ≤ face m c ↔ ∀ j, twistRight j ∈ I → (j : ℕ) < c := by
  classical
  rw [face, stdSimplex.face_le_face_iff]
  constructor
  · intro h j hj
    exact (Finset.mem_filter.1 (h hj)).2 j rfl
  · intro h k hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rintro j rfl
    exact h j hk

private lemma innerAnodyneExtensions_step {c : ℕ} (hc : c < m) :
    innerAnodyneExtensions (Subcomplex.homOfLE (sup_le_sup_left (by
      rw [face, face, stdSimplex.face_le_face_iff]
      exact fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj ↦
        ((Finset.mem_filter.1 hk).2 j hj).trans c.lt_succ_self⟩) _ :
      domain.{u} ∂Δ[m] False ⊔ face m c ≤ domain ∂Δ[m] False ⊔ face m (c + 1))) := by
  classical
  let D : (Δ[2 * m + 1] : SSet.{u}).Subcomplex := domain ∂Δ[m] False ⊔ face m c
  let j₀ : Fin (m + 1) := ⟨c, by omega⟩
  have hle : face.{u} m c ≤ face m (c + 1) := by
    rw [face, face, stdSimplex.face_le_face_iff]
    exact fun k hk ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj ↦
      ((Finset.mem_filter.1 hk).2 j hj).trans c.lt_succ_self⟩
  have hD {I : Finset (Fin (2 * m + 1 + 1))} (hI : I.Nonempty)
      (hI' : stdSimplex.face.{u} I ≤ face m (c + 1)) :
      stdSimplex.face I ≤ D ⊓ face m (c + 1) ↔
        twistRight j₀ ∉ I ∨ ∃ j ≠ j₀, twistLeft j ∉ I ∧ twistRight j ∉ I := by
    rw [le_inf_iff, and_iff_left hI', stdSimplex.face_le_sup_iff hI, face_le_domain_boundary_iff hI,
      face_le_face_iff]
    rw [face_le_face_iff] at hI'
    constructor
    · rintro ((⟨j, hj₁, hj₂⟩ | h) | h)
      · by_cases hj : j = j₀
        · exact .inl (hj ▸ hj₂)
        · exact .inr ⟨j, hj, hj₁, hj₂⟩
      · refine .inl fun h' ↦ ?_
        obtain ⟨j, hj⟩ := h _ h'
        exact twistRight_ne_twistLeft _ _ hj
      · exact .inl fun h' ↦ (h _ h').ne rfl
    · rintro (h | ⟨j, -, hj⟩)
      · refine .inr fun j hj ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hI' j hj)) ?_
        rintro hj'
        exact h (by rwa [show j₀ = j from Fin.ext hj'.symm])
      · exact .inl (.inl ⟨j, hj⟩)
  have h₀ {B : (Δ[2 * m + 1] : SSet.{u}).Subcomplex} {I : Finset (Fin (2 * m + 1 + 1))}
      (h : I.Nonempty → stdSimplex.face I ≤ B) : stdSimplex.face I ≤ B := by
    obtain rfl | hI := I.eq_empty_or_nonempty
    · simp
    · exact h hI
  have hins {I : Finset (Fin (2 * m + 1 + 1))} (hI : stdSimplex.face.{u} I ≤ face m (c + 1)) :
      stdSimplex.face.{u} (insert (twistLeft j₀) I) ≤ face m (c + 1) := by
    rw [face_le_face_iff] at hI ⊢
    intro j hj
    exact hI j ((Finset.mem_insert.1 hj).resolve_left (twistRight_ne_twistLeft _ _))
  have h₁ : innerAnodyneExtensions
      (Subcomplex.homOfLE (inf_le_right : D ⊓ face m (c + 1) ≤ face m (c + 1))) := by
    refine innerAnodyneExtensions_homOfLE_of_insert (twistLeft j₀) _ ?_ ?_ ?_ fun I _ ↦ hins
    · intro I hI hI'
      refine h₀ fun hI₀ ↦ (hD hI₀ hI').2 (.inl fun h ↦ ?_)
      exact absurd (hI _ h) (twistLeft_lt_twistRight _ _).not_ge
    · intro I hI hI'
      refine h₀ fun hI₀ ↦ (hD hI₀ hI').2 (.inr ⟨Fin.last m, ?_, fun h ↦ ?_, fun h ↦ ?_⟩)
      · exact fun h ↦ hc.ne' (congrArg Fin.val h)
      · exact absurd (twistLeft_le_twistLeft_iff.1 (hI _ h)) (not_le.2 hc)
      · exact absurd (face_le_face_iff.1 hI' _ h) (by simpa using hc)
    · intro I hI₀ hI
      have hI' := (le_inf_iff.1 hI).2
      refine (hD (Finset.insert_nonempty _ _) (hins hI')).2 ?_
      obtain h | ⟨j, hj, hj₁, hj₂⟩ := (hD hI₀ hI').1 hI
      · exact .inl (by simp [h])
      · exact .inr ⟨j, hj, by simp [hj, hj₁], by simp [hj₂]⟩
  have hsq : Subcomplex.BicartSq (D ⊓ face m (c + 1)) D (face m (c + 1))
      (domain ∂Δ[m] False ⊔ face m (c + 1)) :=
    ⟨by rw [sup_assoc, sup_eq_right.2 hle], rfl⟩
  exact innerAnodyneExtensions.of_isPushout hsq.isPushout h₁

private lemma innerAnodyneExtensions_face (c : ℕ) (hc : c ≤ m) :
    innerAnodyneExtensions (Subcomplex.homOfLE
      (le_sup_left : domain.{u} ∂Δ[m] False ≤ domain ∂Δ[m] False ⊔ face m c)) := by
  induction c with
  | zero =>
    have h : domain.{u} ∂Δ[m] False ⊔ face m 0 ≤ domain ∂Δ[m] False := by
      refine sup_le le_rfl ?_
      rw [face]
      refine (face_le_domain_boundary_iff ⟨twistLeft 0, ?_⟩).2 (.inr fun k hk ↦ ?_)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j hj ↦
          absurd hj (twistLeft_ne_twistRight _ _)⟩
      · obtain h | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight k
        · exact h
        · exact absurd ((Finset.mem_filter.1 hk).2 j rfl) (Nat.not_lt_zero _)
    have : IsIso (Subcomplex.homOfLE
        (le_sup_left : domain.{u} ∂Δ[m] False ≤ domain ∂Δ[m] False ⊔ face m 0)) :=
      ⟨Subcomplex.homOfLE h, rfl, rfl⟩
    exact .of_isIso _
  | succ c ih =>
    exact innerAnodyneExtensions.comp_mem _ _ (ih (by omega)) (innerAnodyneExtensions_step hc)

private lemma face_le_domain_sup_face_iff {I : Finset (Fin (2 * m + 1 + 1))} (hI : I.Nonempty) :
    stdSimplex.face.{u} I ≤ domain ∂Δ[m] False ⊔ face m m ↔
      (∃ j, twistLeft j ∉ I ∧ twistRight j ∉ I) ∨ twistRight (Fin.last _) ∉ I := by
  rw [stdSimplex.face_le_sup_iff hI, face_le_domain_boundary_iff hI, face_le_face_iff]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · refine .inr fun h' ↦ ?_
      obtain ⟨j, hj⟩ := h _ h'
      exact twistRight_ne_twistLeft _ _ hj
    · exact .inr fun h' ↦ (h _ h').ne rfl
  · rintro (h | h)
    · exact .inl (.inl h)
    · refine .inr fun j hj ↦ Fin.val_lt_last ?_
      rintro rfl
      exact h hj

private lemma face_insert_zero_le {I : Finset (Fin (2 * m + 1 + 1))} (hI₀ : I.Nonempty)
    (hI : stdSimplex.face.{u} I ≤ domain ∂Δ[m] False ⊔ face m m) :
    stdSimplex.face.{u} (insert 0 I) ≤ domain ∂Δ[m] False ⊔ face m m := by
  rw [face_le_domain_sup_face_iff (Finset.insert_nonempty _ _)]
  have h0 (j) : twistRight j ≠ (0 : Fin (2 * m + 1 + 1)) := by
    rw [← twistLeft_last]
    exact twistRight_ne_twistLeft _ _
  by_cases h : twistRight (Fin.last _) ∈ I
  · obtain ⟨j, hj₁, hj₂⟩ | h' := (face_le_domain_sup_face_iff hI₀).1 hI
    · refine .inl ⟨j, ?_, by simp [hj₂, h0]⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨fun h' ↦ ?_, hj₁⟩
      rw [← twistLeft_last, twistLeft_inj] at h'
      exact hj₂ (h' ▸ h)
    · exact absurd h h'
  · exact .inr (by simp [h, h0])

/-- The inclusion in `Δ[2 m + 1]` of the subcomplex given by the boundary of `Δ[m]` and the first
copy of `Δ[m]` is left anodyne. -/
theorem leftAnodyneExtensions_domain_boundary_ι (m : ℕ) :
    leftAnodyneExtensions (domain.{u} ∂Δ[m] False).ι := by
  have h : leftAnodyneExtensions
      (Subcomplex.homOfLE (le_top : domain.{u} ∂Δ[m] False ⊔ face m m ≤ ⊤)) := by
    refine leftAnodyneExtensions_homOfLE_of_insert 0 _ (fun I hI _ ↦ ?_)
      (fun I ↦ face_insert_zero_le) fun _ _ _ ↦ le_top
    obtain rfl | hI₀ := I.eq_empty_or_nonempty
    · simp
    · refine (face_le_domain_sup_face_iff hI₀).2 (.inr fun h ↦ ?_)
      have h' := (hI _ h).trans (Fin.zero_le (twistLeft (Fin.last m)))
      exact absurd (twistLeft_lt_twistRight _ _) h'.not_gt
  have h' := leftAnodyneExtensions.comp_mem _ _
    (innerAnodyneExtensions_le_leftAnodyneExtensions _ (innerAnodyneExtensions_face.{u} m le_rfl)) h
  exact leftAnodyneExtensions.comp_mem _ (⊤ : (Δ[2 * m + 1] : SSet.{u}).Subcomplex).ι h'
    (MorphismProperty.of_isIso _ _)

/-- **Identities are initial in the twisted arrow simplicial set.** Let `a` be a vertex of a
quasicategory `A`. A map `s : ∂Δ[n + 1] ⟶ twistedArrow A` over `{a} × A` which sends the vertex `0`
to the identity of `a` extends to `Δ[n + 1]` over `{a} × A`. -/
theorem exists_ext_boundary {A : SSet.{u}} [Quasicategory A] (a : A _⦋0⦌) {n : ℕ}
    (s : (∂Δ[n + 1] : SSet.{u}) ⟶ twistedArrow A)
    (h₁ : s ≫ left A = const (opObjEquiv.symm a))
    (h₀ : objEquiv (s.app _ (boundary.vertex n 0)) = A.σ 0 a) :
    ∃ t : Δ[n + 1] ⟶ twistedArrow A, ∂Δ[n + 1].ι ≫ t = s ∧
      t ≫ left A = const (opObjEquiv.symm a) := by
  classical
  obtain ⟨φ, hφ₁, hφ₂, hφ⟩ := exists_domain_map False s (const (opObjEquiv.symm a)) (const a)
    (by rw [h₁, comp_const]) False.elim
  -- Extend to the simplices which do not contain the second copy of the last vertex.
  let D : (Δ[2 * (n + 1) + 1] : SSet.{u}).Subcomplex :=
    domain ∂Δ[n + 1] False ⊔ face (n + 1) (n + 1)
  have hi := innerAnodyneExtensions_face.{u} (n + 1) le_rfl
  have : HasLiftingProperty (Subcomplex.homOfLE
      (le_sup_left : domain.{u} ∂Δ[n + 1] False ≤ D)) (terminal.from A) :=
    hi _ (mem_innerFibrations _)
  have sq : CommSq φ (Subcomplex.homOfLE
      (le_sup_left : domain.{u} ∂Δ[n + 1] False ≤ D)) (terminal.from A) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  let ψ := sq.lift
  have hψ (d) (x : Δ[2 * (n + 1) + 1] _⦋d⦌) (hx : x ∈ (domain ∂Δ[n + 1] False).obj (op ⦋d⦌)) :
      ψ.app _ ⟨x, .inl hx⟩ = φ.app _ ⟨x, hx⟩ :=
    congr($(sq.fac_left).app _ ⟨x, hx⟩)
  have hD {I : Finset (Fin (2 * (n + 1) + 1 + 1))} (hI : I.Nonempty) : stdSimplex.face I ≤ D ↔
      (∃ j, twistLeft j ∉ I ∧ twistRight j ∉ I) ∨ twistRight (Fin.last _) ∉ I :=
    face_le_domain_sup_face_iff hI
  suffices h : ∃ c : Δ[2 * (n + 1) + 1] ⟶ A, D.ι ≫ c = ψ by
    obtain ⟨c, hc⟩ := h
    obtain ⟨h, h', -⟩ := hφ c (by
      have := Subcomplex.homOfLE (le_sup_left : domain.{u} ∂Δ[n + 1] False ≤ D) ≫= hc
      exact this.trans sq.fac_left)
    exact ⟨_, h, h'⟩
  refine Quasicategory.exists_ext_of_insert_zero ψ (fun I ↦ face_insert_zero_le) (fun k ↦ ?_)
    fun x hx I hx₀ hI hx₁ hx₂ ↦ ?_
  · rw [hD (Finset.singleton_nonempty _)]
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := eq_twistLeft_or_eq_twistRight k
    · exact .inr (by simp)
    · obtain ⟨j', hj'⟩ := exists_ne j
      exact .inl ⟨j', by simp, by simpa using hj'⟩
  · -- The initial edges of the horns are equivalences.
    have hcongr {x x' : Δ[2 * (n + 1) + 1] _⦋1⦌} (hx : x ∈ D.obj (op ⦋1⦌))
        (hx' : x' ∈ D.obj (op ⦋1⦌)) (h : x = x')
        (h' : (Edge.mk' (ψ.app _ ⟨x, hx⟩)).IsEquivalence) :
        (Edge.mk' (ψ.app _ ⟨x', hx'⟩)).IsEquivalence := by
      subst h
      exact h'
    -- The edges in the first copy of `Δ[n + 1]` are degenerate.
    have hleft (x : Δ[2 * (n + 1) + 1] _⦋1⦌) (hx : x ∈ D.obj (op ⦋1⦌))
        (h : ∀ k, ∃ j, x k = twistLeft j) : (Edge.mk' (ψ.app _ ⟨x, hx⟩)).IsEquivalence := by
      obtain ⟨y, hy⟩ := exists_comp_eq_of_mono (twistInl (n + 1)) (stdSimplex.objEquiv x) fun k ↦ by
        obtain ⟨j, hj⟩ := h k
        exact ⟨j.rev, by rw [twistInl_apply, Fin.rev_rev]; exact hj.symm⟩
      have hy' : (Δ[2 * (n + 1) + 1] : SSet.{u}).map y.op
          (stdSimplex.objEquiv.symm (twistInl (n + 1))) = x :=
        stdSimplex.objEquiv.injective hy
      have hx' := (domain.{u} ∂Δ[n + 1] False).map y.op (twistInl_mem_domain _ _)
      refine hcongr (.inl hx') hx hy' ?_
      have h : ψ.app _ ⟨_, .inl hx'⟩ =
          A.map (y ≫ SimplexCategory.const _ ⦋0⦌ 0).op a := by
        refine (hψ _ _ hx').trans (
          (NatTrans.naturality_apply φ y.op ⟨_, twistInl_mem_domain _ _⟩).trans ?_)
        refine (congrArg (A.map y.op) hφ₁).trans ?_
        rw [map_comp_op]
        rfl
      rw [h]
      exact Edge.isEquivalence_mk'_map_of_eq _ _ (Subsingleton.elim (α := Fin 1) _ _)
    have hx₁' : x 1 ≤ twistRight 0 := by
      by_contra h
      refine hI ((hD ⟨_, hx₁⟩).2 (.inl ⟨0, fun h' ↦ ?_, fun h' ↦ h (hx₂ _ h')⟩))
      exact h ((hx₂ _ h').trans (twistLeft_lt_twistRight _ _).le)
    have hx₀' : x 0 = twistLeft (Fin.last (n + 1)) := by rw [hx₀, twistLeft_last]
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := eq_twistLeft_or_eq_twistRight (x 1)
    · refine hleft x hx fun k ↦ ?_
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · exact ⟨_, hx₀'⟩
      · exact ⟨_, hj⟩
    · obtain rfl : j = 0 := by
        rw [hj, twistRight_le_twistRight_iff] at hx₁'
        exact le_antisymm hx₁' (Fin.zero_le _)
      -- The triangle on the two copies of `0` and the first copy of the last vertex.
      let z : Δ[2 * (n + 1) + 1] _⦋2⦌ := stdSimplex.objEquiv.symm
        (SimplexCategory.mkOfLeComp (twistLeft (Fin.last (n + 1))) (twistLeft 0) (twistRight 0)
          (twistLeft_le_twistLeft_iff.2 (Fin.zero_le _)) (twistLeft_lt_twistRight _ _).le)
      have hz : z ∈ D.obj (op ⦋2⦌) := by
        refine (hD (I := {twistLeft (Fin.last (n + 1)), twistLeft 0, twistRight 0})
          ⟨twistRight 0, by simp⟩).2 (.inr fun h ↦ ?_) _ ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton, twistRight_ne_twistLeft,
            twistRight_inj, false_or] at h
          exact (Fin.last_pos (n := n)).ne' h
        rw [stdSimplex.mem_face_iff]
        intro k
        fin_cases k
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hδ (i : Fin 3) : A.δ i (ψ.app _ ⟨z, hz⟩) =
          ψ.app _ ⟨Δ[2 * (n + 1) + 1].δ i z, D.map (SimplexCategory.δ i).op hz⟩ :=
        (NatTrans.naturality_apply ψ (SimplexCategory.δ i).op _).symm
      have key := Edge.isEquivalence_mk'_δ_one (ψ.app _ ⟨z, hz⟩) (by
        rw [hδ]
        refine hleft _ _ fun k ↦ ?_
        fin_cases k
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩) (by
        rw [hδ]
        have hσ : stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ∈
            (∂Δ[n + 1] : Subcomplex _).obj (op ⦋0⦌) :=
          (boundary.vertex_val.{u} n 0) ▸ (boundary.vertex n 0).property
        have hv : boundary.vertex.{u} n 0 = ⟨_, hσ⟩ := Subtype.ext (boundary.vertex_val n 0)
        rw [hv] at h₀
        have : Mono (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) :=
          SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
        have hw := twistMap_mem_domain.{u} False _ hσ
        refine hcongr (.inl hw) _ ?_ ?_
        · ext k
          fin_cases k
          · exact congrArg Fin.val (twistMap_twistLeft (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) 0)
          · exact congrArg Fin.val (twistMap_twistRight (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) 0)
        · have h : ψ.app _ ⟨_, .inl hw⟩ = A.σ 0 a :=
            (hψ _ _ hw).trans ((hφ₂ _ _ this hσ).trans h₀)
          refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id a) ?_).1 (Edge.isEquivalence_id a)
          exact h.symm)
      rw [hδ] at key
      refine hcongr _ hx ?_ key
      ext k
      fin_cases k
      · exact congrArg Fin.val hx₀'.symm
      · exact congrArg Fin.val hj.symm

end SSet.twistedArrow
