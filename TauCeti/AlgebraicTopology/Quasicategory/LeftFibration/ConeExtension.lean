/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.Extension
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.LeftCollapse
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Sieve
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Union

/-!
# Extending left fibrations over cones

Let `K` be a simplicial set and let `q : E ⟶ K ⋆ ∂Δ[n + 1]` be a left fibration. We show that `q`
satisfies the condition of `SSet.LeftFibration.exists_extension` for the inclusion of
`K ⋆ ∂Δ[n + 1]` in `K ⋆ Δ[n + 1]` as soon as the inclusion of the part of `E` over `K` in the part
over `K ⋆ {0}` is a weak homotopy equivalence. This is the statement that a cocone in the
quasicategory of spaces whose total space is that of its base is a colimit cocone.

The vertices of `K` and the vertices `j < n + 1` of `∂Δ[n + 1]` lie in sieves of `K ⋆ Δ[n + 1]`
contained in `K ⋆ ∂Δ[n + 1]`, so that the condition is automatic there. At the last vertex one has
to show that the fibre is weakly equivalent to `E`. For a set `J` of vertices of `Δ[n + 1]` write
`E_J` for the part of `E` over the join of `K` with the face `J`. If `J` has a largest element `j`,
then `j` is right anodyne in that join and `E_J` is weakly equivalent to the fibre over `j`. Hence
the inclusion of `E_J` for `J` without `0` in that for `J` with `0` is a weak homotopy equivalence:
for `J ≠ {0}` the largest element is the same, and for `J = {0}` this is the hypothesis. By the
gluing lemma for unions, the inclusion of the part over `K ⋆ Δ[{1, …, n + 1}]` in `E` is a weak
homotopy equivalence, and the former is weakly equivalent to the fibre over the last vertex.

## Main results

* `SSet.LeftFibration.isWeakHomotopyEquivalence_homOfLE_fiber`: the fibre over a right anodyne
  vertex of a part of the base is weakly equivalent to the part of the total space over it.
* `SSet.LeftFibration.isWeakHomotopyEquivalence_fiber_map_of_cone`: the statement above.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet.LeftFibration

private lemma preimage_mono {X Y : SSet.{u}} {A B : Y.Subcomplex} (h : A ≤ B) (f : X ⟶ Y) :
    A.preimage f ≤ B.preimage f :=
  fun _ _ hx ↦ h _ hx

private lemma fiber_le_preimage {X Y : SSet.{u}} (f : X ⟶ Y) {A : Y.Subcomplex} {y : Y _⦋0⦌}
    (h : y ∈ A.obj _) : fiber f y ≤ A.preimage f := by
  rw [fiber_eq_preimage]
  exact preimage_mono ((Subcomplex.ofSimplex_le_iff _ _).2 h) _

section

variable {L E : SSet.{u}} {B : L.Subcomplex} (q : E ⟶ B) [LeftFibration q]

/-- Let `q : E ⟶ B` be a left fibration over a subcomplex `B` of `L`, and let `z` be a right anodyne
vertex of a subcomplex `Z` of `B`. Then the fibre over `z` is weakly equivalent to the part of `E`
over `Z`. -/
theorem isWeakHomotopyEquivalence_homOfLE_fiber {Z : L.Subcomplex} (hZ : Z ≤ B)
    (z : (Z : SSet.{u}) _⦋0⦌) (hz : rightAnodyneExtensions (const z : Δ[0] ⟶ (Z : SSet.{u})))
    (h : fiber (q ≫ B.ι) z.val ≤ Z.preimage (q ≫ B.ι)) :
    IsWeakHomotopyEquivalence (Subcomplex.homOfLE h) := by
  have hB : B.preimage Z.ι = ⊤ := by
    ext n x
    simpa using hZ _ x.property
  let z' : (B.preimage Z.ι : SSet.{u}) _⦋0⦌ := ⟨z, by rw [hB]; trivial⟩
  have : IsIso (B.preimage Z.ι).ι := by
    rw [hB]
    infer_instance
  have hz' : rightAnodyneExtensions (const z' : Δ[0] ⟶ (B.preimage Z.ι : SSet.{u})) := by
    rw [← rightAnodyneExtensions.cancel_right_of_respectsIso _ (B.preimage Z.ι).ι, const_comp]
    exact hz
  have := isWeakHomotopyEquivalence_toPullback_of_subcomplex q Z.ι z' hz'
  have hv : Z.ι.app _ z = z.val := rfl
  revert h
  rw [← hv]
  intro h
  let e := (Subcomplex.isPullback_fromPreimage Z (q ≫ B.ι)).isoPullback
  have he : Subcomplex.homOfLE h = fiber.toPullback (q ≫ B.ι) Z.ι z ≫ e.inv := by
    rw [← cancel_mono (Z.preimage (q ≫ B.ι)).ι, Category.assoc,
      IsPullback.isoPullback_inv_fst, fiber.toPullback_fst]
    rfl
  rw [he]
  infer_instance

/-- If a vertex is right anodyne in two subcomplexes `Z ≤ Z'` of the base of a left fibration, then
the parts of the total space over `Z` and `Z'` are weakly equivalent. -/
theorem isWeakHomotopyEquivalence_homOfLE_preimage {Z Z' : L.Subcomplex} (h : Z ≤ Z') (hZ : Z' ≤ B)
    (z : L _⦋0⦌) (hz : z ∈ Z.obj _) (hz' : z ∈ Z'.obj _)
    (hr : rightAnodyneExtensions (const ⟨z, hz⟩ : Δ[0] ⟶ (Z : SSet.{u})))
    (hr' : rightAnodyneExtensions (const ⟨z, hz'⟩ : Δ[0] ⟶ (Z' : SSet.{u})))
    (hp : Z.preimage (q ≫ B.ι) ≤ Z'.preimage (q ≫ B.ι)) :
    IsWeakHomotopyEquivalence (Subcomplex.homOfLE hp) := by
  have h₀ : fiber (q ≫ B.ι) z ≤ Z.preimage (q ≫ B.ι) :=
    fiber_le_preimage _ hz
  have := isWeakHomotopyEquivalence_homOfLE_fiber q (h.trans hZ) ⟨z, hz⟩ hr h₀
  have : IsWeakHomotopyEquivalence (Subcomplex.homOfLE h₀ ≫
      Subcomplex.homOfLE hp) :=
    isWeakHomotopyEquivalence_homOfLE_fiber q hZ ⟨z, hz'⟩ hr'
      (h₀.trans hp)
  exact .of_precomp (Subcomplex.homOfLE h₀) _

end

section

variable {K E F : SSet.{u}} {n : ℕ}

/-- Finite intersections of preimages of faces are preimages of faces. -/
private lemma finsetInf_preimage_face {X : SSet.{u}} {m : ℕ} (π : X ⟶ Δ[m]) {ι : Type*}
    (t : Finset ι) (f : ι → Finset (Fin (m + 1))) :
    t.inf (fun i ↦ (stdSimplex.face (f i)).preimage π) =
      (stdSimplex.face (t.inf f)).preimage π := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, Finset.top_eq_univ, stdSimplex.face_univ]
    rfl
  | insert i t _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ih, ← stdSimplex.face_inter_face]
    rfl

private lemma mem_finsetInf {ι κ : Type*} [Fintype κ] [DecidableEq κ] (t : Finset ι)
    (f : ι → Finset κ) (x : κ) : x ∈ t.inf f ↔ ∀ i ∈ t, x ∈ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t _ ih => simp [ih]

/-- The part of `E` over the join of `K` with a face of `Δ[n + 1]` does not change up to weak
homotopy equivalence when one removes the first vertex of the face. -/
private lemma isWeakHomotopyEquivalence_erase
    (q : E ⟶ ((Λ[n + 2, 0] : Subcomplex _).preimage (join.leftCollapse K (n + 1)) : SSet))
    [LeftFibration q]
    (hq : ∀ h, IsWeakHomotopyEquivalence (Subcomplex.homOfLE (h :
      (stdSimplex.face {0}).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)) ≤
      (stdSimplex.face {0, 1}).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)))))
    (I : Finset (Fin (n + 3))) (h₀ : 0 ∈ I) (hI : stdSimplex.face.{u} I ≤ Λ[n + 2, 0])
    (h : (stdSimplex.face (I.erase 1)).preimage
        ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)) ≤
      (stdSimplex.face I).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1))) :
    IsWeakHomotopyEquivalence (Subcomplex.homOfLE h) := by
  have h01 : (0 : Fin (n + 3)) ≠ 1 := Fin.zero_ne_one
  by_cases h₁ : 1 ∈ I
  swap
  · have : IsIso (Subcomplex.homOfLE h) := by
      have h' := Finset.erase_eq_of_notMem h₁
      exact ⟨Subcomplex.homOfLE (by rw [h']), rfl, rfl⟩
    infer_instance
  by_cases hI' : I = {0, 1}
  · subst hI'
    have h' : ({0, 1} : Finset (Fin (n + 3))).erase 1 = {0} := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind
    generalize Finset.erase {0, 1} (1 : Fin (n + 3)) = J at h h'
    subst h'
    exact hq h
  -- The largest element of `I` is different from `1`.
  obtain ⟨m, hm, hm'⟩ : ∃ m ∈ I, ∀ i ∈ I, i ≤ m :=
    ⟨I.max' ⟨0, h₀⟩, I.max'_mem _, fun i hi ↦ I.le_max' i hi⟩
  have hm₁ : 1 < m := by
    refine lt_of_le_of_ne (hm' 1 h₁) fun h' ↦ hI' ?_
    subst h'
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, by rintro (rfl | rfl) <;> assumption⟩
    have := hm' i hi
    obtain rfl | hi₀ := eq_or_ne i 0
    · exact .inl rfl
    · exact .inr (le_antisymm this (Fin.one_le_of_ne_zero hi₀))
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le 1).trans_lt hm₁).ne'
  obtain ⟨hz, hr⟩ := join.exists_rightAnodyneExtensions_const K I h₀ j hm hm'
  obtain ⟨hz', hr'⟩ := join.exists_rightAnodyneExtensions_const K (I.erase 1)
    (Finset.mem_erase.2 ⟨h01, h₀⟩) j (Finset.mem_erase.2 ⟨hm₁.ne', hm⟩)
    fun i hi ↦ hm' i (Finset.mem_of_mem_erase hi)
  exact isWeakHomotopyEquivalence_homOfLE_preimage q
    (preimage_mono ((stdSimplex.face_le_face_iff _ _).2 (Finset.erase_subset _ _)) _)
    (preimage_mono hI (join.leftCollapse K (n + 1))) _ hz' hz hr' hr h

/-- The fibre over the last vertex of a left fibration over `K ⋆ ∂Δ[n + 1]` is weakly equivalent to
the total space if the inclusion of the part over `K` in the part over `K ⋆ {0}` is a weak homotopy
equivalence. -/
private lemma isWeakHomotopyEquivalence_fiber_last
    (q : E ⟶ ((Λ[n + 2, 0] : Subcomplex _).preimage (join.leftCollapse K (n + 1)) : SSet))
    [LeftFibration q]
    (hq : ∀ h, IsWeakHomotopyEquivalence (Subcomplex.homOfLE (h :
      (stdSimplex.face {0}).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)) ≤
      (stdSimplex.face {0, 1}).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1))))) :
    IsWeakHomotopyEquivalence (fiber (q ≫ Subcomplex.ι _) ((join.inr K Δ[n + 1]).app _
      (stdSimplex.obj₀Equiv.symm (Fin.last _)))).ι := by
  have h01 : (1 : Fin (n + 3)) ≠ 0 := Fin.zero_ne_one.symm
  let π := (q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)
  let D (I : Finset (Fin (n + 3))) : E.Subcomplex := (stdSimplex.face I).preimage π
  have hD {I J : Finset (Fin (n + 3))} (h : I ⊆ J) : D I ≤ D J :=
    preimage_mono ((stdSimplex.face_le_face_iff _ _).2 h) _
  have hface {I : Finset (Fin (n + 3))} {j : Fin (n + 3)} (hj : j ≠ 0) (hjI : j ∉ I) :
      stdSimplex.face.{u} I ≤ Λ[n + 2, 0] := by
    rw [horn_eq_iSup]
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 ?_)
      (le_iSup (fun j : ({0}ᶜ : Set (Fin (n + 3))) ↦ stdSimplex.face.{u} {j.val}ᶜ) ⟨j, hj⟩)
    intro i hi
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hjI hi
  let s : Finset (Fin (n + 3)) := {0}ᶜ
  have hs : s.Nonempty := ⟨1, by simp [s, h01]⟩
  have key := Subcomplex.isWeakHomotopyEquivalence_homOfLE_finsetSup hs
    (A := fun j ↦ D (Finset.erase {j}ᶜ 1)) (B := fun j ↦ D {j}ᶜ)
    (fun j ↦ hD (Finset.erase_subset _ _)) fun t ht ⟨j, hj⟩ ↦ by
      have h₁ : t.inf (fun j ↦ D (Finset.erase {j}ᶜ 1)) =
          D ((t.inf fun j ↦ ({j}ᶜ : Finset (Fin (n + 3)))).erase 1) := by
        refine (finsetInf_preimage_face π t _).trans (congrArg D ?_)
        ext i
        simp only [mem_finsetInf, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨(h j hj).1, fun k hk ↦ (h k hk).2⟩, fun h k hk ↦ ⟨h.1, h.2 k hk⟩⟩
      have h₂ : t.inf (fun j ↦ D {j}ᶜ) = D (t.inf fun j ↦ ({j}ᶜ : Finset (Fin (n + 3)))) :=
        finsetInf_preimage_face π t _
      have h₃ := isWeakHomotopyEquivalence_erase q hq
        (t.inf fun j ↦ ({j}ᶜ : Finset (Fin (n + 3))))
        ((mem_finsetInf _ _ _).2 fun k hk ↦ by
          have := ht hk
          simp only [s, Finset.mem_compl, Finset.mem_singleton] at this ⊢
          exact Ne.symm this)
        (hface (j := j) (by simpa [s] using ht hj) fun h ↦ by
          simpa using (mem_finsetInf _ _ _).1 h j hj) (hD (Finset.erase_subset _ _))
      exact Subcomplex.isWeakHomotopyEquivalence_homOfLE_congr h₁.symm h₂.symm _ _ h₃
  -- The union of the parts over the faces `{j}ᶜ` with `j ≠ 0` is `E`.
  have hB : s.sup (fun j ↦ D {j}ᶜ) = ⊤ := by
    refine top_le_iff.1 fun d x _ ↦ ?_
    have hx : π.app d x ∈ (Λ[n + 2, 0] : Subcomplex _).obj d := (q.app d x).property
    generalize hy : π.app d x = y at hx
    rw [horn_eq_iSup, Subfunctor.iSup_obj] at hx
    obtain ⟨⟨j, hj⟩, hx⟩ := Set.mem_iUnion.1 hx
    subst hy
    exact Finset.le_sup (f := fun j ↦ D {j}ᶜ) (b := j) (by simpa [s] using hj) _ hx
  -- The union of the parts over the faces `{1, j}ᶜ` with `j ≠ 0` is the part over `{1}ᶜ`.
  have hA : s.sup (fun j ↦ D (Finset.erase {j}ᶜ 1)) = D {1}ᶜ := by
    refine le_antisymm (Finset.sup_le fun j _ ↦ hD fun i hi ↦ by simp_all) ?_
    have : ({1}ᶜ : Finset (Fin (n + 3))) = Finset.erase {1}ᶜ 1 := by simp
    rw [this]
    exact Finset.le_sup (f := fun j ↦ D (Finset.erase {j}ᶜ 1)) (b := 1) (by simp [s, h01])
  have h₁ : IsWeakHomotopyEquivalence (Subcomplex.homOfLE (le_top : D {1}ᶜ ≤ ⊤)) :=
    Subcomplex.isWeakHomotopyEquivalence_homOfLE_congr hA hB _ _ key
  -- The last vertex is right anodyne in the part over `{1}ᶜ`.
  obtain ⟨hz, hr⟩ := join.exists_rightAnodyneExtensions_const K {1}ᶜ (by simp [h01.symm])
    (Fin.last (n + 1)) (by
      simp only [Finset.mem_compl, Finset.mem_singleton, Fin.succ_last]
      exact fun h ↦ by simpa using congrArg Fin.val h) fun i _ ↦ Fin.le_last i
  have h₂ : fiber (q ≫ Subcomplex.ι _) ((join.inr K Δ[n + 1]).app _
      (stdSimplex.obj₀Equiv.symm (Fin.last _))) ≤ D {1}ᶜ :=
    fiber_le_preimage (q ≫ Subcomplex.ι _) hz
  have h₅ : IsWeakHomotopyEquivalence (Subcomplex.homOfLE h₂) :=
    isWeakHomotopyEquivalence_homOfLE_fiber q (preimage_mono (hface h01 (by simp)) _) ⟨_, hz⟩ hr h₂
  have h₃ : (fiber (q ≫ Subcomplex.ι _) ((join.inr K Δ[n + 1]).app _
      (stdSimplex.obj₀Equiv.symm (Fin.last _)))).ι =
      Subcomplex.homOfLE h₂ ≫ Subcomplex.homOfLE (le_top : D {1}ᶜ ≤ ⊤) ≫ (⊤ : E.Subcomplex).ι :=
    rfl
  have h₄ : IsWeakHomotopyEquivalence
      (Subcomplex.homOfLE (le_top : D {1}ᶜ ≤ ⊤) ≫ (⊤ : E.Subcomplex).ι) := inferInstance
  rw [h₃]
  exact .comp _ _

/-- **Extension over a cone.** Let `q : E ⟶ K ⋆ ∂Δ[n + 1]` be a left fibration such that the
inclusion of the part of `E` over `K` in the part over `K ⋆ {0}` is a weak homotopy equivalence.
Then every left anodyne map over `K ⋆ Δ[n + 1]` from `E` to a left fibration `F` is a weak homotopy
equivalence on the fibres over the vertices of `K ⋆ ∂Δ[n + 1]`. Here `K ⋆ ∂Δ[n + 1]`, `K` and
`K ⋆ {0}` are written as the preimages of the horn `Λ[n + 2, 0]` and of the faces `{0}` and `{0, 1}`
under `SSet.join.leftCollapse`. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_cone
    (q : E ⟶ ((Λ[n + 2, 0] : Subcomplex _).preimage (join.leftCollapse K (n + 1)) : SSet))
    [LeftFibration q]
    (hq : ∀ h, IsWeakHomotopyEquivalence (Subcomplex.homOfLE (h :
      (stdSimplex.face {0}).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)) ≤
      (stdSimplex.face {0, 1}).preimage ((q ≫ Subcomplex.ι _) ≫ join.leftCollapse K (n + 1)))))
    {i : E ⟶ F} (hi : leftAnodyneExtensions i) (p : F ⟶ join K Δ[n + 1]) [LeftFibration p]
    (hip : i ≫ p = q ≫ Subcomplex.ι _) (s : (join K Δ[n + 1]) _⦋0⦌) :
    IsWeakHomotopyEquivalence (fiber.map i hip s) := by
  obtain ⟨k, hk⟩ := stdSimplex.obj₀Equiv.symm.surjective ((join.leftCollapse K (n + 1)).app _ s)
  obtain rfl | hk' := eq_or_ne k (Fin.last _)
  · -- The last vertex of `Δ[n + 1]`.
    obtain rfl : s = (join.inr K Δ[n + 1]).app _ (stdSimplex.obj₀Equiv.symm (Fin.last _)) :=
      join.eq_inr_app_of_leftCollapse_app_eq K _ _ _ hk.symm
    have := isWeakHomotopyEquivalence_fiber_last q hq
    have ht : rightAnodyneExtensions (const ((join.inr K Δ[n + 1]).app _
        (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) : Δ[0] ⟶ join K Δ[n + 1]) := by
      rw [← const_comp]
      exact rightAnodyneExtensions.comp_mem _ _ (rightAnodyneExtensions_const_last _)
        (join.rightAnodyneExtensions_inr_stdSimplex K _)
    have : IsWeakHomotopyEquivalence (fiber.toPullback (q ≫ Subcomplex.ι _) (𝟙 _)
        ((join.inr K Δ[n + 1]).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))) := by
      have h := fiber.toPullback_fst (q ≫ Subcomplex.ι _) (𝟙 _)
        ((join.inr K Δ[n + 1]).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
      have : IsWeakHomotopyEquivalence (fiber.toPullback (q ≫ Subcomplex.ι _) (𝟙 _)
          ((join.inr K Δ[n + 1]).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) ≫
            pullback.fst _ _) := h ▸ this
      exact .of_postcomp _ (pullback.fst _ _)
    exact isWeakHomotopyEquivalence_fiber_map hi hip (𝟙 _) _ ht
  · -- The other vertices lie in the preimage of an initial face.
    have : RightFibration ((stdSimplex.initialFace k).preimage
        (join.leftCollapse K (n + 1))).ι :=
      .of_isPullback (Subcomplex.isPullback_fromPreimage _ _).flip
    refine isWeakHomotopyEquivalence_fiber_map_of_sieve q hi p hip
      ((stdSimplex.initialFace k).preimage (join.leftCollapse K (n + 1)))
      (preimage_mono ?_ _) s ?_
    · rintro ⟨⟨d⟩⟩ x hx
      rw [stdSimplex.mem_initialFace_iff] at hx
      rw [mem_horn_iff_notMem_range]
      refine ⟨Fin.last _, (Fin.last_pos).ne', ?_⟩
      rintro ⟨j, hj⟩
      exact hk' (le_antisymm (Fin.le_last k)
        (hj ▸ (stdSimplex.monotone_apply x (Fin.le_last j)).trans hx))
    · change (join.leftCollapse K (n + 1)).app _ s ∈ (stdSimplex.initialFace k).obj _
      rw [← hk, stdSimplex.mem_initialFace_iff]
      exact le_rfl

end

end SSet.LeftFibration
