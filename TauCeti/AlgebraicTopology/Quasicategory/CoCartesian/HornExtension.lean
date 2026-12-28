/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Extension
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FaceLocalization
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LastVertex
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
import TauCeti.AlgebraicTopology.Quasicategory.Localization.WeightedNerve
import TauCeti.AlgebraicTopology.SimplicialSet.FrontFace
import TauCeti.CategoryTheory.Types.Basic

/-!
# CoCartesian fibrations over inner horns extend to the simplex

Every coCartesian fibration `p : X ⟶ Λ[n, k]` with `0 < k < n` is the base change of a coCartesian
fibration over `Δ[n]` (`SSet.CoCartesianFibration.exists_extension_horn`).

For a vertex `b` of `Δ[n]` let `X_{≤ b}` be the part of `X` over the face with vertices `≤ b`. The
localizations of the `X_{≤ b}` at the coCartesian edges form a functor from `{0 < ⋯ < n}` to
quasicategories, and its weighted nerve `W` is a coCartesian fibration over `Δ[n]`. There is a map
`X ⟶ W` over `Δ[n]`. On the fibres over `b` it is the inclusion of the fibre `X_b` in `X_{≤ b}`
followed by the localization, which is a categorical equivalence. So `X` extends together with `W`.

## References

* J. Lurie, *Higher Topos Theory*, §3.3.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 5.2.10, for left fibrations.
-/

public section

universe u

open CategoryTheory Limits Opposite Simplicial Functor

namespace SSet

/-- A map is the base change of its composite with a monomorphism. -/
private lemma isPullback_id_comp_of_mono {X K L : SSet.{u}} (p : X ⟶ K) (k : K ⟶ L) [Mono k] :
    IsPullback (𝟙 X) p (p ≫ k) k :=
  ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst) (fun s ↦ by simp)
    (fun s ↦ by rw [← cancel_mono k, Category.assoc, s.condition])
      fun s m hm _ ↦ by simpa using hm⟩⟩

section OverPullback

variable {B : Type u} [PartialOrder B] {X : SSet.{u}} (q : X ⟶ nerve B) (b : B)

/-- For a partially ordered set `B`, the nerve of `B/b` is the part of the nerve of `B` on the
elements which are at most `b`. -/
private lemma exists_overPullback_iso {A : X.Subcomplex}
    (hA : ∀ {n : SimplexCategoryᵒᵖ} (x : X.obj n), x ∈ A.obj n ↔ ∀ i, (q.app n x).obj i ≤ b) :
    ∃ χ : (overPullback q).obj b ≅ (A : SSet), χ.hom ≫ A.ι =
        pullback.fst q (nerve.overForget b) := by
  have h₁ : Subcomplex.range (pullback.fst q (nerve.overForget b)) ≤ A := by
    rintro n _ ⟨x, rfl⟩
    refine (hA _).2 fun i ↦ ?_
    have : q.app n ((pullback.fst q (nerve.overForget b)).app n x) =
        (nerve.overForget b).app n ((pullback.snd q (nerve.overForget b)).app n x) :=
      congr($(pullback.condition (f := q) (g := nerve.overForget b)).app n x)
    rw [this, nerve.overForget_app]
    exact leOfHom (((pullback.snd q (nerve.overForget b)).app n x).obj i).hom
  let χ := Subcomplex.lift _ h₁
  have : IsIso χ := by
    rw [FunctorToTypes.isIso_iff_bijective]
    refine fun n ↦ ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
    · have hf : (pullback.fst q (nerve.overForget b)).app n x =
        (pullback.fst q (nerve.overForget b)).app n y := congrArg Subtype.val hxy
      refine FunctorToTypes.pullback_app_ext hf ?_
      have h₂ (z : (pullback q (nerve.overForget b)).obj n) :
          (nerve.overForget b).app n ((pullback.snd q (nerve.overForget b)).app n z) =
            q.app n ((pullback.fst q (nerve.overForget b)).app n z) :=
        congr($((pullback.condition (f := q) (g := nerve.overForget b)).symm).app n z)
      have h₃ := (h₂ x).trans ((congrArg (q.app n) hf).trans (h₂ y).symm)
      rw [nerve.overForget_app, nerve.overForget_app] at h₃
      have h₄ (i) : (((pullback.snd q (nerve.overForget b)).app n x).obj i).left =
        (((pullback.snd q (nerve.overForget b)).app n y).obj i).left := congr(($h₃).obj i)
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j f ↦
        Over.OverMorphism.ext (Subsingleton.elim _ _)
      have key {u v : Over b} (h : u.left = v.left) : u = v := by
        obtain ⟨u, ⟨⟨⟩⟩, f⟩ := u
        obtain ⟨v, ⟨⟨⟩⟩, f'⟩ := v
        obtain rfl : u = v := h
        exact congrArg _ (Subsingleton.elim f f')
      exact key (h₄ i)
    · have hx := (hA x.val).1 x.property
      let y : (nerve (Over b)).obj n := Functor.toOver (q.app n x.val) b
        (fun i ↦ homOfLE (hx i)) fun _ ↦ Subsingleton.elim _ _
      have hy : q.app n x.val = (nerve.overForget b).app n y := by
        rw [nerve.overForget_app]
        exact (Functor.toOver_comp_forget _ _ _ fun _ ↦ Subsingleton.elim _ _).symm
      exact ⟨FunctorToTypes.pullbackMk x.val y hy, Subtype.ext
        (FunctorToTypes.fst_app_pullbackMk _ _ hy)⟩
  exact ⟨asIso χ, Subcomplex.lift_ι _ h₁⟩

end OverPullback

namespace CoCartesianFibration

variable {X : SSet.{u}} {n : ℕ} {k : Fin (n + 1)} (p : X ⟶ Λ[n, k])

/-- The part of `X` over the face with vertices at most `b`. -/
private def initialPart (b : Fin (n + 1)) : X.Subcomplex :=
  (stdSimplex.face (Finset.univ.filter (· ≤ b))).preimage (p ≫ Λ[n, k].ι)

private lemma fiber_le_initialPart (b : Fin (n + 1)) :
    fiber (p ≫ Λ[n, k].ι) (stdSimplex.obj₀Equiv.symm b) ≤ initialPart p b := by
  rw [fiber_eq_preimage]
  have : Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm b) ≤
      stdSimplex.face.{u} (Finset.univ.filter (· ≤ b)) := by
    rw [Subcomplex.ofSimplex_le_iff, stdSimplex.obj₀Equiv_symm_mem_face_iff]
    simp
  exact fun _ _ hx ↦ this _ hx

/-- The inclusion of the fibre over `b` in the part over the vertices at most `b` is a marked
equivalence. -/
private lemma isMarkedEquivalence_initialPart [CoCartesianFibration p] (h0 : 0 < k)
    (hn : k < Fin.last n) (b : Fin (n + 1)) :
    IsMarkedEquivalence (Subcomplex.homOfLE (fiber_le_initialPart p b)) (coCartesianEdges p _)
      (coCartesianEdges p _) := by
  obtain rfl | hb := eq_or_ne b (Fin.last n)
  · have hA : Λ[n, k].preimage (p ≫ Λ[n, k].ι) = initialPart p (Fin.last n) := by
      ext m x
      refine iff_of_true ((p.app m x).property) ?_
      refine (stdSimplex.mem_face_iff _ _).2 fun i ↦ ?_
      simp [Fin.le_last]
    have key (A : X.Subcomplex) (hA : A = initialPart p (Fin.last n))
        (h : fiber (p ≫ Λ[n, k].ι) (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≤ A)
        (h' : IsMarkedEquivalence (Subcomplex.homOfLE h) (coCartesianEdges p _)
          (coCartesianEdges p _)) :
        IsMarkedEquivalence (Subcomplex.homOfLE (fiber_le_initialPart p (Fin.last n)))
          (coCartesianEdges p _) (coCartesianEdges p _) := by
      subst hA
      exact h'
    exact key _ hA _ (isMarkedEquivalence_fiber_horn h0 p (hA ▸ fiber_le_initialPart p _))
  · refine isMarkedEquivalence_fiber_face p _ ?_ (by simp) (by simp) _
    refine le_trans ?_ (face_le_horn (Fin.last n) k hn.ne')
    rw [stdSimplex.face_le_face_iff]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hb (le_antisymm (Fin.le_last b) hx)

/-- **CoCartesian fibrations over inner horns extend to the simplex.** -/
theorem exists_extension_horn [CoCartesianFibration p] (h0 : 0 < k) (hn : k < Fin.last n) :
    ∃ (G : SSet.{u}) (π : G ⟶ Δ[n]) (x : X ⟶ G), CoCartesianFibration π ∧
      IsPullback x p π Λ[n, k].ι := by
  let j := Λ[n, k].ι ≫ (stdSimplex.isoNerve n).hom
  let q := p ≫ j
  let M (b : ULift.{u} (Fin (n + 1))) : Set (((overPullback q).obj b) _⦋1⦌) :=
    {e | (Edge.mk' ((pullback.fst q (nerve.overForget b)).app _ e)).IsCoCartesian p}
  have hM ⦃b b'⦄ (f : b ⟶ b') : ∀ e ∈ M b, ((overPullback q).map f).app _ e ∈ M b' := by
    intro e he
    have : (pullback.fst q (nerve.overForget b')).app _ (((overPullback q).map f).app _ e) =
        (pullback.fst q (nerve.overForget b)).app _ e := congr($(overPullback_map_fst q f).app _ e)
    exact he.of_edge_eq this.symm
  let Ψ := localizationDiagram _ M hM
  let Θ := toWeightedNerve q ≫ weightedNerve.map (localizationDiagramι _ M hM)
  have hΘ : Θ ≫ weightedNerve.π Ψ = p ≫ j := toWeightedNerve_map_localizationDiagramι_π q M hM
  have sq := IsPullback.of_hasPullback (weightedNerve.π Ψ) j
  have := CoCartesianFibration.of_isPullback sq
  let g : X ⟶ pullback (weightedNerve.π Ψ) j := pullback.lift Θ p hΘ
  have hg : g ≫ pullback.snd _ _ = p := pullback.lift_snd _ _ _
  -- The comparison map preserves coCartesian edges.
  have hgc {y z : X _⦋0⦌} (e : Edge y z) (he : e.IsCoCartesian p) :
      (e.map g).IsCoCartesian (pullback.snd (weightedNerve.π Ψ) j) := by
    refine Edge.IsCoCartesian.of_isPullback sq ?_
    have h : (e.map Θ).IsCoCartesian (weightedNerve.π Ψ) := by
      rw [weightedNerve.isCoCartesian_iff]
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
        ((localization.isLocalization_ι (M _)).isEquivalence_map
          (((toWeightedNerve q).app _ e.edge).fib 1) ?_)
      · rfl
      · refine he.of_edge_eq ?_
        exact ((fst_toWeightedNerve_app_fib q e.edge 1).trans (map_subinterval_self X e.edge)).symm
    exact h.of_edge_eq (congr($(pullback.lift_fst Θ p hΘ).app _ e.edge)).symm
  -- On the fibres it is the localization.
  have hgf (s) : QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := ⟨fiber (pullback.snd (weightedNerve.π Ψ) j) s, inferInstance⟩)
      (ObjectProperty.homMk (fiber.map g hg s)) := by
    let b : ULift.{u} (Fin (n + 1)) := (j.app _ s).obj 0
    have hs : j.app _ s = nerveEquiv.symm b := ComposableArrows.ext₀ rfl
    let α := fiber.isoOfIsPullbackOfEq (isPullback_id_comp_of_mono p j) hs
    let β := fiber.isoOfIsPullbackOfEq sq hs
    have hα : α.hom ≫ (fiber q (nerveEquiv.symm b)).ι = (fiber p s).ι :=
      (fiber.isoOfIsPullbackOfEq_hom_ι _ _).trans (Category.comp_id _)
    have : Quasicategory (fiber q (nerveEquiv.symm b)) := quasicategory_of_iso α.symm
    have : Quasicategory (fiber (weightedNerve.π Ψ) (nerveEquiv.symm b)) :=
      fiber.quasicategory _ _
    have hαβ : fiber.map g hg s ≫ β.hom = α.hom ≫ fiber.map Θ hΘ (nerveEquiv.symm b) := by
      rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc]
      refine (congrArg (fiber.map g hg s ≫ ·) (fiber.isoOfIsPullbackOfEq_hom_ι sq hs)).trans ?_
      refine Eq.trans ?_ (congrArg (α.hom ≫ ·) (fiber.map_ι Θ hΘ (nerveEquiv.symm b))).symm
      rw [fiber.map_ι_assoc, reassoc_of% hα, pullback.lift_fst]
    -- The marked equivalence of the fibre and the part over the initial face.
    have sqq : IsPullback (𝟙 X) (p ≫ Λ[n, k].ι) q (stdSimplex.isoNerve n).hom := by
      simpa [q, j] using isPullback_id_comp_of_mono (p ≫ Λ[n, k].ι) (stdSimplex.isoNerve n).hom
    let a := (fiber.isoOfIsPullbackOfEq sqq (y := stdSimplex.obj₀Equiv.symm b.down)
      (z := nerveEquiv.symm b) (ComposableArrows.ext₀ rfl)).symm
    have ha : a.hom ≫ Subcomplex.ι _ = (fiber q (nerveEquiv.symm b)).ι := by
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      exact ((fiber.isoOfIsPullbackOfEq_hom_ι _ _).trans (Category.comp_id _)).symm
    obtain ⟨χ, hχ⟩ := exists_overPullback_iso q b (A := initialPart p b.down) fun {m} x ↦ by
      refine (stdSimplex.mem_face_iff _ _).trans (forall_congr' fun i ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hm := (isMarkedEquivalence_initialPart p h0 hn b.down).of_iso
      (i' := fiberToOverPullback q b)
      a χ (by
        rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Category.assoc, hχ,
          fiberToOverPullback_fst, Subcomplex.homOfLE_ι, ha])
    have hM' : χ.hom.app _ ⁻¹' coCartesianEdges p (initialPart p b.down) = M b := by
      ext e
      have : (χ.hom.app _ e).val = (pullback.fst q (nerve.overForget b)).app _ e :=
        congr($(hχ).app _ e)
      exact ⟨fun h ↦ h.of_edge_eq this, fun h ↦ h.of_edge_eq this.symm⟩
    rw [hM'] at hm
    have hW (w) (hw : w ∈ a.hom.app _ ⁻¹' coCartesianEdges p _) : (Edge.mk' w).IsEquivalence := by
      have hv : (α.inv.app _ w).val = w.val := by
        have : α.inv ≫ (fiber p s).ι = (fiber q (nerveEquiv.symm b)).ι := by
          rw [Iso.inv_comp_eq, hα]
        exact congr($(this).app _ w)
      have hw' : (Edge.mk' (α.inv.app _ w)).IsEquivalence :=
        (Edge.isCoCartesian_map_fiber_ι_iff _).1 (hw.of_edge_eq
          ((congr($(ha).app _ w)).trans hv.symm))
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hw'.map α.hom)
      exact congr($(α.inv_hom_id).app _ w)
    have h₁ := isCategoricalEquivalence_fiber_map_toWeightedNerve q M hM b hW hm
    let FX : QCat.{u} := ⟨fiber q (nerveEquiv.symm b), inferInstance⟩
    let FW : QCat.{u} := ⟨fiber (weightedNerve.π Ψ) (nerveEquiv.symm b), inferInstance⟩
    let eα : (⟨fiber p s, inferInstance⟩ : QCat.{u}) ≅ FX := ObjectProperty.isoMk _ α
    let eβ : (⟨fiber (pullback.snd (weightedNerve.π Ψ) j) s, inferInstance⟩ : QCat.{u}) ≅ FW :=
      ObjectProperty.isoMk _ β
    refine (QCat.IsCategoricalEquivalence.of_isIso eβ.hom).of_comp_right ?_
    have h₂ := (QCat.IsCategoricalEquivalence.of_isIso eα.hom).comp h₁
    refine (congrArg (fun f ↦ QCat.IsCategoricalEquivalence (X := ⟨fiber p s, inferInstance⟩)
      (Y := FW) (ObjectProperty.homMk f)) hαβ).mpr h₂
  obtain ⟨G, π, x, -, hπ, sq', -, -⟩ := exists_extension sq hg hgc hgf
  exact ⟨G, π ≫ (stdSimplex.isoNerve n).inv, x, inferInstance, by
    simpa [j] using sq'.paste_horiz (isPullback_id_comp_of_mono π (stdSimplex.isoNerve n).inv)⟩

end CoCartesianFibration

end SSet
