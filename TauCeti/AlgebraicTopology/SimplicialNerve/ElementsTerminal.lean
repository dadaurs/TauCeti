/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Elements
import TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.Order.Hom.ULift

/-!
# The elements of a terminal simplicial copresheaf

Let `P` be a simplicial copresheaf on `C` whose values are subterminal. A simplex of the simplicial
nerve of the collage of `P` with first vertex the cone point is determined by its face opposite to
the first vertex. Therefore the projection of the elements of `P` to the simplicial nerve of `C` is
a monomorphism. This identifies fibre products over the elements of a terminal copresheaf with fibre
products over the simplicial nerve.

## Main results

* `CategoryTheory.SimplicialThickening.surjective_functor_map_app`: the simplicial functor of an
  order embedding is surjective on the mapping simplicial sets of the intervals in its image.
* `CategoryTheory.SimplicialCopresheaf.mono_elementsπ`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5 and §2.2.1.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory
  Simplicial Opposite SimplicialNerve

universe w v u

namespace CategoryTheory.SimplicialThickening

variable {J K : Type u} [LinearOrder J] [LinearOrder K]

/-- The simplicial functor of an injective monotone map `f` is surjective on the simplices of the
mapping simplicial set from `i` to `j` if the interval from `f i` to `f j` is in the image. -/
theorem surjective_functor_map_app (f : K →o J) (hf : Function.Injective f)
    (i j : SimplicialThickening K) (h : Set.Icc (f i.as) (f j.as) ⊆ Set.range f)
    (n : SimplexCategoryᵒᵖ) : Function.Surjective (((functor f).map i j).app n) := by
  intro x
  let x' : ComposableArrows (Path (f i.as) (f j.as)) n.unop.len := x
  have hf' := f.monotone.strictMono_of_injective hf
  let y : ComposableArrows (Path i.as j.as) n.unop.len := chainMk
    (fun t ↦ { I := f ⁻¹' (x'.obj t).I
               left := (x'.obj t).left
               right := (x'.obj t).right
               left_le k hk := hf'.le_iff_le.1 ((x'.obj t).left_le _ hk)
               le_right k hk := hf'.le_iff_le.1 ((x'.obj t).le_right _ hk) })
    fun _ _ hst ↦ Set.preimage_mono (monotone_chain x' hst)
  refine ⟨y, nerve.ext_of_isThin (C := Path (f i.as) (f j.as)) (funext fun t ↦ Path.ext ?_)⟩
  refine (congrArg (fun p : Path i.as j.as ↦ f '' p.I) (chainMk_obj _ _ t)).trans ?_
  exact Set.image_preimage_eq_of_subset fun k hk ↦
    h ⟨(x'.obj t).left_le k hk, (x'.obj t).le_right k hk⟩

end CategoryTheory.SimplicialThickening

namespace CategoryTheory.SimplicialCopresheaf

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {P : SimplicialCopresheaf C}

private lemma subsingleton_hom (hP : ∀ (X : C) {A : SSet.{v}} (f g : A ⟶ P.obj X), f = g)
    {x : Collage P} (hx : x = Collage.conePt P) (y : Collage P) {A : SSet.{v}}
    (f g : A ⟶ (x ⟶[SSet] y)) : f = g := by
  subst hx
  rcases y with _ | Y
  · exact toUnit_unique _ _
  · exact hP Y f g

/-- Two simplices of the simplicial nerve of the collage of a subterminal copresheaf whose first
vertex is the cone point agree when their faces opposite to it do. -/
private lemma eq_of_δ_zero_eq (hP : ∀ (X : C) {A : SSet.{v}} (f g : A ⟶ P.obj X), f = g) {n : ℕ}
    {F G : (SimplicialNerve (Collage P)) _⦋n + 1⦌} (hF : F.obj ⟨⟨0⟩⟩ = Collage.conePt P)
    (hG : G.obj ⟨⟨0⟩⟩ = Collage.conePt P)
    (h : (SimplicialNerve (Collage P)).δ 0 F = (SimplicialNerve (Collage P)).δ 0 G) : F = G := by
  have hobj : F.obj = G.obj := by
    funext ⟨⟨i⟩⟩
    induction i using Fin.cases with
    | zero => exact hF.trans hG.symm
    | succ i =>
      have := congrArg (fun H ↦ H.obj ⟨⟨i⟩⟩) h
      simp only [SimplicialObject.δ, map_apply_obj] at this
      exact this
  rw [SimplicialObject.δ, map_apply, map_apply] at h
  obtain ⟨o, m, hm₁, hm₂⟩ := F
  obtain ⟨o', m', hm₁', hm₂'⟩ := G
  obtain rfl : o = o' := hobj
  have key := eq_of_heq (EnrichedFunctor.mk.inj h).2
  obtain rfl : m = m' := by
    funext ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
    induction i using Fin.cases with
    | zero => exact subsingleton_hom hP hF _ _ _
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        ext q s
        have : (⟨i.succ⟩ : ULift.{v} (Fin (n + 2))) ≤ ⟨0⟩ := SimplicialThickening.Path.le
          ((s : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0)
        exact absurd (show i.succ ≤ 0 from this) (Fin.succ_pos i).not_ge
      | succ j =>
        ext q s
        obtain ⟨s, rfl⟩ := SimplicialThickening.surjective_functor_map_app
          (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.uliftMap
          (ULift.map_injective.2 (Fin.succAbove_right_injective (p := (0 : Fin (n + 2)))))
          ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
          (fun k hk ↦
            OrderHom.mem_range_uliftMap_iff.2 (Fin.exists_succAbove_eq
              (y := (0 : Fin (n + 2))) (x := k.down) fun h₀ ↦ by
                have : i.succ ≤ k.down := hk.1
                rw [h₀] at this
                exact absurd this (Fin.succ_pos i).not_ge)) q s
        exact congrArg (fun φ ↦ φ.app q s) (congrFun (congrFun key ⟨⟨i⟩⟩) ⟨⟨j⟩⟩)
  rfl

/-- **The elements of a subterminal copresheaf embed into the simplicial nerve.** -/
theorem mono_elementsπ (hP : ∀ (X : C) {A : SSet.{v}} (f g : A ⟶ P.obj X), f = g) :
    Mono P.elementsπ := by
  have key (n : ℕ) (f g : Δ[n] ⟶ P.elements) (h : f ≫ P.elementsπ = g ≫ P.elementsπ) : f = g := by
    refine P.isPullback_elements.hom_ext (coslice.hom_ext ?_) h
    rw [← cancel_epi (join.coneIso n).inv]
    apply SSet.yonedaEquiv.injective
    have h₀ (f : Δ[n] ⟶ P.elements) : (SSet.yonedaEquiv ((join.coneIso n).inv ≫
        (coslice.homEquiv (f ≫ P.elementsι)).val)).obj ⟨⟨0⟩⟩ = Collage.conePt P := by
      have := (SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)
        ((join.coneIso n).inv ≫ (coslice.homEquiv (f ≫ P.elementsι)).val))
      rw [join.const_zero_comp_coneIso_inv_assoc, (coslice.homEquiv _).property] at this
      replace this := this.trans ((congrArg SSet.yonedaEquiv P.coneMap_eq).trans
        (Equiv.apply_symm_apply _ _))
      rw [Equiv.eq_symm_apply, vertexEquiv_apply, map_apply_obj] at this
      exact this
    refine eq_of_δ_zero_eq hP (h₀ f) (h₀ g) ?_
    have h₁ (f : Δ[n] ⟶ P.elements) : (SimplicialNerve (Collage P)).δ 0 (SSet.yonedaEquiv
        ((join.coneIso n).inv ≫ (coslice.homEquiv (f ≫ P.elementsι)).val)) =
          SSet.yonedaEquiv ((f ≫ P.elementsπ) ≫ simplicialNerveMap P.collageι) := by
      refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ 0) _).trans (congrArg _ ?_)
      refine (join.δ_zero_comp_coneIso_inv_assoc _).trans ?_
      rw [← coslice.comp_π, Category.assoc, Category.assoc, P.isPullback_elements.w]
    rw [h₁, h₁, h]
  refine ⟨fun {T} f g h ↦ ?_⟩
  ext ⟨⟨n⟩⟩ t
  have := key n (SSet.yonedaEquiv.symm t ≫ f) (SSet.yonedaEquiv.symm t ≫ g) (by
    rw [Category.assoc, h, Category.assoc])
  simpa [SSet.yonedaEquiv_comp] using congrArg SSet.yonedaEquiv this

end CategoryTheory.SimplicialCopresheaf
