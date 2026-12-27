/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Retract

import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Presentable.Retracts

/-!
# Left exactness of a functor tested on a finitely presentable generator

Let `F : C ⥤ D` be a colimit-preserving functor between abelian categories, where filtered
colimits in `D` are exact, and let `G` be a finitely presentable object of `C` such that every
object is a quotient of a coproduct of copies of `G`. Suppose moreover that every finite coproduct
of copies of `G` is a retract of `G`.
Then `F` is exact as soon as it preserves the exactness of `ker f ⟶ G ⟶ G` for all endomorphisms
`f` of `G` (`CategoryTheory.Functor.preservesFiniteLimits_of_exact_endomorphisms`).

For the tensor product with a module over a ring this is the equational criterion for flatness.
The proof first extends the exactness of `F` on `ker f ⟶ X ⟶ Y` from `X = Y = G` to all
coproducts of copies of `G`: a map out of a coproduct is the filtered colimit of its restrictions
to finite subcoproducts, and each restriction factors through a finite subcoproduct of the target.
A monomorphism `A ⟶ B` is then covered by a map between coproducts of copies of `G`.

## References

* [Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK).
-/

public section

universe w

namespace CategoryTheory.Functor

open Limits CoproductsFromFiniteFiltered

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive]

/-- The functor `F` preserves the exactness of `ker f ⟶ X ⟶ Y`. -/
private abbrev KernelExact {X Y : C} (f : X ⟶ Y) : Prop :=
  ((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map F).Exact

variable {F}

private lemma KernelExact.lift {X Y : C} {f : X ⟶ Y} (h : F.KernelExact f) {A : D}
    (x : A ⟶ F.obj X) (hx : x ≫ F.map f = 0) :
    ∃ (A' : D) (π : A' ⟶ A) (_ : Epi π) (y : A' ⟶ F.obj (Limits.kernel f)),
      π ≫ x = y ≫ F.map (kernel.ι f) :=
  h.exact_up_to_refinements x hx

private lemma KernelExact.of_forall {X Y : C} {f : X ⟶ Y}
    (h : ∀ (A : D) (x : A ⟶ F.obj X), x ≫ F.map f = 0 →
      ∃ (A' : D) (π : A' ⟶ A) (_ : Epi π) (y : A' ⟶ F.obj (Limits.kernel f)),
        π ≫ x = y ≫ F.map (kernel.ι f)) : F.KernelExact f :=
  (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun A x hx ↦ h A x hx

/-- Exactness on the kernel of `f` implies exactness on the kernel of `f ≫ j` for a split
monomorphism `j`. -/
private lemma KernelExact.comp_isSplitMono {X Y Z : C} {f : X ⟶ Y} (h : F.KernelExact f)
    (j : Y ⟶ Z) [IsSplitMono j] : F.KernelExact (f ≫ j) := by
  refine KernelExact.of_forall fun A x hx ↦ ?_
  obtain ⟨A', π, hπ, y, hy⟩ := h.lift x (by
    rw [← cancel_mono (F.map j), Category.assoc, ← F.map_comp, hx, zero_comp])
  exact ⟨A', π, hπ, y ≫ F.map (kernel.lift _ (kernel.ι f) (by simp)), by
    rw [hy, Category.assoc, ← F.map_comp, kernel.lift_ι]⟩

/-- Exactness on the kernel of `f ≫ j` implies exactness on the kernel of `f` for a
monomorphism `j`. -/
private lemma KernelExact.of_comp_mono {X Y Z : C} {f : X ⟶ Y} (j : Y ⟶ Z) [Mono j]
    (h : F.KernelExact (f ≫ j)) : F.KernelExact f := by
  refine KernelExact.of_forall fun A x hx ↦ ?_
  obtain ⟨A', π, hπ, y, hy⟩ := h.lift x (by rw [F.map_comp, reassoc_of% hx, zero_comp])
  exact ⟨A', π, hπ, y ≫ F.map (kernel.lift _ (kernel.ι (f ≫ j)) (by
    rw [← cancel_mono j, Category.assoc, kernel.condition, zero_comp])), by
    rw [hy, Category.assoc, ← F.map_comp, kernel.lift_ι]⟩

/-- Exactness on kernels passes to retracts of the source. -/
private lemma KernelExact.of_retract {X X' Y : C} (r : Retract X X') {f : X ⟶ Y}
    (h : F.KernelExact (r.r ≫ f)) : F.KernelExact f := by
  refine KernelExact.of_forall fun A x hx ↦ ?_
  obtain ⟨A', π, hπ, y, hy⟩ := h.lift (x ≫ F.map r.i) (by
    rw [Category.assoc, ← F.map_comp, r.retract_assoc, hx])
  refine ⟨A', π, hπ, y ≫ F.map (kernel.lift _ (kernel.ι _ ≫ r.r) (by simp)), ?_⟩
  rw [Category.assoc, ← F.map_comp, kernel.lift_ι, F.map_comp, ← reassoc_of% hy, ← F.map_comp,
    r.retract, F.map_id, Category.comp_id]

/-- Exactness on kernels passes to filtered colimits of the source. -/
private lemma KernelExact.of_isColimit {J : Type*} [Category* J] [HasColimitsOfShape J D]
    [HasExactColimitsOfShape J D] {K : J ⥤ C} {c : Cocone K}
    (hc : IsColimit (F.mapCocone c)) [IsConnected J] {Y : C} (f : c.pt ⟶ Y)
    (h : ∀ j, F.KernelExact (c.ι.app j ≫ f)) : F.KernelExact f := by
  let φ : K ⋙ F ⟶ (Functor.const J).obj (F.obj Y) :=
    { app j := F.map (c.ι.app j ≫ f)
      naturality i j a := by
        dsimp
        rw [← F.map_comp, c.w_assoc, Category.comp_id] }
  let S : ShortComplex (J ⥤ D) := .mk (kernel.ι φ) φ (kernel.condition φ)
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel φ)
  let g : colimit S.X₁ ⟶ F.obj c.pt := colimit.desc S.X₁ ⟨_, S.f ≫ (F.mapCocone c).ι⟩
  have hg (j : J) : colimit.ι S.X₁ j ≫ g = S.f.app j ≫ F.map (c.ι.app j) := colimit.ι_desc _ _
  have hex := colim.exact_mapShortComplex hS (colimit.isColimit S.X₁) hc
    (isColimitConstCocone J (F.obj Y)) g (F.map f) hg fun j ↦ by
      dsimp [S, φ]
      rw [F.map_comp, Category.comp_id]
  -- The colimit of the kernels lands in the image of `F (ker f)`.
  have hq : g ≫ cokernel.π (F.map (kernel.ι f)) = 0 := by
    refine colimit.hom_ext fun j ↦ ?_
    rw [reassoc_of% (hg j), comp_zero]
    obtain ⟨A', π, hπ, y, hy⟩ := (h j).lift (S.f.app j)
      (by exact (NatTrans.comp_app _ _ _).symm.trans (congrArg (·.app j) S.zero))
    rw [← cancel_epi π, reassoc_of% hy, comp_zero]
    have hk : kernel.ι (c.ι.app j ≫ f) ≫ c.ι.app j =
        kernel.lift f (kernel.ι (c.ι.app j ≫ f) ≫ c.ι.app j) (by simp) ≫ kernel.ι f := by simp
    rw [← F.map_comp_assoc, hk, F.map_comp_assoc, cokernel.condition, comp_zero, comp_zero]
  refine KernelExact.of_forall fun A x hx ↦ ?_
  obtain ⟨A₁, π₁, hπ₁, y, hy⟩ := hex.exact_up_to_refinements x hx
  obtain ⟨A₂, π₂, hπ₂, z, hz⟩ := (CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (cokernelIsCokernel (F.map (kernel.ι f))) (π₁ ≫ x)).1 (by
      exact (congrArg (· ≫ _) hy).trans ((Category.assoc _ _ _).trans
        ((congrArg (y ≫ ·) hq).trans comp_zero)))
  exact ⟨A₂, π₂ ≫ π₁, epi_comp _ _, z, by rw [Category.assoc, hz]⟩

/-- A right exact functor which is exact on the kernels of a covering family of maps preserves
monomorphisms. -/
private lemma preservesMonomorphisms_of_kernelExact [PreservesFiniteColimits F]
    (Q : ObjectProperty C) (hQ : ∀ X, ∃ (P : C) (p : P ⟶ X), Q P ∧ Epi p)
    (h : ∀ ⦃P₁ P₀ : C⦄ (f : P₁ ⟶ P₀), Q P₁ → Q P₀ → F.KernelExact f) :
    F.PreservesMonomorphisms where
  preserves {A B} i _ := by
    obtain ⟨P₀, p₀, hP₀, _⟩ := hQ B
    obtain ⟨P₁, p₁, hP₁, _⟩ := hQ (pullback i p₀)
    let a : P₁ ⟶ A := p₁ ≫ pullback.fst i p₀
    let d : P₁ ⟶ P₀ := p₁ ≫ pullback.snd i p₀
    have had : a ≫ i = d ≫ p₀ := by simp [a, d, pullback.condition]
    have hk : kernel.ι d ≫ a = 0 := by
      rw [← cancel_mono i, Category.assoc, had, kernel.condition_assoc, zero_comp, zero_comp]
    -- The kernel of `p₀` is covered by the part of `P₁` on which `a` vanishes.
    let l : Limits.kernel p₀ ⟶ pullback i p₀ := pullback.lift 0 (kernel.ι p₀) (by simp)
    have hl₁ : pullback.fst p₁ l ≫ a = 0 := by
      dsimp only [a]
      rw [pullback.condition_assoc, pullback.lift_fst, comp_zero]
    have hl₂ : pullback.fst p₁ l ≫ d = pullback.snd p₁ l ≫ kernel.ι p₀ := by
      dsimp only [d]
      rw [pullback.condition_assoc, pullback.lift_snd]
    refine Preadditive.mono_of_cancel_zero _ fun {Z} x hx ↦ ?_
    obtain ⟨Z₁, π₁, _, x₁, hx₁⟩ := surjective_up_to_refinements_of_epi (F.map a) x
    have h₁ : (x₁ ≫ F.map d) ≫ F.map p₀ = 0 := by
      rw [Category.assoc, ← F.map_comp, ← had, F.map_comp, ← reassoc_of% hx₁, hx, comp_zero]
    have hex : (ShortComplex.mk _ _ (kernel.condition p₀)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p₀)
    obtain ⟨Z₂, π₂, _, z, (hz : π₂ ≫ x₁ ≫ F.map d = z ≫ F.map (kernel.ι p₀))⟩ :=
      (hex.map_of_epi_of_preservesCokernel F ‹_› inferInstance).exact_up_to_refinements _ h₁
    obtain ⟨Z₃, π₃, _, w, hw⟩ :=
      surjective_up_to_refinements_of_epi (F.map (pullback.snd p₁ l)) z
    obtain ⟨Z₄, π₄, _, y, hy⟩ := (h d hP₁ hP₀).lift
      (π₃ ≫ π₂ ≫ x₁ - w ≫ F.map (pullback.fst p₁ l)) (by
        rw [Preadditive.sub_comp, sub_eq_zero]
        simp only [Category.assoc]
        rw [hz, reassoc_of% hw, ← F.map_comp, ← F.map_comp, hl₂])
    have h₂ : (π₃ ≫ π₂ ≫ x₁ - w ≫ F.map (pullback.fst p₁ l)) ≫ F.map a = 0 := by
      rw [← cancel_epi π₄, reassoc_of% hy, ← F.map_comp, hk, F.map_zero, comp_zero, comp_zero]
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc, ← F.map_comp, hl₁,
      F.map_zero, comp_zero, sub_zero, ← hx₁] at h₂
    rw [← cancel_epi π₁, ← cancel_epi π₂, ← cancel_epi π₃, h₂]
    simp

attribute [local instance] Cardinal.fact_isRegular_aleph0 IsFiltered.isConnected in
/-- **Left exactness on a finitely presentable generator.** Let `F` be a colimit-preserving functor
into an abelian category with exact filtered colimits, and let `G` be a finitely presentable object
such that every object is a quotient of a coproduct of copies of `G`, and every finite coproduct of
copies of `G` is a retract of `G`. If `F` preserves the exactness of `ker f ⟶ G ⟶ G` for every
endomorphism `f` of `G`, then `F` is left exact. -/
theorem preservesFiniteLimits_of_exact_endomorphisms [HasCoproducts.{w} C]
    [HasFilteredColimitsOfSize.{w, w} C] [HasFilteredColimitsOfSize.{w, w} D]
    [AB5OfSize.{w, w} D] (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    [PreservesFilteredColimitsOfSize.{w, w} F] (G : C) [IsFinitelyPresentable.{w} G]
    (hG : ∀ X : C, ∃ (J : Type w) (p : (∐ fun _ : J ↦ G) ⟶ X), Epi p)
    (hr : ∀ (J : Type w) [Finite J], Nonempty (Retract (∐ fun _ : J ↦ G) G))
    (h : ∀ f : G ⟶ G, ((ShortComplex.mk (kernel.ι f) f (kernel.condition f)).map F).Exact) :
    PreservesFiniteLimits F := by
  classical
  have (J : Type w) : IsCardinalFiltered (Finset (Discrete J)) Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff _).2 inferInstance
  let i {J : Type w} (S : Finset (Discrete J)) : (∐ fun _ : S ↦ G) ⟶ ∐ fun _ : J ↦ G :=
    Sigma.desc fun s ↦ Sigma.ι (fun _ : J ↦ G) s.val.as
  have hi {J : Type w} (S : Finset (Discrete J)) : IsSplitMono (i S) := .mk'
    { retraction := Sigma.desc fun j ↦ if hj : ⟨j⟩ ∈ S then
        Sigma.ι (fun _ : S ↦ G) ⟨⟨j⟩, hj⟩ else 0
      id := Sigma.hom_ext _ _ fun s ↦ by simp [i] }
  have key (J₁ J₀ : Type w) (f : (∐ fun _ : J₁ ↦ G) ⟶ ∐ fun _ : J₀ ↦ G) : F.KernelExact f := by
    refine KernelExact.of_isColimit (isColimitOfPreserves F
      (isColimitFiniteSubproductsCocone fun _ : J₁ ↦ G)) f fun S₁ ↦ ?_
    obtain ⟨r₁⟩ := hr S₁
    have := r₁.isCardinalPresentable Cardinal.aleph0.{w}
    -- The restriction to a finite subcoproduct factors through a finite subcoproduct.
    obtain ⟨S₀, f₀, hf₀⟩ : ∃ (S₀ : Finset (Discrete J₀))
        (f₀ : (∐ fun _ : S₁ ↦ G) ⟶ ∐ fun _ : S₀ ↦ G), f₀ ≫ i S₀ = i S₁ ≫ f :=
      IsCardinalPresentable.exists_hom_of_isColimit Cardinal.aleph0.{w}
        (isColimitFiniteSubproductsCocone fun _ : J₀ ↦ G) (i S₁ ≫ f)
    obtain ⟨r₀⟩ := hr S₀
    have : IsSplitMono r₀.i := .mk' { retraction := r₀.r, id := r₀.retract }
    have h₀ : F.KernelExact f₀ := KernelExact.of_retract r₁ <|
      KernelExact.of_comp_mono r₀.i (h ((r₁.r ≫ f₀) ≫ r₀.i))
    have h₁ : F.KernelExact (i S₁ ≫ f) := hf₀ ▸ h₀.comp_isSplitMono (i S₀)
    exact h₁
  have : F.PreservesMonomorphisms := preservesMonomorphisms_of_kernelExact
    (fun X ↦ ∃ J : Type w, Nonempty (X ≅ ∐ fun _ : J ↦ G))
    (fun X ↦ by obtain ⟨J, p, hp⟩ := hG X; exact ⟨_, p, ⟨J, ⟨Iso.refl _⟩⟩, hp⟩)
    (by
      rintro P₁ P₀ f ⟨J₁, ⟨e₁⟩⟩ ⟨J₀, ⟨e₀⟩⟩
      have := key J₁ J₀ (e₁.inv ≫ f ≫ e₀.hom)
      refine KernelExact.of_retract (Retract.ofIso e₁) ?_
      have := this.comp_isSplitMono e₀.inv
      simpa [Retract.ofIso] using this)
  have hF : PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
    ((exact_tfae F).out 1 4).1 fun S hS ↦ ?_
  · exact hF.1
  have := hS.mono_f
  have := hS.epi_g
  exact
    { exact := hS.exact.map_of_epi_of_preservesCokernel F ‹_› inferInstance
      mono_f := inferInstanceAs (Mono (F.map S.f))
      epi_g := inferInstanceAs (Epi (F.map S.g)) }

end CategoryTheory.Functor
