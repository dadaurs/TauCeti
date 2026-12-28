/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
public import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Extension
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Representable
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.TwistedArrow.Op

/-!
# The Yoneda embedding of a small quasicategory

Let `A` be a small quasicategory. The left fibration `twistedArrow A ⟶ Aᵒᵖ ⊗ A` has small fibres and
is therefore classified by a map `SSet.homFunctor A : Aᵒᵖ ⊗ A ⟶ smallSpaces`. The curried map is the
Yoneda embedding `SSet.yonedaEmbedding A` of `A` in the simplicial set
`SSet.presheaves A = Fun(Aᵒᵖ, smallSpaces)` of presheaves of spaces on `A`.

## Main results

* `SSet.yonedaEmbedding.exists_isInitialVertex`: the presheaf represented by `a` corepresents the
  evaluation of presheaves at `a`.
* `SSet.yonedaEmbedding.isWeakHomotopyEquivalence_map`: the Yoneda embedding is fully faithful.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.1.3.1 and Lemma 5.1.5.2.
* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 5.8.13.
-/

public section

universe w

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace SSet

open smallSpaces

/-- The simplicial set of presheaves of spaces on `A`. -/
noncomputable abbrev presheaves (A : SSet.{w + 1}) : SSet.{w + 1} :=
  (ihom A.op).obj smallSpaces.{w}

variable (A : SSet.{w + 1}) [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]

omit [Quasicategory A] in
private lemma hasSmallFibers_twistedArrow_proj : HasSmallFibers.{w} (twistedArrow.proj A) := by
  have := small_obj_of_small_sigma.{w} A
  have (n : ℕ) : Small.{w} ((twistedArrow A) _⦋n⦌) := this (2 * n + 1)
  exact .of_small _

private lemma exists_homFunctor : ∃ (ψ : A.op ⊗ A ⟶ smallSpaces.{w})
    (e : twistedArrow A ≅ (fibration ψ).total), e.hom ≫ (fibration ψ).proj = twistedArrow.proj A :=
  have := hasSmallFibers_twistedArrow_proj A
  exists_classify (twistedArrow.proj A)

/-- The functor of maps in a small quasicategory: a map which classifies the left fibration
`twistedArrow A ⟶ Aᵒᵖ ⊗ A`. -/
noncomputable def homFunctor : A.op ⊗ A ⟶ smallSpaces.{w} := (exists_homFunctor A).choose

/-- The left fibration classified by `homFunctor A` is the twisted arrow simplicial set. -/
noncomputable def homFunctorIso : twistedArrow A ≅ (fibration (homFunctor A)).total :=
  (exists_homFunctor A).choose_spec.choose

@[reassoc (attr := simp)]
lemma homFunctorIso_hom_proj :
    (homFunctorIso A).hom ≫ (fibration (homFunctor A)).proj = twistedArrow.proj A :=
  (exists_homFunctor A).choose_spec.choose_spec

/-- **The Yoneda embedding** of a small quasicategory in its presheaves of spaces. -/
noncomputable def yonedaEmbedding : A ⟶ presheaves A := curry (homFunctor A)

namespace yonedaEmbedding

variable {A}

lemma comp_eq_curry {K : SSet.{w + 1}} (r : K ⟶ A) :
    r ≫ yonedaEmbedding A = curry (A.op ◁ r ≫ homFunctor A) :=
  (curry_natural_left _ _).symm

@[reassoc]
lemma comp_evalAt (a : A.op _⦋0⦌) :
    yonedaEmbedding A ≫ evalAt a smallSpaces.{w} = lift (const a) (𝟙 A) ≫ homFunctor A :=
  curry_evalAt _ _

/-- The vertex `yonedaEmbedding A a` is the map `Hom(-, a)`. -/
lemma yonedaEmbedding_app (a : A _⦋0⦌) : (yonedaEmbedding A).app _ a =
    (ihomObj₀Equiv A.op smallSpaces.{w}).symm (lift (𝟙 A.op) (const a) ≫ homFunctor A) := by
  apply yonedaEquiv.symm.injective
  have h : fst A.op Δ[0] ≫ lift (𝟙 A.op) (const a) = A.op ◁ (const a : Δ[0] ⟶ A) := by
    ext1 <;> simp [comp_const]
  rw [yonedaEquiv_symm_ihomObj₀Equiv_symm, reassoc_of% h, curry_natural_left, yonedaEquiv_symm_zero,
    ← const_comp]
  rfl

/-- The identity of `a` is an initial vertex of the elements of the restriction of `Hom(a, -)` to
`A`, of the elements of evaluation at `a` on presheaves, and of the elements of `Hom(-, a)`. -/
private lemma exists_isInitialVertex_aux (a : A _⦋0⦌) :
    ∃ e : ((fibration (lift (const (opObjEquiv.symm a)) (𝟙 A) ≫ homFunctor A)).total : SSet) _⦋0⦌,
      (fibration _).proj.app _ e = a ∧ IsInitialVertex e ∧
      IsInitialVertex
        ((totalMap (yonedaEmbedding A) _ (comp_evalAt (opObjEquiv.symm a))).app _ e) ∧
      ∃ r : ((fibration (lift (𝟙 A.op) (const a) ≫ homFunctor A)).total : SSet) _⦋0⦌,
        (fibration _).proj.app _ r = opObjEquiv.symm a ∧ IsInitialVertex r := by
  -- The identity of `a`, as a vertex of the total space.
  let i : (twistedArrow A) _⦋0⦌ := twistedArrow.idVertex a
  have hi : (twistedArrow.proj A).app _ i = (opObjEquiv.symm a, a) :=
    twistedArrow.proj_app_idVertex a
  let v := (homFunctorIso A).hom.app _ i
  have hv : (fibration (homFunctor A)).proj.app _ v = (opObjEquiv.symm a, a) :=
    congr($(homFunctorIso_hom_proj A).app _ i).trans hi
  have hc {W Y : SSet.{w + 1}} (x : Y _⦋0⦌) (z : W _⦋0⦌) : x = (const x : W ⟶ Y).app _ z :=
    (congrArg Prod.snd (lift_id_const_app_zero x z)).symm
  have ev {A₁ A₂ A₃ A₄ : SSet.{w + 1}} {f₁ : A₁ ⟶ A₂} {f₂ : A₁ ⟶ A₃} {f₃ : A₂ ⟶ A₄} {f₄ : A₃ ⟶ A₄}
      (h : IsPullback f₁ f₂ f₃ f₄) (n) := (Limits.Types.isPullback_iff _ _ _ _).1
    (h.map ((CategoryTheory.evaluation _ _).obj n))
  have sq₁ := isPullback_totalMap (lift (const (opObjEquiv.symm a)) (𝟙 A)) (homFunctor A) rfl
  have sq₂ := isPullback_totalMap (lift (𝟙 A.op) (const a)) (homFunctor A) rfl
  obtain ⟨(e : ((fibration (lift (const (opObjEquiv.symm a)) (𝟙 A) ≫
    homFunctor A)).total : SSet) _⦋0⦌), he, he'⟩ := (ev sq₁ (op ⦋0⦌)).2.2 v a
    (hv.trans (Prod.ext (hc _ _) rfl))
  obtain ⟨(r : ((fibration (lift (𝟙 A.op) (const a) ≫ homFunctor A)).total : SSet) _⦋0⦌), hr,
    hr'⟩ := (ev sq₂ (op ⦋0⦌)).2.2 v (opObjEquiv.symm a)
    (hv.trans (Prod.ext rfl (hc _ _)))
  have hiso : IsPullback (homFunctorIso A).inv (fibration (homFunctor A)).proj
      (twistedArrow.proj A) (𝟙 _) := .of_horiz_isIso ⟨by simp [← homFunctorIso_hom_proj]⟩
  have hinv (x : ((fibration (homFunctor A)).total : SSet) _⦋0⦌) (hx : x = v) :
      (homFunctorIso A).inv.app _ x = i := by
    rw [hx]
    exact congr($((homFunctorIso A).hom_inv_id).app _ i)
  have hr₀ : IsInitialVertex r := by
    have := sq₂.paste_horiz hiso
    rw [Category.comp_id] at this
    exact twistedArrow.isInitialVertex_of_isPullback_right this
      (congrArg twistedArrow.objEquiv (hinv _ hr))
  refine ⟨e, he', ?_, ?_, r, hr', hr₀⟩
  · have := sq₁.paste_horiz hiso
    rw [Category.comp_id] at this
    refine twistedArrow.isInitialVertex_of_isPullback_left this
      (congrArg twistedArrow.objEquiv (hinv _ he))
  · refine isInitialVertex_of_isInitialVertex _ _ hr₀ hr' ?_ ?_
    · refine congr($(totalMap_proj (yonedaEmbedding A) _
        (comp_evalAt (opObjEquiv.symm a))).app _ e).trans
        ((congrArg ((yonedaEmbedding A).app _) he').trans ?_)
      exact yonedaEmbedding_app a
    · exact (congrArg (fun x ↦ x.val.2) he).trans
        (congrArg (fun x ↦ x.val.2) hr).symm

/-- The left fibration classified by `Hom(a, -)` has an initial vertex over `a`. -/
theorem exists_isInitialVertex_homFunctor_left (a : A _⦋0⦌) :
    ∃ e : ((fibration (lift (const (opObjEquiv.symm a)) (𝟙 A) ≫ homFunctor A)).total : SSet) _⦋0⦌,
      (fibration _).proj.app _ e = a ∧ IsInitialVertex e := by
  obtain ⟨e, he, he', -⟩ := exists_isInitialVertex_aux a
  exact ⟨e, he, he'⟩

/-- The left fibration classified by `Hom(-, a)` has an initial vertex over `a`. -/
theorem exists_isInitialVertex_homFunctor_right (a : A _⦋0⦌) :
    ∃ r : ((fibration (lift (𝟙 A.op) (const a) ≫ homFunctor A)).total : SSet) _⦋0⦌,
      (fibration _).proj.app _ r = opObjEquiv.symm a ∧ IsInitialVertex r := by
  obtain ⟨-, -, -, -, h⟩ := exists_isInitialVertex_aux a
  exact h

/-- **The Yoneda lemma.** The presheaf represented by a vertex `a` of `A` corepresents evaluation at
`a`: it underlies an initial vertex of the left fibration over the presheaves of spaces which is
classified by evaluation at `a`. -/
theorem exists_isInitialVertex (a : A _⦋0⦌) :
    ∃ v : ((fibration (evalAt (opObjEquiv.symm a) smallSpaces.{w})).total : SSet) _⦋0⦌,
      (fibration _).proj.app _ v = (yonedaEmbedding A).app _ a ∧ IsInitialVertex v := by
  obtain ⟨e, he, -, he', -⟩ := exists_isInitialVertex_aux a
  refine ⟨_, ?_, he'⟩
  exact congr($(totalMap_proj (yonedaEmbedding A) _
    (comp_evalAt (opObjEquiv.symm a))).app _ e).trans (congrArg ((yonedaEmbedding A).app _) he)

/-- **The Yoneda embedding is fully faithful.** -/
theorem isWeakHomotopyEquivalence_map (a b : A _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map a b (yonedaEmbedding A)) := by
  obtain ⟨e, he, h₁, h₂, -⟩ := exists_isInitialVertex_aux a
  exact rightMappingSpace.isWeakHomotopyEquivalence_map_of_isInitialVertex
    (isPullback_totalMap _ _ _) h₁ h₂ he b

end yonedaEmbedding

end SSet
