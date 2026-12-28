/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushoutBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.IsBaseChange
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCartesian
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian

/-!
# Base change for contravariant families

Let `q : Y ⟶ T.op` be a coCartesian fibration over the opposite of a quasicategory. It gives every
object `x` of `T` a quasicategory `q⁻¹(x)` and every edge `f : x ⟶ y` a functor
`f^* : q⁻¹(y) ⟶ q⁻¹(x)`. A Cartesian lift of `f` is a value of a right adjoint of `f^*`. We say that
`f` satisfies base change along `g` if the right adjoints of `f^*` and of its base change along `g`
commute with `g^*` and its base change (`SSet.SatisfiesPullbackBaseChange`).

This file translates the results on pushout squares in the base to pullback squares in `T`: base
change is stable under composition in `f` and in `g`, and the existence of the right adjoint and
base change can be checked on components if `q` satisfies the Segal condition.

## Main results

* `SSet.SatisfiesPullbackBaseChange.comp_left`, `SSet.SatisfiesPullbackBaseChange.comp_right`:
  composition in the two variables.
* `SSet.SatisfiesPullbackBaseChange.of_isSegalFamily`: detection on components in the second
  variable.
* `SSet.hasCartesianLifts_of_isSegalFamily`, `SSet.satisfiesPullbackBaseChange_of_isSegalFamily`:
  existence of the right adjoint, and base change to the components.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

variable {T Y : SSet.{u}}

/-- The opposite of an equivalence is an equivalence. -/
lemma Edge.IsEquivalence.op {x y : T _⦋0⦌} {f : T.Edge x y} (hf : f.IsEquivalence) :
    f.op.IsEquivalence :=
  have I := hf.invStruct
  InvStruct.isEquivalence
    { inv := I.inv.op
      homInvId := I.invHomId.op.ofEq rfl rfl (by simp)
      invHomId := I.homInvId.op.ofEq rfl rfl (by simp) }

/-- The square in the opposite simplicial set with both directions reversed. -/
noncomputable def opSquare (σ : Δ[1] ⊗ Δ[1] ⟶ T) : Δ[1] ⊗ Δ[1] ⟶ T.op :=
  (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ

lemma opSquare_eq (σ : Δ[1] ⊗ Δ[1] ⟶ T) :
    opSquare σ = (prodStdSimplex.opIso 1 1).inv ≫ opFunctor.map σ :=
  (rfl)

@[simp]
lemma edgeFst_opSquare_edge (σ : Δ[1] ⊗ Δ[1] ⟶ T) (b : Fin 2) :
    (square.edgeFst (opSquare σ) b).edge = opObjEquiv.symm (square.edgeFst σ b.rev).edge :=
  square.edgeFst_opIso_inv_comp_edge σ b

@[simp]
lemma edgeSnd_opSquare_edge (σ : Δ[1] ⊗ Δ[1] ⟶ T) (b : Fin 2) :
    (square.edgeSnd (opSquare σ) b).edge = opObjEquiv.symm (square.edgeSnd σ b.rev).edge := by
  have h : (prodStdSimplex.opIso.{u} 1 1).inv ≫ opFunctor.map (β_ (Δ[1] : SSet.{u}) Δ[1]).hom =
      (β_ _ _).hom ≫ (prodStdSimplex.opIso 1 1).inv := by
    apply (cancel_mono (prodStdSimplex.opIso 1 1).hom).1
    apply CartesianMonoidalCategory.hom_ext
    · simp [← Functor.map_comp_assoc]
    · simp [← Functor.map_comp_assoc]
  rw [← square.edgeFst_flip_edge, opSquare, ← Category.assoc, ← h, Category.assoc,
    ← Functor.map_comp]
  exact (square.edgeFst_opIso_inv_comp_edge _ b).trans
    (congrArg _ (square.edgeFst_flip_edge σ b.rev))

lemma IsPullbackSquare.isPushoutSquare_opSquare {σ : Δ[1] ⊗ Δ[1] ⟶ T} (h : IsPullbackSquare σ) :
    IsPushoutSquare (opSquare σ) :=
  (square.isPullbackSquare_iff_isPushoutSquare_op σ).1 h

/-- The right adjoint of pullback along `f` commutes with pullback along `g`. -/
def SatisfiesPullbackBaseChange (q : Y ⟶ T.op) (f g : T _⦋1⦌) : Prop :=
  SatisfiesBaseChange q (opObjEquiv.symm f) (opObjEquiv.symm g)

variable [Quasicategory T] {q : Y ⟶ T.op} [CoCartesianFibration q]

namespace SatisfiesPullbackBaseChange

/-- Base change can be checked on one pullback square. -/
theorem of_isPullbackSquare {σ : Δ[1] ⊗ Δ[1] ⟶ T} (hσ : IsPullbackSquare σ)
    (h : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ opSquare σ)) :
    SatisfiesPullbackBaseChange q (square.edgeFst σ 1).edge (square.edgeSnd σ 1).edge := by
  have := SatisfiesBaseChange.of_isPushoutSquare hσ.isPushoutSquare_opSquare h
  rwa [edgeFst_opSquare_edge, edgeSnd_opSquare_edge] at this

omit [Quasicategory T] [CoCartesianFibration q] in
/-- Base change along a pullback square whose first edge is `f`. -/
theorem pushforwardPreservesCartesian {f g : T _⦋1⦌} (h : SatisfiesPullbackBaseChange q f g)
    {σ : Δ[1] ⊗ Δ[1] ⟶ T} (hσ : IsPullbackSquare σ) (h₁ : (square.edgeFst σ 1).edge = f)
    (h₂ : (square.edgeSnd σ 1).edge = g) :
    PushforwardPreservesCartesian q ((β_ _ _).hom ≫ opSquare σ) :=
  SatisfiesBaseChange.pushforwardPreservesCartesian h hσ.isPushoutSquare_opSquare
    (by rw [edgeFst_opSquare_edge]; exact congrArg _ h₁)
    (by rw [edgeSnd_opSquare_edge]; exact congrArg _ h₂)

omit [Quasicategory T] [CoCartesianFibration q] in
/-- Base change along a pullback square whose second edge is `f`. -/
theorem pushforwardPreservesCartesian_opSquare {f g : T _⦋1⦌}
    (h : SatisfiesPullbackBaseChange q f g) {σ : Δ[1] ⊗ Δ[1] ⟶ T} (hσ : IsPullbackSquare σ)
    (h₁ : (square.edgeSnd σ 1).edge = f) (h₂ : (square.edgeFst σ 1).edge = g) :
    PushforwardPreservesCartesian q (opSquare σ) := by
  have := SatisfiesBaseChange.pushforwardPreservesCartesian h (θ := (β_ _ _).hom ≫ opSquare σ)
    ((square.isPushoutSquare_flip_iff _).2 hσ.isPushoutSquare_opSquare)
    (by rw [square.edgeFst_flip_edge, edgeSnd_opSquare_edge]; exact congrArg _ h₁)
    (by rw [square.edgeSnd_flip_edge, edgeFst_opSquare_edge]; exact congrArg _ h₂)
  rwa [SymmetricCategory.symmetry_assoc] at this

/-- Equivalences satisfy base change. -/
theorem of_isEquivalence {f : T _⦋1⦌} (hf : (Edge.mk' f).IsEquivalence) (g : T _⦋1⦌) :
    SatisfiesPullbackBaseChange q f g :=
  SatisfiesBaseChange.of_isEquivalence (f := (Edge.mk' f).op) hf.op _

variable {x y z : T _⦋0⦌}

/-- **Composition in the first variable.** -/
theorem comp_left {f₁ : T.Edge x y} {f₂ : T.Edge y z} {f : T.Edge x z}
    (c : Edge.CompStruct f₁ f₂ f) {σ τ : Δ[1] ⊗ Δ[1] ⟶ T} (hσ : IsPullbackSquare σ)
    (hτ : IsPullbackSquare τ) (h₂ : (square.edgeFst σ 1).edge = f₂.edge)
    (h₁ : (square.edgeFst τ 1).edge = f₁.edge)
    (h : (square.edgeSnd τ 1).edge = (square.edgeSnd σ 0).edge)
    (H₂ : SatisfiesPullbackBaseChange q f₂.edge (square.edgeSnd σ 1).edge)
    (H₁ : SatisfiesPullbackBaseChange q f₁.edge (square.edgeSnd σ 0).edge)
    (hl₂ : HasCartesianLifts q (opObjEquiv.symm f₂.edge))
    (hl₁ : HasCartesianLifts q (opObjEquiv.symm f₁.edge)) :
    SatisfiesPullbackBaseChange q f.edge (square.edgeSnd σ 1).edge := by
  have := SatisfiesBaseChange.comp_left (q := q) c.op hσ.isPushoutSquare_opSquare
    hτ.isPushoutSquare_opSquare (by rw [edgeFst_opSquare_edge]; exact congrArg _ h₂)
    (by rw [edgeFst_opSquare_edge]; exact congrArg _ h₁)
    (by rw [edgeSnd_opSquare_edge, edgeSnd_opSquare_edge]; exact congrArg _ h)
    (by rw [edgeSnd_opSquare_edge]; exact H₂) (by rw [edgeSnd_opSquare_edge]; exact H₁) hl₂ hl₁
  rwa [edgeSnd_opSquare_edge] at this

/-- **Composition in the second variable.** -/
theorem comp_right {g₁ : T.Edge x y} {g₂ : T.Edge y z} {g : T.Edge x z}
    (c : Edge.CompStruct g₁ g₂ g) {f f' f'' : T _⦋1⦌} (h₂ : IsBaseChange f g₂.edge f')
    (h₁ : IsBaseChange f' g₁.edge f'') (H₂ : SatisfiesPullbackBaseChange q f g₂.edge)
    (H₁ : SatisfiesPullbackBaseChange q f' g₁.edge) : SatisfiesPullbackBaseChange q f g.edge := by
  obtain ⟨σ, hσ, rfl, e₂, rfl⟩ := h₂
  obtain ⟨τ, hτ, e₁, e₁', -⟩ := h₁
  have := SatisfiesBaseChange.comp_right (q := q) c.op hσ.isPushoutSquare_opSquare
    hτ.isPushoutSquare_opSquare (by rw [edgeSnd_opSquare_edge]; exact congrArg _ e₂)
    (by rw [edgeSnd_opSquare_edge]; exact congrArg _ e₁')
    (by rw [edgeFst_opSquare_edge, edgeFst_opSquare_edge]; exact congrArg _ e₁)
    (by rw [edgeFst_opSquare_edge]; exact H₂) (by rw [edgeFst_opSquare_edge]; exact H₁)
  rwa [edgeFst_opSquare_edge] at this

end SatisfiesPullbackBaseChange

section Segal

variable {ι : Type v} [Finite ι] {σ : ι → (Δ[1] ⊗ Δ[1] ⟶ T)} {f : T _⦋1⦌}
  (hσ : ∀ k, (square.edgeFst (σ k) 1).edge = f)

omit [Quasicategory T] [Finite ι] in
include hσ in
private lemma ι₀_comp_opSquare (k : ι) :
    ι₀ ≫ opSquare (σ k) = yonedaEquiv.symm (opObjEquiv.symm f) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← hσ k]
  refine .trans ?_ (edgeFst_opSquare_edge (σ k) 0)
  rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀,
    Category.id_comp]

variable (hs₀ : IsSegalFamily q (opObjEquiv.symm (T.δ 1 f))
    fun k ↦ opObjEquiv.symm (square.edgeSnd (σ k) 0).edge)
  (hs₁ : IsSegalFamily q (opObjEquiv.symm (T.δ 0 f))
    fun k ↦ opObjEquiv.symm (square.edgeSnd (σ k) 1).edge)

omit [Quasicategory T] in
include hs₀ hs₁ in
private lemma isSegalAlong_homotopyEdge (i : Fin 2) :
    IsSegalAlong q fun k ↦
      homotopyEdge (ι₀_comp_opSquare hσ k) (stdSimplex.obj₀Equiv.symm i) := by
  have he (k : ι) : (homotopyEdge (ι₀_comp_opSquare hσ k) (stdSimplex.obj₀Equiv.symm i)).edge =
      (square.edgeSnd (opSquare (σ k)) i).edge := by
    rw [homotopyEdge_edge, square.edgeSnd_edge, stdSimplex.obj₀Equiv_symm_apply]
  fin_cases i
  · refine hs₁.isSegalAlong _ ?_ fun k ↦ (he k).trans (edgeSnd_opSquare_edge _ _)
    exact ((Edge.mk' f).op.yonedaEquiv_symm_edge_app_zero).symm
  · refine hs₀.isSegalAlong _ ?_ fun k ↦ (he k).trans (edgeSnd_opSquare_edge _ _)
    exact ((Edge.mk' f).op.yonedaEquiv_symm_edge_app_one).symm

omit [Quasicategory T] [CoCartesianFibration q] [Finite ι] hs₀ hs₁ in
private lemma exists_lift_of_hasCartesianLifts
    (hl : ∀ k, HasCartesianLifts q (opObjEquiv.symm (square.edgeFst (σ k) 0).edge)) (k : ι)
    (y : Y _⦋0⦌)
    (hy : q.app _ y = (ι₁ ≫ opSquare (σ k)).app _ (stdSimplex.obj₀Equiv.symm 1)) :
    ∃ (y' : Y _⦋0⦌) (g : Edge y' y), g.IsCartesian q ∧
      q.app _ g.edge = yonedaEquiv (ι₁ ≫ opSquare (σ k)) := by
  have h : yonedaEquiv (ι₁ ≫ opSquare (σ k)) =
      opObjEquiv.symm (square.edgeFst (σ k) 0).edge := by
    refine .trans ?_ (edgeFst_opSquare_edge (σ k) 1)
    rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁,
      Category.id_comp]
  rw [h]
  refine hasCartesianLifts_iff.1 (hl k) y (hy.trans ?_)
  rw [← yonedaEquiv.symm_apply_apply (ι₁ ≫ opSquare (σ k)), h]
  exact ((square.edgeFst (σ k) 0).op.yonedaEquiv_symm_edge_app_one).trans
    (square.edgeFst (σ k) 0).op.tgt_eq.symm

variable (hl : ∀ k, HasCartesianLifts q (opObjEquiv.symm (square.edgeFst (σ k) 0).edge))

include hσ hs₀ hs₁ hl

omit hl hσ in
/-- **Detection of base change on components.** Base change along an edge `g` can be checked for the
composites of `g` with edges along which `q` satisfies the Segal condition. -/
theorem SatisfiesPullbackBaseChange.of_isSegalFamily {τ : Δ[1] ⊗ Δ[1] ⟶ T}
    (hτ : IsPullbackSquare τ) (hf : (square.edgeFst τ 0).edge = f)
    (hσ : ∀ k, (square.edgeFst (σ k) 1).edge = f) (hσP : ∀ k, IsPullbackSquare (σ k))
    (h : ∀ (k : ι) {x y z : T _⦋0⦌} (g₁ : T.Edge x y) (g₂ : T.Edge y z) (g : T.Edge x z),
      g₁.edge = (square.edgeSnd (σ k) 1).edge → g₂.edge = (square.edgeSnd τ 1).edge →
        Edge.CompStruct g₁ g₂ g → SatisfiesPullbackBaseChange q (square.edgeFst τ 1).edge g.edge) :
    SatisfiesPullbackBaseChange q (square.edgeFst τ 1).edge (square.edgeSnd τ 1).edge := by
  have h₁ : ι₁ ≫ opSquare τ = yonedaEquiv.symm (opObjEquiv.symm f) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← hf]
    refine .trans ?_ (edgeFst_opSquare_edge τ 1)
    rw [square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply, lift_const_one_eq_comp_ι₁,
      Category.id_comp]
  have hθ (k : ι) : ι₀ ≫ opSquare (σ k) = ι₁ ≫ opSquare τ := (ι₀_comp_opSquare hσ k).trans h₁.symm
  have hs (i : Fin 2) : IsSegalAlong q fun k ↦
      homotopyEdge (hθ k) (stdSimplex.obj₀Equiv.symm i) := by
    have := isSegalAlong_homotopyEdge hσ hs₀ hs₁ i
    revert hθ
    rw [h₁]
    exact fun _ ↦ this
  have := SatisfiesBaseChange.of_isSegalAlong (q := q) hτ.isPushoutSquare_opSquare
    (fun k ↦ (hσP k).isPushoutSquare_opSquare) hθ hs fun k x y z g g' g'' hg hg' c ↦ by
      rw [edgeSnd_opSquare_edge] at hg hg'
      rw [edgeFst_opSquare_edge]
      exact h k g'.unop g.unop g''.unop (congrArg opObjEquiv hg') (congrArg opObjEquiv hg) c.unop
  rwa [edgeFst_opSquare_edge, edgeSnd_opSquare_edge] at this

/-- **Existence of the right adjoint on components.** -/
theorem hasCartesianLifts_of_isSegalFamily : HasCartesianLifts q (opObjEquiv.symm f) := by
  refine hasCartesianLifts_iff.2 fun y hy ↦ ?_
  obtain ⟨x, g, hg, hg'⟩ := exists_isCartesian_lift_of_isSegalAlong (ι₀_comp_opSquare hσ)
    (isSegalAlong_homotopyEdge hσ hs₀ hs₁) (exists_lift_of_hasCartesianLifts hl)
      (y := y) (hy.trans ((Edge.mk' f).op.tgt_eq.trans
        ((Edge.mk' f).op.yonedaEquiv_symm_edge_app_one).symm))
  exact ⟨x, g, hg, hg'.trans (Equiv.apply_symm_apply _ _)⟩

/-- **Base change to the components.** -/
theorem satisfiesPullbackBaseChange_of_isSegalFamily {k : ι} (h : IsPullbackSquare (σ k)) :
    SatisfiesPullbackBaseChange q f (square.edgeSnd (σ k) 1).edge := by
  rw [← hσ k]
  exact .of_isPullbackSquare h (pushforwardPreservesCartesian_of_isSegalAlong
    (ι₀_comp_opSquare hσ) (isSegalAlong_homotopyEdge hσ hs₀ hs₁)
    (exists_lift_of_hasCartesianLifts hl) k)

end Segal

end SSet
