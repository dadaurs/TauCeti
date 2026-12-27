/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Algebras
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct

/-!
# Composition of functors and coherent monads

We describe the composition `Fun(X, Z) × Fun(B, X) ⟶ Fun(B, Z)` on simplices, and construct coherent
monads on `X` from families of endomorphisms of `X` indexed by the nerve of `SSet.MonadShape`.

## Main definitions and results

* `SSet.ihomComp`: the composition of functors.
* `SSet.CoherentMonad.ofHom`: the coherent monad given by a map to `Fun(X, X)` which is levelwise a
  homomorphism of monoids.
* `SSet.exists_lift_evalAt`: if `t` is a terminal vertex of `S` and `p : S ⟶ M` is a right
  fibration, then families of functors to `S` can be extended when they are given over `M` and at
  `t`.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  MonoidalClosed

namespace SSet

variable {B X Z Z' : SSet.{u}}

/-- The composition `Fun(X, Z) × Fun(B, X) ⟶ Fun(B, Z)`. -/
noncomputable def ihomComp (B X Z : SSet.{u}) :
    (ihom X).obj Z ⊗ (ihom B).obj X ⟶ (ihom B).obj Z :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (ihom.ev B).app X) (snd _ _ ≫ fst _ _) ≫
    (ihom.ev X).app Z)

@[simp]
lemma ihomEval_ihomComp {Δ : SimplexCategoryᵒᵖ} (b : B.obj Δ) (x : ((ihom X).obj Z).obj Δ)
    (y : ((ihom B).obj X).obj Δ) :
    ihomEval b ((ihomComp B X Z).app Δ (x, y)) = ihomEval (ihomEval b y) x :=
  (ihomEval_curry _ _ _).trans rfl

lemma map_ihomComp {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (x : ((ihom X).obj Z).obj Δ)
    (y : ((ihom B).obj X).obj Δ) :
    ((ihom B).obj Z).map α ((ihomComp B X Z).app Δ (x, y)) =
      (ihomComp B X Z).app Δ' (((ihom X).obj Z).map α x, ((ihom B).obj X).map α y) :=
  map_app_prod _ _ _ _

lemma ihomComp_assoc {Δ : SimplexCategoryᵒᵖ} (x : ((ihom Z).obj Z').obj Δ)
    (y : ((ihom X).obj Z).obj Δ) (z : ((ihom B).obj X).obj Δ) :
    (ihomComp B X Z').app Δ ((ihomComp X Z Z').app Δ (x, y), z) =
      (ihomComp B Z Z').app Δ (x, (ihomComp B X Z).app Δ (y, z)) :=
  ihomEval_ext fun Δ' α b ↦ by simp only [map_ihomComp, ihomEval_ihomComp]

@[simp]
lemma ihomEval_ihom_map (f : X ⟶ Z) {Δ : SimplexCategoryᵒᵖ} (b : B.obj Δ)
    (x : ((ihom B).obj X).obj Δ) :
    ihomEval b (((ihom B).map f).app Δ x) = f.app Δ (ihomEval b x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((ihom.ev B).naturality f) Δ)
    ((b, x) : (B ⊗ (ihom B).obj X).obj Δ)

/-- The identity functor as a simplex of any dimension. -/
noncomputable def ihomId (X : SSet.{u}) (Δ : SimplexCategoryᵒᵖ) : ((ihom X).obj X).obj Δ :=
  (curry (fst X (𝟙_ SSet.{u}))).app Δ PUnit.unit

@[simp]
lemma ihomEval_ihomId {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) : ihomEval x (ihomId X Δ) = x :=
  (ihomEval_curry _ _ _).trans rfl

lemma map_ihomId {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') :
    ((ihom X).obj X).map α (ihomId X Δ) = ihomId X Δ' :=
  (NatTrans.naturality_apply (curry (fst X (𝟙_ SSet.{u}))) α PUnit.unit).symm

@[simp]
lemma ihomComp_ihomId_left {Δ : SimplexCategoryᵒᵖ} (y : ((ihom B).obj X).obj Δ) :
    (ihomComp B X X).app Δ (ihomId X Δ, y) = y :=
  ihomEval_ext fun Δ' α b ↦ by rw [map_ihomComp, map_ihomId, ihomEval_ihomComp, ihomEval_ihomId]

@[simp]
lemma ihomComp_ihomId_right {Δ : SimplexCategoryᵒᵖ} (y : ((ihom B).obj X).obj Δ) :
    (ihomComp B B X).app Δ (y, ihomId B Δ) = y :=
  ihomEval_ext fun Δ' α b ↦ by rw [map_ihomComp, map_ihomId, ihomEval_ihomComp, ihomEval_ihomId]

/-- A simplicial operator applied to a vertex of `Fun(B, X)` evaluates to the corresponding
functor. -/
lemma ihomEval_map_ihomObj₀Equiv_symm (w : B ⟶ X) {Δ : SimplexCategoryᵒᵖ} (α : op ⦋0⦌ ⟶ Δ)
    (b : B.obj Δ) :
    ihomEval b (((ihom B).obj X).map α ((ihomObj₀Equiv B X).symm w)) = w.app Δ b := by
  rw [← const_app_eq_map _ α b, const_ihomObj₀Equiv_symm, ihomEval_curry]
  rfl

private lemma braiding_comp_uncurry_app {S : SSet.{u}} (F : S ⟶ (ihom X).obj X)
    {Δ : SimplexCategoryᵒᵖ} (a : S.obj Δ) (x : X.obj Δ) :
    ((β_ _ _).hom ≫ uncurry F).app Δ (a, x) = ihomEval x (F.app Δ a) :=
  (ihomEval_app F x a).symm

/-- The coherent monad given by a map from the nerve of `SSet.MonadShape` to `Fun(X, X)` which is
levelwise a homomorphism of monoids. -/
noncomputable def CoherentMonad.ofHom (F : nerve MonadShape.{u} ⟶ (ihom X).obj X)
    (h₁ : ∀ Δ, F.app Δ 1 = ihomId X Δ)
    (h₂ : ∀ Δ a b, F.app Δ (a * b) = (ihomComp X X X).app Δ (F.app Δ a, F.app Δ b)) :
    CoherentMonad X where
  act := (β_ _ _).hom ≫ uncurry F
  one_act {Δ} x := (braiding_comp_uncurry_app F _ x).trans (by rw [h₁, ihomEval_ihomId])
  mul_act {Δ} a b x := (braiding_comp_uncurry_app F _ x).trans (by
    rw [h₂, ihomEval_ihomComp]
    exact (braiding_comp_uncurry_app F a _).symm.trans
      (congrArg (fun y ↦ ((β_ _ _).hom ≫ uncurry F).app Δ (a, y))
        (braiding_comp_uncurry_app F b x).symm))

@[simp]
lemma CoherentMonad.ofHom_smul (F : nerve MonadShape.{u} ⟶ (ihom X).obj X) (h₁) (h₂)
    {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ) (x : X.obj Δ) :
    (CoherentMonad.ofHom F h₁ h₂).smul a x = ihomEval x (F.app Δ a) :=
  braiding_comp_uncurry_app F a x

lemma CoherentMonad.ofHom_cotensor_smul (F : nerve MonadShape.{u} ⟶ (ihom X).obj X) (h₁) (h₂)
    {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ) (y : ((ihom B).obj X).obj Δ) :
    ((CoherentMonad.ofHom F h₁ h₂).cotensor B).smul a y = (ihomComp B X X).app Δ (F.app Δ a, y) :=
  ihomEval_ext fun Δ' α b ↦ by
    rw [map_smul, ihomEval_cotensor_smul, ofHom_smul, map_ihomComp, ihomEval_ihomComp,
      NatTrans.naturality_apply]

lemma CoherentMonad.ofHom_pow (F : nerve MonadShape.{u} ⟶ (ihom X).obj X) (h₁) (h₂) (c : ℕ) :
    (CoherentMonad.ofHom F h₁ h₂).pow c =
      ihomObj₀Equiv X X (F.app _ (MonadShape.vertex c)) := by
  refine hom_ext_app fun Δ x ↦ ?_
  have α : op ⦋0⦌ ⟶ Δ := (Δ.unop.const ⦋0⦌ 0).op
  rw [pow_app_eq _ c α, ofHom_smul, NatTrans.naturality_apply, ← ihomEval_map_ihomObj₀Equiv_symm _ α,
    Equiv.symm_apply_apply]

/-- Maps to `Fun(Δ[0], X)` are determined by their composites with evaluation. -/
private lemma hom_ext_ihom_point {K : SSet.{u}} {f g : K ⟶ (ihom Δ[0]).obj X} (v : Δ[0] _⦋0⦌)
    (h : f ≫ evalAt v X = g ≫ evalAt v X) : f = g := by
  have key (f : K ⟶ (ihom Δ[0]).obj X) : uncurry f = snd _ _ ≫ f ≫ evalAt v X := by
    obtain ⟨f, rfl⟩ : ∃ f', f = curry f' := ⟨uncurry f, (curry_uncurry f).symm⟩
    rw [uncurry_curry, curry_evalAt, ← Category.assoc]
    conv_lhs => rw [← Category.id_comp f]
    congr 1
    ext1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  apply uncurry_injective
  rw [key, key, h]

/-- Let `p : S ⟶ M` be a right fibration and let `t` be a vertex of `S` whose inclusion is right
anodyne, for example a terminal vertex. A family of functors `A ⟶ S` indexed by a simplicial subset
of `L` extends to `L` when the extension is prescribed after composition with `p` and after
evaluation at `t`. -/
theorem exists_lift_evalAt {S M K L : SSet.{u}} (p : S ⟶ M) [RightFibration p] (t : S _⦋0⦌)
    (ht : rightAnodyneExtensions (const t : Δ[0] ⟶ S)) (i : K ⟶ L) [Mono i]
    (v : K ⟶ (ihom S).obj S) (w : L ⟶ (ihom S).obj M) (s : L ⟶ S)
    (hw : i ≫ w = v ≫ (ihom S).map p) (hs : i ≫ s = v ≫ evalAt t S)
    (h : w ≫ evalAt t M = s ≫ p) :
    ∃ l : L ⟶ (ihom S).obj S, i ≫ l = v ∧ l ≫ (ihom S).map p = w ∧ l ≫ evalAt t S = s := by
  let P := Functor.PullbackObjObj.ofHasPullback internalHom (const t : Δ[0] ⟶ S) p
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have hv₀ : (const t : Δ[0] ⟶ S).app _ v₀ = t := by
    rw [← yonedaEquiv_comp, Category.id_comp, yonedaEquiv_const]
  have hc (Y : SSet.{u}) : (pre (const t : Δ[0] ⟶ S)).app Y ≫ evalAt v₀ Y = evalAt t Y := by
    rw [pre_app_comp_evalAt, hv₀]
  let s' : L ⟶ (ihom Δ[0]).obj S := curry (snd _ _ ≫ s)
  have hs' : s' ≫ evalAt v₀ S = s := by
    rw [curry_evalAt, lift_snd_assoc, Category.id_comp]
  have hb : s' ≫ (ihom Δ[0]).map p = w ≫ (pre (const t : Δ[0] ⟶ S)).app M := by
    apply hom_ext_ihom_point v₀
    rw [Category.assoc, Category.assoc, hc, h, ihom_map_evalAt, reassoc_of% hs']
  have h₀ : v ≫ (pre (const t : Δ[0] ⟶ S)).app S = i ≫ s' := by
    apply hom_ext_ihom_point v₀
    rw [Category.assoc, Category.assoc, hs', hs, hc]
  have h₁ : P.isPullback.lift s' w hb ≫ P.fst = s' := P.isPullback.lift_fst _ _ _
  have h₂ : P.isPullback.lift s' w hb ≫ P.snd = w := P.isPullback.lift_snd _ _ _
  have h₁' : P.π ≫ P.fst = (pre (const t : Δ[0] ⟶ S)).app S := P.π_fst
  have h₂' : P.π ≫ P.snd = (ihom S).map p := P.π_snd
  have sq : CommSq v i P.π (P.isPullback.lift s' w hb) := ⟨by
    apply P.isPullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) h₁').trans (.trans ?_
        ((congrArg (i ≫ ·) h₁.symm).trans (Category.assoc _ _ _).symm)))
      exact h₀
    · exact (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) h₂').trans (.trans hw.symm
        ((congrArg (i ≫ ·) h₂.symm).trans (Category.assoc _ _ _).symm)))⟩
  obtain ⟨(l : L ⟶ (ihom S).obj S), hl, hl'⟩ :=
    ((ht.rlp_monomorphisms_pullbackObjObjπ P i ‹Mono i›).sq_hasLift sq).exists_lift.some
  have h₃ : l ≫ (pre (const t : Δ[0] ⟶ S)).app S = s' :=
    (congrArg (l ≫ ·) h₁'.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.fst) hl').trans h₁))
  refine ⟨l, hl, ?_, ?_⟩
  · exact (congrArg (l ≫ ·) h₂'.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.snd) hl').trans h₂))
  · rw [← hc S, reassoc_of% h₃, hs']

end SSet
