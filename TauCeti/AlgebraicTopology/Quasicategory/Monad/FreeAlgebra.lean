/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.AlgebraColimits
public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Glue
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Triangle
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy

/-!
# Free algebras over a coherent monad

Let `T` be a homotopy coherent monad on a quasicategory `X`. The free algebra on an object `x` of
`X` is the equivariant map `w ↦ (w ∨ 1) • x`, where `w ∨ 1` is the finite ordinal `w`, including
its top element, considered as an object of `SSet.MonadShape`. This file shows that the free
algebra functor is left adjoint to the forgetful functor, with explicit unit and counit for which
the triangle identities hold through explicit two-simplices; compare Riehl and Verity, *Homotopy
coherent adjunctions and the formal theory of monads*, §6.

## Main definitions and results

* `SSet.CoherentMonad.algebras.eval`: the evaluation map
  `nerve AlgebraShape ⊗ T.algebras ⟶ X`.
* `SSet.CoherentMonad.algebras.glueRight`: the algebra `w ↦ φ (w ∨ s)` for a pointed simplex `s`.
* `SSet.CoherentMonad.freeOn`: the algebra `w ↦ (w ∨ s) • x`.
* `SSet.CoherentMonad.free`: the free algebra functor, the case of `s = 1`.
* `SSet.CoherentMonad.freeForgetAdjunction`: the adjunction.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  MonoidalClosed

namespace SSet

section Family

variable {S A B : SSet.{u}}

/-- The family of maps `A ⟶ B`, parametrized by a standard simplex, which a simplex `σ` of `S` and a
map `S ⊗ A ⟶ B` give. -/
noncomputable def simplexFamily (m : S ⊗ A ⟶ B) {n : ℕ} (σ : S _⦋n⦌) : A ⊗ Δ[n] ⟶ B :=
  lift (snd _ _ ≫ yonedaEquiv.symm σ) (fst _ _) ≫ m

lemma simplexFamily_app (m : S ⊗ A ⟶ B) {n : ℕ} (σ : S _⦋n⦌) {Δ : SimplexCategoryᵒᵖ} (a : A.obj Δ)
    (e : (Δ[n] : SSet.{u}).obj Δ) :
    (simplexFamily m σ).app Δ (a, e) = m.app Δ (S.map (stdSimplex.objEquiv e).op σ, a) := (rfl)

@[reassoc]
lemma whiskerLeft_δ_simplexFamily (m : S ⊗ A ⟶ B) {n : ℕ} (σ : S _⦋n + 1⦌) (i : Fin (n + 2)) :
    A ◁ stdSimplex.δ i ≫ simplexFamily m σ = simplexFamily m (S.δ i σ) := by
  rw [simplexFamily, simplexFamily, ← Category.assoc]
  congr 1
  ext1
  · simp only [Category.assoc, lift_fst, whiskerLeft_snd_assoc]
    congr 1
    exact (yonedaEquiv_symm_map (SimplexCategory.δ i) σ).symm
  · simp

lemma ι₀_simplexFamily (m : S ⊗ A ⟶ B) (σ : S _⦋1⦌) :
    ι₀ ≫ simplexFamily m σ = lift (const (S.δ 1 σ)) (𝟙 A) ≫ m := by
  rw [simplexFamily, ← Category.assoc]
  congr 1
  ext1
  · rw [Category.assoc, lift_fst, lift_fst, ι₀_snd_assoc, const_comp]
    congr 1
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ S.map f.op σ) (by ext i; fin_cases i; rfl)
  · rw [Category.assoc, lift_snd, lift_snd, ι₀_fst]

lemma ι₁_simplexFamily (m : S ⊗ A ⟶ B) (σ : S _⦋1⦌) :
    ι₁ ≫ simplexFamily m σ = lift (const (S.δ 0 σ)) (𝟙 A) ≫ m := by
  rw [simplexFamily, ← Category.assoc]
  congr 1
  ext1
  · rw [Category.assoc, lift_fst, lift_fst, ι₁_snd_assoc, const_comp]
    congr 1
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ S.map f.op σ) (by ext i; fin_cases i; rfl)
  · rw [Category.assoc, lift_snd, lift_snd, ι₁_fst]

end Family

namespace CoherentMonad

variable {X : SSet.{u}} (T : CoherentMonad X)

namespace algebras

variable {T}

/-- The value of a family of algebras at a simplex of the nerve of `SSet.AlgebraShape`. -/
noncomputable def eval : nerve AlgebraShape.{u} ⊗ (T.algebras : SSet) ⟶ X :=
  (homEquiv (𝟙 (T.algebras : SSet))).val

lemma eval_app {Δ : SimplexCategoryᵒᵖ} (w : (nerve AlgebraShape.{u}).obj Δ)
    (φ : (T.algebras : SSet).obj Δ) : eval.app Δ (w, φ) = ihomEval w φ.val := by
  rw [eval, homEquiv_apply_coe, Category.id_comp, ← ihomEval_app]
  rfl

lemma map_eval {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ') (w : (nerve AlgebraShape.{u}).obj Δ)
    (φ : (T.algebras : SSet).obj Δ) : X.map α (eval.app Δ (w, φ)) =
      eval.app Δ' ((nerve AlgebraShape.{u}).map α w, (T.algebras : SSet).map α φ) :=
  map_app_prod _ _ _ _

lemma eval_smul {Δ : SimplexCategoryᵒᵖ} (a : (nerve MonadShape.{u}).obj Δ)
    (w : (nerve AlgebraShape.{u}).obj Δ) (φ : (T.algebras : SSet).obj Δ) :
    eval.app Δ (a • w, φ) = T.smul a (eval.app Δ (w, φ)) :=
  (homEquiv (𝟙 (T.algebras : SSet))).property a w φ

lemma homEquiv_eq_whiskerLeft_eval {K : SSet.{u}} (f : K ⟶ T.algebras) :
    (homEquiv f).val = _ ◁ f ≫ eval := by
  rw [eval, ← homEquiv_comp_coe, Category.comp_id]

/-- Two algebra-valued simplices are equal if all their restrictions have the same values. -/
lemma ext_eval {Δ : SimplexCategoryᵒᵖ} {φ ψ : (T.algebras : SSet).obj Δ}
    (h : ∀ ⦃Δ' : SimplexCategoryᵒᵖ⦄ (α : Δ ⟶ Δ') (w : (nerve AlgebraShape.{u}).obj Δ'),
      eval.app Δ' (w, (T.algebras : SSet).map α φ) =
        eval.app Δ' (w, (T.algebras : SSet).map α ψ)) : φ = ψ :=
  Subtype.ext (ihomEval_ext fun Δ' α w ↦ by
    have := h α w
    rw [eval_app, eval_app] at this
    exact this)

/-- The map to the simplicial set of algebras given by an equivariant family. -/
noncomputable def ofFamily {K : SSet.{u}} (g : nerve AlgebraShape.{u} ⊗ K ⟶ X)
    (hg : IsFamily T g) : K ⟶ T.algebras :=
  homEquiv.symm ⟨g, hg⟩

@[simp]
lemma eval_ofFamily {K : SSet.{u}} (g : nerve AlgebraShape.{u} ⊗ K ⟶ X) (hg : IsFamily T g)
    {Δ : SimplexCategoryᵒᵖ} (w : (nerve AlgebraShape.{u}).obj Δ) (k : K.obj Δ) :
    eval.app Δ (w, (ofFamily g hg).app Δ k) = g.app Δ (w, k) := by
  have := homEquiv_eq_whiskerLeft_eval (ofFamily g hg)
  rw [ofFamily, Equiv.apply_symm_apply] at this
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app this Δ)
    ((w, k) : (nerve AlgebraShape.{u} ⊗ K).obj Δ)).symm

/-- The underlying object of an algebra is its value at the ordinal which consists of a top element
only. -/
lemma forget_app {Δ : SimplexCategoryᵒᵖ} (φ : (T.algebras : SSet).obj Δ) :
    T.forget.app Δ φ = eval.app Δ (AlgebraShape.nerveZero Δ, φ) := by
  rw [← AlgebraShape.map_vertex_zero (Δ.unop.const ⦋0⦌ 0).op, eval_app, forget_def]
  refine (ihomEval_const_vertex (AlgebraShape.vertex 0) φ.val).trans ?_
  rw [const_app_eq_map]

/-- The algebra `w ↦ φ (w ∨ s)` given by an algebra `φ` and a pointed simplex `s`. -/
noncomputable def glueRight :
    (AlgebraShape.pointed.{u} : SSet) ⊗ (T.algebras : SSet) ⟶ T.algebras :=
  ofFamily ((α_ _ _ _).inv ≫ AlgebraShape.glueHom ▷ _ ≫ eval) fun Δ a w k ↦
    (congrArg (fun z ↦ eval.app Δ (z, k.2)) (AlgebraShape.smul_nerveGlue a w k.1)).trans
      (eval_smul _ _ _)

@[simp]
lemma eval_glueRight {Δ : SimplexCategoryᵒᵖ} (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (AlgebraShape.pointed.{u} : SSet).obj Δ) (φ : (T.algebras : SSet).obj Δ) :
    eval.app Δ (w, glueRight.app Δ (s, φ)) = eval.app Δ (AlgebraShape.nerveGlue w s, φ) :=
  (eval_ofFamily _ _ _ _).trans rfl

lemma map_glueRight {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ')
    (s : (AlgebraShape.pointed.{u} : SSet).obj Δ) (φ : (T.algebras : SSet).obj Δ) :
    (T.algebras : SSet).map α (glueRight.app Δ (s, φ)) = glueRight.app Δ'
      ((AlgebraShape.pointed.{u} : SSet).map α s, (T.algebras : SSet).map α φ) :=
  map_app_prod _ _ _ _

@[simp]
lemma forget_glueRight {Δ : SimplexCategoryᵒᵖ}
    (s : (AlgebraShape.pointed.{u} : SSet).obj Δ) (φ : (T.algebras : SSet).obj Δ) :
    T.forget.app Δ (glueRight.app Δ (s, φ)) = eval.app Δ (s.val, φ) := by
  rw [forget_app, eval_glueRight, AlgebraShape.nerveZero_nerveGlue]

@[simp]
lemma glueRight_pointedZero {Δ : SimplexCategoryᵒᵖ} (φ : (T.algebras : SSet).obj Δ) :
    glueRight.app Δ (AlgebraShape.pointedZero Δ, φ) = φ :=
  ext_eval fun Δ' α w ↦ by
    rw [map_glueRight, eval_glueRight]
    exact congrArg (fun w ↦ eval.app Δ' (w, _)) (AlgebraShape.nerveGlue_pointedZero w)

end algebras

open algebras

/-- The algebra `w ↦ (w ∨ s) • x` given by a simplex `x` of `X` and a pointed simplex `s` of the
nerve of `SSet.MonadShape`. For `s = 1` it is the free algebra on `x`. -/
noncomputable def freeOn : (MonadShape.pointed.{u} : SSet) ⊗ X ⟶ T.algebras :=
  ofFamily ((α_ _ _ _).inv ≫ MonadShape.glueHom ▷ _ ≫ T.act) fun _ a w k ↦
    (congrArg (fun z ↦ T.smul z k.2) (MonadShape.smul_nerveGlue a w k.1)).trans (T.mul_smul _ _ _)

@[simp]
lemma eval_freeOn {Δ : SimplexCategoryᵒᵖ} (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (MonadShape.pointed.{u} : SSet).obj Δ) (x : X.obj Δ) :
    eval.app Δ (w, T.freeOn.app Δ (s, x)) = T.smul (MonadShape.nerveGlue w s) x :=
  eval_ofFamily _ _ _ _

lemma map_freeOn {Δ Δ' : SimplexCategoryᵒᵖ} (α : Δ ⟶ Δ')
    (s : (MonadShape.pointed.{u} : SSet).obj Δ) (x : X.obj Δ) :
    (T.algebras : SSet).map α (T.freeOn.app Δ (s, x)) = T.freeOn.app Δ'
      ((MonadShape.pointed.{u} : SSet).map α s, X.map α x) :=
  map_app_prod _ _ _ _

@[simp]
lemma forget_freeOn {Δ : SimplexCategoryᵒᵖ} (s : (MonadShape.pointed.{u} : SSet).obj Δ)
    (x : X.obj Δ) : T.forget.app Δ (T.freeOn.app Δ (s, x)) = T.smul s.val x := by
  rw [forget_app, eval_freeOn, MonadShape.nerveZero_nerveGlue]

lemma freeOn_smul {Δ : SimplexCategoryᵒᵖ} (s : (MonadShape.pointed.{u} : SSet).obj Δ)
    (a : (nerve MonadShape.{u}).obj Δ) (x : X.obj Δ) :
    T.freeOn.app Δ (s, T.smul a x) = T.freeOn.app Δ (MonadShape.pointedMul s a, x) :=
  ext_eval fun Δ' α w ↦ by
    rw [map_freeOn, map_freeOn, eval_freeOn, eval_freeOn, T.map_smul, ← T.mul_smul,
      MonadShape.map_pointedMul, MonadShape.nerveGlue_pointedMul]

lemma glueRight_freeOn {Δ : SimplexCategoryᵒᵖ} (s : (AlgebraShape.pointed.{u} : SSet).obj Δ)
    (t : (MonadShape.pointed.{u} : SSet).obj Δ) (x : X.obj Δ) :
    glueRight.app Δ (s, T.freeOn.app Δ (t, x)) =
      T.freeOn.app Δ (MonadShape.pointedGlue s t, x) :=
  ext_eval fun Δ' α w ↦ by
    rw [map_glueRight, map_freeOn, eval_glueRight, eval_freeOn, map_freeOn, eval_freeOn,
      MonadShape.map_pointedGlue, MonadShape.nerveGlue_pointedGlue]

lemma freeOn_forget {Δ : SimplexCategoryᵒᵖ} (s : (MonadShape.pointed.{u} : SSet).obj Δ)
    (φ : (T.algebras : SSet).obj Δ) : T.freeOn.app Δ (s, T.forget.app Δ φ) =
      glueRight.app Δ (MonadShape.pointedToAlgebraShape s, φ) :=
  ext_eval fun Δ' α w ↦ by
    rw [map_freeOn, map_glueRight, eval_glueRight, eval_freeOn, ← NatTrans.naturality_apply,
      forget_app, ← eval_smul, MonadShape.nerveGlue_smul_nerveZero,
      MonadShape.map_pointedToAlgebraShape]

/-- The free algebra functor. -/
noncomputable def free : X ⟶ T.algebras :=
  lift (const (MonadShape.pointedOne _)) (𝟙 X) ≫ T.freeOn

lemma free_app {Δ : SimplexCategoryᵒᵖ} (x : X.obj Δ) :
    T.free.app Δ x = T.freeOn.app Δ (MonadShape.pointedOne Δ, x) := by
  rw [free, ← MonadShape.map_pointedOne (Δ.unop.const ⦋0⦌ 0).op]
  rfl

/-- The underlying object of the free algebra on `x` is `T x`. -/
@[reassoc]
lemma free_comp_forget : T.free ≫ T.forget = T.endofunctor := by
  ext Δ x
  change T.forget.app Δ (T.free.app Δ x) = _
  rw [free_app, forget_freeOn]
  refine .trans ?_ (T.pow_app_eq 1 (Δ.unop.const ⦋0⦌ 0).op x).symm
  exact congrArg (fun a ↦ T.smul a x) (MonadShape.functor_ext (fun _ ↦ rfl) fun _ _ _ _ ↦ rfl)

/-- The unit of the free-forgetful adjunction as a homotopy. It is given by the action of the edge
`0 ⟶ 1`. -/
noncomputable def unitHomotopy : Homotopy (𝟙 X) (T.free ≫ T.forget) :=
  .mk' (simplexFamily T.act MonadShape.unitEdge)
    (by rw [ι₀_simplexFamily, MonadShape.δ_one_unitEdge]; exact T.pow_def 0 ▸ T.pow_zero)
    (by rw [ι₁_simplexFamily, MonadShape.δ_zero_unitEdge, free_comp_forget]; exact (T.pow_def 1).symm)

/-- The counit of the free-forgetful adjunction as a homotopy. Its component at an algebra `φ` is the
map `φ (w ∨ 1) ⟶ φ w` given by the edge `1 ⟶ 0`. -/
noncomputable def counitHomotopy : Homotopy (T.forget ≫ T.free) (𝟙 (T.algebras : SSet)) :=
  .mk' (simplexFamily glueRight AlgebraShape.counitEdge)
    (by
      rw [ι₀_simplexFamily, AlgebraShape.δ_one_counitEdge]
      refine hom_ext_app fun Δ φ ↦ ?_
      change glueRight.app Δ (_, φ) = T.free.app Δ (T.forget.app Δ φ)
      rw [free_app, freeOn_forget]
      rfl)
    (by
      rw [ι₁_simplexFamily, AlgebraShape.δ_zero_counitEdge]
      refine hom_ext_app fun Δ φ ↦ ?_
      exact glueRight_pointedZero φ)

lemma unitHomotopy_h : T.unitHomotopy.h = simplexFamily T.act MonadShape.unitEdge := (rfl)

lemma counitHomotopy_h : T.counitHomotopy.h = simplexFamily glueRight AlgebraShape.counitEdge :=
  (rfl)

open Homotopy in
/-- **The free-forgetful adjunction** of a homotopy coherent monad. -/
noncomputable def freeForgetAdjunction [X.Quasicategory] :
    Bicategory.Adjunction (B := QCat.{u}) (a := ⟨X, inferInstance⟩)
      (b := ⟨T.algebras, algebras.quasicategory⟩)
      (ObjectProperty.homMk T.free) (ObjectProperty.homMk T.forget) :=
  .ofHomotopies T.unitHomotopy T.counitHomotopy
    ((homotopyClass₂_comp_eq_id_iff _ _).2 ((homMk_comp_eq_id_iff _ _).2
      ⟨simplexFamily T.freeOn MonadShape.triangle, by
        rw [whiskerLeft_δ_simplexFamily, MonadShape.δ_two_triangle, postcomp_h]
        refine hom_ext_app fun Δ ⟨x, e⟩ ↦ ?_
        refine .trans ?_ (congrArg (T.free.app Δ)
          (simplexFamily_app T.act MonadShape.unitEdge x e)).symm
        rw [simplexFamily_app, MonadShape.map_pointedMul, MonadShape.map_pointedOne, act_app,
          free_app, freeOn_smul], by
        rw [whiskerLeft_δ_simplexFamily, MonadShape.δ_zero_triangle, precomp_h]
        refine hom_ext_app fun Δ ⟨x, e⟩ ↦ ?_
        refine .trans ?_ (simplexFamily_app glueRight AlgebraShape.counitEdge
          (T.free.app Δ x) e).symm
        rw [simplexFamily_app, MonadShape.map_pointedGlue, MonadShape.map_pointedOne, free_app,
          glueRight_freeOn], by
        rw [whiskerLeft_δ_simplexFamily, MonadShape.δ_one_triangle]
        refine hom_ext_app fun Δ ⟨x, e⟩ ↦ ?_
        exact (simplexFamily_app _ _ _ _).trans (T.free_app x).symm⟩))
    ((homotopyClass₂_comp_eq_id_iff _ _).2 ((homMk_comp_eq_id_iff _ _).2
      ⟨simplexFamily eval AlgebraShape.triangle, by
        rw [whiskerLeft_δ_simplexFamily, AlgebraShape.δ_two_triangle, precomp_h]
        refine hom_ext_app fun Δ ⟨φ, e⟩ ↦ ?_
        refine .trans ?_ (simplexFamily_app T.act MonadShape.unitEdge (T.forget.app Δ φ) e).symm
        rw [simplexFamily_app, AlgebraShape.nerve_map_smul, AlgebraShape.map_nerveZero, act_app,
          forget_app, eval_smul], by
        rw [whiskerLeft_δ_simplexFamily, AlgebraShape.δ_zero_triangle, postcomp_h]
        refine hom_ext_app fun Δ ⟨φ, e⟩ ↦ ?_
        refine .trans ?_ (congrArg (T.forget.app Δ)
          (simplexFamily_app glueRight AlgebraShape.counitEdge φ e)).symm
        rw [simplexFamily_app, forget_glueRight]
        rfl, by
        rw [whiskerLeft_δ_simplexFamily, AlgebraShape.δ_one_triangle]
        refine hom_ext_app fun Δ ⟨φ, e⟩ ↦ ?_
        exact (simplexFamily_app _ _ _ _).trans (forget_app φ).symm⟩))

open Homotopy in
lemma freeForgetAdjunction_unit [X.Quasicategory] : T.freeForgetAdjunction.unit =
    homotopyClass₂ (f := 𝟙 (⟨X, inferInstance⟩ : QCat.{u}))
      (g := (ObjectProperty.homMk T.free : (⟨X, inferInstance⟩ : QCat.{u}) ⟶
        ⟨T.algebras, algebras.quasicategory⟩) ≫
          (ObjectProperty.homMk T.forget : (⟨T.algebras, algebras.quasicategory⟩ : QCat.{u}) ⟶
            ⟨X, inferInstance⟩))
      T.unitHomotopy :=
  Bicategory.Adjunction.ofHomotopies_unit _ _ _ _

open Homotopy in
lemma freeForgetAdjunction_counit [X.Quasicategory] : T.freeForgetAdjunction.counit =
    homotopyClass₂ (f := (ObjectProperty.homMk T.forget : (⟨T.algebras,
        algebras.quasicategory⟩ : QCat.{u}) ⟶ ⟨X, inferInstance⟩) ≫
          (ObjectProperty.homMk T.free : (⟨X, inferInstance⟩ : QCat.{u}) ⟶
            ⟨T.algebras, algebras.quasicategory⟩))
      (g := 𝟙 (⟨T.algebras, algebras.quasicategory⟩ : QCat.{u})) T.counitHomotopy :=
  Bicategory.Adjunction.ofHomotopies_counit _ _ _ _

end CoherentMonad

end SSet
