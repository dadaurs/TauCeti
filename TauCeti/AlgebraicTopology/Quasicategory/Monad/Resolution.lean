/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.FreeAlgebra
public import TauCeti.AlgebraicTopology.SimplexCategory.TopBotDuality
public import TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.SplitSimplicialObject
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex

/-!
# The canonical resolution of an algebra by free algebras

Let `φ` be an algebra over a homotopy coherent monad `T` on a quasicategory `X`. The algebras
`w ↦ φ (w ∨ [n])`, for the nonempty finite ordinals `[n]`, form a simplicial object of the
quasicategory of algebras, whose `n`-th term is the free algebra on `T ^ n x`, where `x` is the
underlying object of `φ`. It is augmented over `φ`, and its underlying augmented simplicial object
is the restriction of `φ` along the duality between finite ordinals with least element and finite
ordinals with greatest element. Therefore the underlying augmented simplicial object is split, and
`φ` is the colimit of its canonical resolution, since the forgetful functor creates split colimits.

This is the bar resolution of Lurie, *Higher Algebra*, Proposition 4.7.3.14 and Riehl and Verity,
*Homotopy coherent adjunctions and the formal theory of monads*, §6.3.

## Main definitions and results

* `SSet.AlgebraShape.ofBotPreserving`: the duality functor.
* `SSet.CoherentMonad.algebras.exists_isColimitCocone_free`: every algebra is the colimit of a
  simplicial diagram of free algebras whose underlying diagram is split.
-/

public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  MonoidalClosed TauCeti.SimplexCategory

namespace SSet

namespace AlgebraShape

/-- The functor from nonempty finite ordinals and maps which preserve the greatest element. -/
@[expose, simps]
def ofTopPreserving : TopPreserving ⥤ AlgebraShape.{u} where
  obj a := ⟨a.obj.len⟩
  map {a b} g := ⟨fun i ↦ if h : i < a.obj.len + 1 then g.hom.toOrderHom ⟨i, h⟩ else
      b.obj.len + (i - a.obj.len), fun i j hij ↦ by
        dsimp only
        split_ifs with h h' h'
        · exact g.hom.toOrderHom.monotone (Fin.mk_le_mk.2 hij)
        · have := (g.hom.toOrderHom ⟨i, h⟩).is_le
          lia
        · lia
        · lia, fun i ↦ by
        dsimp only
        split_ifs with h
        · obtain rfl : i = 0 := by lia
          exact congrArg Fin.val (TopPreserving.hom_toOrderHom_last g)
        · lia⟩
  map_id a := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · rw [id_fn]
      lia
  map_comp {a b c} g h := by
    ext i
    rw [comp_fn]
    dsimp only
    split_ifs with hi hj hj
    · rfl
    · exact absurd (g.hom.toOrderHom ⟨i, hi⟩).is_lt hj
    · obtain rfl | hi' := (Nat.le_of_not_lt hi).eq_or_lt
      · lia
      · lia
    · lia

lemma ofTopPreserving_map_fn_zero {a b : TopPreserving} (g : a ⟶ b) :
    (ofTopPreserving.{u}.map g).fn 0 = (g.hom.toOrderHom 0).val := by
  simp

/-- The functor from nonempty finite ordinals and maps which preserve the least element, which takes
a map to its right adjoint. -/
def ofBotPreserving : BotPreservingᵒᵖ ⥤ AlgebraShape.{u} :=
  botPreservingToTopPreservingOp.leftOp ⋙ ofTopPreserving

lemma isPointed_adjoinBot :
    IsPointed (TauCeti.AugmentedSimplexCategory.adjoinBot.op ⋙ ofBotPreserving.{u}) := by
  intro x y f
  let g := TauCeti.AugmentedSimplexCategory.adjoinBot.map f.unop
  let r := g.hom.toOrderHom.rightAdjoint (BotPreserving.hom_toOrderHom_zero g)
  suffices (r 0).val = 0 from (ofTopPreserving_map_fn_zero _).trans this
  have h : g.hom.toOrderHom (r 0) ≤ 0 := (OrderHom.le_rightAdjoint_iff _ _).1 le_rfl
  obtain hr | ⟨i, hr⟩ := Fin.eq_zero_or_eq_succ (r 0)
  · exact congrArg Fin.val hr
  · rw [hr] at h
    exact absurd ((TauCeti.AugmentedSimplexCategory.adjoinBot_map_succ f.unop i).symm.trans_le h)
      (Fin.succ_pos _).not_ge

/-- The functor `SSet.AlgebraShape.ofBotPreserving` as a map of simplicial sets. -/
noncomputable def ofBotPreservingNerve :
    SSet.uliftFunctor.{u}.obj (nerve BotPreservingᵒᵖ) ⟶ nerve AlgebraShape.{u} where
  app _ := ↾fun x ↦ (x.down : Fin _ ⥤ _) ⋙ ofBotPreserving
  naturality _ _ _ := rfl

/-- The restriction of `SSet.AlgebraShape.ofBotPreservingNerve` to augmented simplicial indices
takes values in the pointed simplices. -/
noncomputable def ofAugmented :
    SSet.uliftFunctor.{u}.obj (nerve AugmentedSimplexCategoryᵒᵖ) ⟶ (pointed.{u} : SSet) :=
  Subcomplex.lift (SSet.uliftFunctor.{u}.map
    (nerveMap TauCeti.AugmentedSimplexCategory.adjoinBot.op) ≫ ofBotPreservingNerve) (by
    rintro Δ _ ⟨x, rfl⟩ i j f
    exact isPointed_adjoinBot.{u} ((x.down : Fin _ ⥤ _).map f))

lemma ofAugmented_ι : ofAugmented.{u} ≫ pointed.{u}.ι = SSet.uliftFunctor.{u}.map
    (nerveMap TauCeti.AugmentedSimplexCategory.adjoinBot.op) ≫ ofBotPreservingNerve := (rfl)

lemma ofAugmented_app_obj_card {Δ : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{u}.obj (nerve AugmentedSimplexCategoryᵒᵖ)).obj Δ)
    (i : Fin (Δ.unop.len + 1)) :
    (((ofAugmented.{u}.app Δ x).val : Fin _ ⥤ AlgebraShape.{u}).obj i).card =
      ((x.down : Fin _ ⥤ AugmentedSimplexCategoryᵒᵖ).obj i).unop.card := (rfl)

end AlgebraShape

namespace CoherentMonad.algebras

variable {X : SSet.{u}} {T : CoherentMonad X}

/-- The algebra `w ↦ φ (w ∨ (1 + v))` is the free algebra on `φ v`. -/
lemma glueRight_eq_free {Δ : SimplexCategoryᵒᵖ} (φ : (T.algebras : SSet).obj Δ)
    (s : (AlgebraShape.pointed.{u} : SSet).obj Δ) (v : (nerve AlgebraShape.{u}).obj Δ)
    (hs : s.val = (MonadShape.pointedOne Δ).val • v) :
    glueRight.app Δ (s, φ) = T.free.app Δ (eval.app Δ (v, φ)) :=
  ext_eval fun Δ' α w ↦ by
    rw [map_glueRight, free_app, map_freeOn, eval_glueRight, eval_freeOn, map_eval, ← eval_smul,
      MonadShape.nerveGlue_smul w (MonadShape.pointedOne Δ') ((nerve AlgebraShape.{u}).map α v)
        ((AlgebraShape.pointed.{u} : SSet).map α s)
        (congrArg ((nerve AlgebraShape.{u}).map α) hs), MonadShape.map_pointedOne]

/-- **The canonical resolution.** Every algebra `φ` over a homotopy coherent monad is the colimit of
a simplicial diagram of free algebras, whose underlying diagram extends to a split augmented
simplicial object. -/
theorem exists_isColimitCocone_free [X.Quasicategory] (φ : (T.algebras : SSet) _⦋0⦌) :
    ∃ Φ : join (SSet.uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ)) Δ[0] ⟶ T.algebras,
      IsColimitCocone Φ ∧ (join.inr _ _ ≫ Φ = yonedaEquiv.symm φ) ∧
      (∀ k : SSet.uliftFunctor.{u}.obj (nerve SimplexCategoryᵒᵖ) _⦋0⦌, ∃ n : ℕ,
        Φ.app _ ((join.inl _ _).app _ k) =
          T.free.app _ ((T.pow n).app _ (T.forget.app _ φ))) ∧
      ∃ S : SSet.uliftFunctor.{u}.obj (nerve BotPreservingᵒᵖ) ⟶ X,
        join.inl _ _ ≫ Φ ≫ T.forget = SSet.uliftFunctor.{u}.map (nerveMap
          (_root_.AugmentedSimplexCategory.inclusion ⋙
            TauCeti.AugmentedSimplexCategory.adjoinBot).op) ≫ S := by
  let t := (nerve AugmentedSimplexCategoryᵒᵖ).uliftFunctorObjEquiv.{u} (op ⦋0⦌)
    (nerveEquiv.symm (op .star))
  have ht : (SSet.uliftFunctor.{u}.obj (nerve AugmentedSimplexCategoryᵒᵖ)).IsTerminalVertex t :=
    (nerve.isTerminalVertex_uliftFunctorObjEquiv_iff _).2 ⟨WithInitial.starInitial.op⟩
  let f := SSet.uliftFunctor.{u}.map (nerveMap _root_.AugmentedSimplexCategory.inclusion.op)
  let g := SSet.uliftFunctor.{u}.map (nerveMap TauCeti.AugmentedSimplexCategory.adjoinBot.op)
  obtain ⟨c, hc⟩ := ht.exists_coslice_π_app_eq f
  let κ := (coslice.objEquiv c).val
  have hκ : join.inl _ _ ≫ κ = f := (coslice.objEquiv c).property
  have hκ' : join.inr _ _ ≫ κ = yonedaEquiv.symm t := by
    rw [← hc, coslice.π_app, Equiv.symm_apply_apply]
  let R := lift AlgebraShape.ofAugmented.{u} (const φ) ≫ glueRight
  let S := lift AlgebraShape.ofBotPreservingNerve.{u} (const φ) ≫ eval
  have hR : R ≫ T.forget = g ≫ S := hom_ext_app fun Δ x ↦ forget_glueRight _ _
  have hR₀ (x) : R.app (op ⦋0⦌) x = glueRight.app _ (AlgebraShape.ofAugmented.app _ x, φ) :=
    congrArg (fun y ↦ glueRight.app _ (AlgebraShape.ofAugmented.app _ x, y))
      ((const_app_eq_map φ (𝟙 _) x).trans (by rw [Functor.map_id_apply]))
  refine ⟨κ ≫ R, isColimitCocone_of_forall_pow fun n ↦ ?_, ?_, ?_, S, ?_⟩
  · -- The underlying cocone is the image of a cocone of a split augmented simplicial object.
    let c' := coslice.objEquiv.symm (⟨κ ≫ g, by rw [← Category.assoc, hκ]; rfl⟩ :
      {κ' // join.inl _ _ ≫ κ' = SSet.uliftFunctor.{u}.map (nerveMap
        (_root_.AugmentedSimplexCategory.inclusion ⋙
          TauCeti.AugmentedSimplexCategory.adjoinBot).op)})
    have hc' := TauCeti.AugmentedSimplexCategory.isColimit_map_inclusion_comp_adjoinBot_op
      (S ≫ T.pow n) (c := c') (by
        rw [coslice.π_app, Equiv.apply_symm_apply, ← Category.assoc, hκ', yonedaEquiv_symm_comp,
          Equiv.apply_symm_apply]
        exact (uliftFunctor_map_uliftFunctorObjEquiv _ _ _).trans
          (congrArg _ (nerveEquiv.injective rfl))) rfl
    rw [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at hc'
    rw [Category.assoc, reassoc_of% hR]
    exact hc'
  · rw [← Category.assoc, hκ', yonedaEquiv_symm_comp]
    congr 1
    refine (hR₀ t).trans (.trans ?_ (glueRight_pointedZero φ))
    congr 2
    refine Subtype.ext (AlgebraShape.functor_ext_zero
      ((AlgebraShape.ofAugmented_app_obj_card t 0).trans ?_))
    have h (y : Fin 1 ⥤ AugmentedSimplexCategoryᵒᵖ)
        (hy : y = nerveEquiv.symm (op WithInitial.star)) : (y.obj 0).unop.card = 0 := by
      subst hy
      rfl
    exact h _ (uliftFunctorObjEquiv_down _ _ _)
  · intro k
    let n := ((k.down : Fin 1 ⥤ SimplexCategoryᵒᵖ).obj 0).unop.len
    have hn : (T.pow n).app _ (T.forget.app _ φ) = eval.app _ (AlgebraShape.vertex n, φ) := by
      rw [pow_app_vertex, forget_app, ← eval_smul]
      exact congrArg (fun v ↦ eval.app _ (v, φ)) (AlgebraShape.functor_ext_zero rfl)
    refine ⟨n, hn ▸ .trans ?_ (glueRight_eq_free φ
      (AlgebraShape.ofAugmented.app _ (f.app _ k)) (AlgebraShape.vertex n)
      (AlgebraShape.functor_ext_zero ?_))⟩
    · refine .trans ?_ (hR₀ _)
      rw [← hκ]
      rfl
    · refine (AlgebraShape.ofAugmented_app_obj_card _ 0).trans ?_
      exact Nat.add_comm n 1
  · rw [Category.assoc, hR, reassoc_of% hκ]
    rfl

end CoherentMonad.algebras

end SSet
