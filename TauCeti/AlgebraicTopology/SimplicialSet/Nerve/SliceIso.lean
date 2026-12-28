/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WithTerminal
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Basic
import Mathlib.CategoryTheory.Category.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder

/-!
# Nerves of slice categories

The nerve of the slice category `Over x` is the slice of the nerve of the category over the vertex
`x` (`CategoryTheory.nerve.sliceIso`). The comparison map corresponds to the cocone
`nerve (Over x) ⋆ Δ[0] ⟶ nerve C` whose cone point is `x` and whose legs are the structure maps of
the objects over `x`. A cocone `nerve W ⋆ Δ[0] ⟶ nerve C` given by a functor `F : W ⥤ Over x`
corresponds to the map `nerve W ⟶ nerve (Over x)` given by `F`
(`CategoryTheory.nerve.join_map_overCone`).

## Main definitions

* `CategoryTheory.nerve.overCone x`: the cocone on the nerve of `Over x` with cone point `x`.
* `CategoryTheory.nerve.sliceIso x`: the isomorphism `nerve (Over x) ≅ slice (const x)`.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.9.
-/

public section

open CategoryTheory Limits Opposite Simplicial SSet

universe w v u

namespace CategoryTheory.nerve

variable {C : Type (max u v)} [Category.{v} C]

section extend

variable {D : Type (max u v)} [Category.{v} D] {x : C}

/-- The functor on `WithTerminal D` given by a functor from `D` to the slice over `x`. It sends the
terminal object to `x`. -/
@[expose] def extendOver (G : D ⥤ Over x) : WithTerminal D ⥤ C :=
  WithTerminal.lift (G ⋙ Over.forget x) (fun d ↦ (G.obj d).hom) fun _ _ f ↦ Over.w (G.map f)

/-- The functor to the slice given by a functor on `WithTerminal D`. -/
@[expose] def restrictOver (H : WithTerminal D ⥤ C) : D ⥤ Over (H.obj .star) where
  obj _ := Over.mk (H.map (WithTerminal.homFrom _))
  map {_ d'} f := Over.homMk (H.map (WithTerminal.incl.map f))
    (H.map_comp (WithTerminal.incl.map f) (WithTerminal.homFrom d')).symm
  map_id _ := Over.OverMorphism.ext (H.map_id _)
  map_comp f g := Over.OverMorphism.ext
    (H.map_comp (WithTerminal.incl.map f) (WithTerminal.incl.map g))

private lemma extendOver_injective :
    Function.Injective (extendOver : (D ⥤ Over x) → (WithTerminal D ⥤ C)) := fun G G' h ↦ by
  have key : ∀ H H' : WithTerminal D ⥤ C, H = H' → HEq (restrictOver H) (restrictOver H') := by
    rintro H _ rfl
    rfl
  -- By definition `restrictOver (extendOver G)` is `G`.
  exact eq_of_heq (key _ _ h)

@[simp]
lemma extendOver_restrictOver (H : WithTerminal D ⥤ C) :
    extendOver (restrictOver H) = H := by
  refine Functor.hext (fun d ↦ by cases d <;> rfl) fun d d' f ↦ ?_
  cases d with
  | star => cases d' with
    | star => exact heq_of_eq (H.map_id _).symm
    | of d' => exact f.elim
  | of d => cases d' <;> rfl

lemma map_comp_extendOver {D' : Type (max u v)} [Category.{v} D'] (F : D' ⥤ D) (G : D ⥤ Over x) :
    WithTerminal.map F ⋙ extendOver G = extendOver (F ⋙ G) := by
  refine Functor.hext (fun d ↦ by cases d <;> rfl) fun d d' f ↦ ?_
  cases d <;> cases d' <;> first | exact f.elim | rfl

end extend

variable (x : C)

/-- The cocone on the nerve of the slice over `x`, with cone point `x` and with legs the structure
maps of the objects over `x`. -/
noncomputable def overCone : join (nerve (Over x)) Δ[0] ⟶ nerve C :=
  joinWithTerminal (Over x) ≫ nerveMap (extendOver (𝟭 (Over x)))

@[reassoc]
lemma inl_overCone : join.inl _ _ ≫ overCone x = nerveMap (Over.forget x) := by
  rw [overCone, inl_joinWithTerminal_assoc]
  rfl

lemma inr_overCone : join.inr _ _ ≫ overCone x = const (nerveEquiv.symm x) := by
  rw [overCone, inr_joinWithTerminal_assoc]
  exact const_comp _ _

variable {x}

/-- The cocone on the nerve of `D` given by a functor from `D` to the slice over `x`. -/
@[reassoc]
lemma join_map_overCone {D : Type (max u v)} [Category.{v} D] (G : D ⥤ Over x) :
    join.map (nerveMap G) (𝟙 _) ≫ overCone x = joinWithTerminal D ≫ nerveMap (extendOver G) := by
  rw [overCone, join_map_nerveMap_joinWithTerminal_assoc]
  exact congrArg (joinWithTerminal D ≫ nerveMap ·) (map_comp_extendOver G (𝟭 _))

section simplex

attribute [local instance] uliftCategory

variable (n : ℕ)

/-- The linear order `Fin (n + 1)` as a category in larger universes. -/
private abbrev Chain : Type w := ULiftHom.{v} (ULift.{w} (Fin (n + 1)))

private abbrev chainDown : Chain.{max u v, v} n ⥤ Fin (n + 1) := ULiftHom.down ⋙ ULift.downFunctor

private abbrev chainUp : Fin (n + 1) ⥤ Chain.{max u v, v} n := ULift.upFunctor ⋙ ULiftHom.up

/-- The chain with a terminal object added is the next chain. -/
private def chainSucc : WithTerminal (Chain.{max u v, v} n) ⥤ Fin (n + 2) :=
  WithTerminal.lift (chainDown n ⋙ Fin.castSuccOrderEmb.monotone.functor)
    (fun _ ↦ homOfLE (Fin.le_last _)) fun _ _ _ ↦ Subsingleton.elim _ _

/-- The comparison of `Δ[n] ⋆ Δ[0]` with the nerve of the chain with a terminal object added. -/
private noncomputable def chainCone :
    join Δ[n] Δ[0] ⟶ nerve (WithTerminal (Chain.{max u v, v} n)) :=
  join.map ((SSet.yonedaEquiv (X := nerve (Chain.{max u v, v} n))).symm (chainUp n)) (𝟙 _) ≫
    joinWithTerminal _

private lemma yonedaEquiv_comp_toStdSimplex_apply {D : Type u} [Category.{v} D] {m k : ℕ}
    (K : D ⥤ Fin (k + 1)) (s : ComposableArrows D m) (i : Fin (m + 1)) :
    SSet.yonedaEquiv ((SSet.yonedaEquiv (X := nerve D)).symm s ≫ toStdSimplex K) i =
      K.obj (s.obj i) := by
  rw [SSet.yonedaEquiv_comp]
  refine (congrArg (fun z : (nerve D) _⦋m⦌ ↦ (toStdSimplex K).app (op ⦋m⦌) z i)
    (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  exact toStdSimplex_app_apply K s i

@[reassoc]
private lemma chainCone_comp :
    chainCone.{v, u} n ≫ toStdSimplex (chainSucc n) = (join.joinVertexIso ⦋n⦌).hom := by
  refine join.hom_ext_stdSimplex ?_ ?_
  · refine ((join.inl_map_assoc _ _ _).trans
      (congrArg (_ ≫ ·) (inl_joinWithTerminal_assoc _))).trans
        (Eq.trans ?_ (join.inl_comp_joinVertexIso_hom ⦋n⦌).symm)
    refine SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_)
    refine Eq.trans (b := i.castSucc) ?_ ?_
    · rw [nerveMap_comp_toStdSimplex]
      exact yonedaEquiv_comp_toStdSimplex_apply (D := Chain.{max u v, v} n)
        (WithTerminal.incl ⋙ chainSucc.{v, u} n) (chainUp.{v, u} n) i
    · refine Eq.trans ?_ (stdSimplex.yonedaEquiv_map_apply (a := n + 1) _ i).symm
      exact (SimplexCategory.joinVertexInl_apply ⦋n⦌ i).symm
  · refine ((join.inr_map_assoc _ _ _).trans
      ((Category.id_comp _).trans (inr_joinWithTerminal_assoc _))).trans
        (Eq.trans ?_ (join.inr_comp_joinVertexIso_hom ⦋n⦌).symm)
    refine SSet.yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_)
    refine Eq.trans (b := Fin.last (n + 1)) ?_ ?_
    · exact (congrArg (fun z : Δ[n + 1] _⦋0⦌ ↦ z i) ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg ((toStdSimplex (chainSucc n)).app _) (SSet.yonedaEquiv_const _)))).trans
        (toStdSimplex_app_apply _ _ i)
    · refine Eq.trans ?_ (stdSimplex.yonedaEquiv_map_apply (a := n + 1) _ i).symm
      rw [SimplexCategory.joinVertexInr_mk]
      rfl

private lemma mono_chainSucc : Mono (toStdSimplex (chainSucc.{v, u} n)) := by
  have hobj : Function.Injective (chainSucc.{v, u} n).obj := fun a b h ↦ by
    cases a with
    | star => cases b with
      | star => rfl
      | of b => exact absurd h.symm (Fin.castSucc_lt_last _).ne
    | of a => cases b with
      | star => exact absurd h (Fin.castSucc_lt_last _).ne
      | of b => exact congrArg WithTerminal.of (ULift.down_injective (Fin.castSucc_injective _ h))
  have hthin (a b : WithTerminal (Chain.{max u v, v} n)) : Subsingleton (a ⟶ b) := by
    refine ⟨fun f g ↦ ?_⟩
    cases a <;> cases b
    · exact ULift.down_injective (Subsingleton.elim _ _)
    · rfl
    · exact f.elim
    · rfl
  refine (NatTrans.mono_iff_mono_app _).2 fun m ↦ (mono_iff_injective _).2 fun s t h ↦ ?_
  induction m using Opposite.rec with | op m
  induction m using SimplexCategory.rec with | _ m
  refine Functor.ext (F := s) (G := t) (fun i ↦ hobj ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact ((toStdSimplex_app_apply _ s i).symm.trans (DFunLike.congr_fun h i)).trans
    (toStdSimplex_app_apply _ t i)

private instance : IsIso (chainCone.{v, u} n) := by
  have := mono_chainSucc.{v, u} n
  have h := chainCone_comp.{v, u} n
  have : IsSplitEpi (toStdSimplex (chainSucc.{v, u} n)) :=
    ⟨⟨(join.joinVertexIso ⦋n⦌).inv ≫ chainCone n, by
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id _))⟩⟩
  have : IsIso (toStdSimplex (chainSucc.{v, u} n)) := isIso_of_mono_of_isSplitEpi _
  have : IsIso (chainCone.{v, u} n ≫ toStdSimplex (chainSucc n)) :=
    h ▸ (inferInstance : IsIso (join.joinVertexIso ⦋n⦌).hom)
  exact IsIso.of_isIso_comp_right _ (toStdSimplex (chainSucc n))

/-- Strings of objects over `x` correspond to functors on the chain with a terminal object added. -/
private def chainEquiv : ComposableArrows (Over x) n ≃ (Chain.{max u v, v} n ⥤ Over x) where
  toFun s := chainDown n ⋙ s
  invFun G := chainUp n ⋙ G
  left_inv _ := rfl
  right_inv _ := rfl

private lemma join_map_yonedaEquiv_symm_overCone (G : Chain.{max u v, v} n ⥤ Over x) :
    join.map ((SSet.yonedaEquiv (X := nerve (Over x))).symm ((chainEquiv n).symm G)) (𝟙 _) ≫
      overCone x = chainCone n ≫ nerveMap (extendOver G) := by
  rw [chainCone, Category.assoc, ← join_map_overCone, ← Category.assoc, ← join.map_comp,
    Category.comp_id]
  rfl

end simplex

/-- The map from the nerve of the slice over `x` to the slice of the nerve over `x`. -/
private noncomputable def sliceMap (x : C) :
    nerve (Over x) ⟶ slice (const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C) :=
  slice.homEquiv.symm ⟨overCone x, inr_overCone x⟩

private lemma isIso_sliceMap (x : C) : IsIso (sliceMap x) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun ⟨m⟩ ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals induction m using SimplexCategory.rec with | _ n
  · intro s t h
    have key : (chainCone n ≫ nerveMap (extendOver (chainEquiv n s)) : _ ⟶ nerve C) =
        chainCone n ≫ nerveMap (extendOver (chainEquiv n t)) := by
      rw [← join_map_yonedaEquiv_symm_overCone, ← join_map_yonedaEquiv_symm_overCone]
      exact ((slice.homEquiv_symm_app_coe _ s).symm.trans
        (congrArg (fun a ↦ (slice.objEquiv a).val) h)).trans (slice.homEquiv_symm_app_coe _ t)
    exact (chainEquiv n).injective (extendOver_injective
      (TauCeti.nerveMap_injective ((cancel_epi _).1 key)))
  · intro c
    obtain ⟨c, rfl⟩ := slice.objEquiv.symm.surjective c
    obtain ⟨H, hH⟩ : ∃ H : WithTerminal (Chain.{max u v, v} n) ⥤ C,
        chainCone n ≫ nerveMap H = c.val :=
      ⟨chainSucc n ⋙ (SSet.yonedaEquiv ((join.joinVertexIso ⦋n⦌).inv ≫ c.val) :
        ComposableArrows C (n + 1)), by
        refine (congrArg (chainCone n ≫ ·)
          (toStdSimplex_comp_yonedaEquiv_symm (chainSucc n) _).symm).trans ?_
        exact ((congrArg (chainCone n ≫ toStdSimplex _ ≫ ·)
          (SSet.yonedaEquiv.symm_apply_apply _)).trans (chainCone_comp_assoc n _)).trans
            (Iso.hom_inv_id_assoc _ _)⟩
    have hx : H.obj .star = x := by
      have h : join.inr _ _ ≫ chainCone n ≫ nerveMap H = const (nerveEquiv.symm x) :=
        hH ▸ c.property
      rw [chainCone, Category.assoc, join.inr_map_assoc, inr_joinWithTerminal_assoc] at h
      have h' := (SSet.yonedaEquiv_const (X := nerve C) _).symm.trans
        ((congrArg SSet.yonedaEquiv
          ((const_comp _ _).symm.trans ((Category.id_comp _).symm.trans h))).trans
          (SSet.yonedaEquiv_const _))
      exact congrArg nerveEquiv h'
    subst hx
    refine ⟨(chainEquiv n).symm (restrictOver H), slice.objEquiv.injective (Subtype.ext ?_)⟩
    refine (slice.homEquiv_symm_app_coe _ _).trans
      ((join_map_yonedaEquiv_symm_overCone n _).trans ?_)
    rw [extendOver_restrictOver, Equiv.apply_symm_apply, hH]

/-- The nerve of the slice category over `x` is the slice of the nerve over the vertex `x`. -/
noncomputable def sliceIso (x : C) :
    nerve (Over x) ≅ slice (const (nerveEquiv.symm x) : Δ[0] ⟶ nerve C) :=
  have := isIso_sliceMap x
  asIso (sliceMap x)

/-- The isomorphism of `nerve (Over x)` with the slice corresponds to the cocone `overCone x`. -/
lemma homEquiv_sliceIso_hom_coe (x : C) :
    (slice.homEquiv (sliceIso x).hom).val = overCone x := by
  rw [sliceIso, asIso_hom, sliceMap, Equiv.apply_symm_apply]

/-- The map to the slice over `x` classified by the cocone of a functor to `Over x` is the map of
nerves given by this functor. -/
lemma nerveMap_comp_sliceIso_hom {D : Type (max u v)} [Category.{v} D] {x : C} (G : D ⥤ Over x) :
    nerveMap G ≫ (sliceIso x).hom = slice.homEquiv.symm
      ⟨joinWithTerminal D ≫ nerveMap (extendOver G), by
        rw [← join_map_overCone, join.inr_map_assoc, Category.id_comp, inr_overCone]⟩ := by
  refine slice.hom_ext ?_
  rw [slice.homEquiv_comp_coe, homEquiv_sliceIso_hom_coe, Equiv.apply_symm_apply,
    join_map_overCone]

/-- The projection from the slice over `x` is the forgetful functor. -/
@[reassoc]
lemma sliceIso_hom_comp_π (x : C) :
    (sliceIso x).hom ≫ slice.π _ = nerveMap (Over.forget x) := by
  rw [slice.comp_π, homEquiv_sliceIso_hom_coe, inl_overCone]

end CategoryTheory.nerve
