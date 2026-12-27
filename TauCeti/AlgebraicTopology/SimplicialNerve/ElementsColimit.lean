/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.NerveFiberColimit
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Elements of simplicial copresheaves over filtered diagrams

Let `M` be a Kan-valued simplicial copresheaf on a locally Kan simplicial category `C`, let
`G : D ⥤ C` be a strict filtered diagram, and let `G ⟶ X` be a cocone which `M` sends to a colimit
cocone of simplicial sets. We prove that the elements of `M` over the nerve of `D` are weakly
equivalent to the explicit model for the fibre of the elements over `X`. We conclude that the
elements of `M` do not change up to weak homotopy equivalence when the terminal object is added to
the diagram. In terms of the quasicategory `N(C)`, this says that the functor to spaces given by `M`
sends the cocone to a colimit cocone.

## Main results

* `CategoryTheory.SimplicialCopresheaf.isWeakHomotopyEquivalence_transport_of_isColimit`

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4 and §5.3.4.
-/

public section

open CategoryTheory EnrichedCategory Simplicial Opposite Limits

universe v u

namespace CategoryTheory.SimplicialCopresheaf

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : SimplicialCopresheaf C)
  {D : Type (max u v)} [SmallCategory D]

/-- The elements of `M` over the nerve of the category `D`, for a functor `G : D ⥤ C`. -/
noncomputable def elementsOver (G : D ⥤ C) : SSet.{max u v} :=
  pullback M.elementsπ (nerveToSimplicialNerve G)

/-- The projection from the elements over the nerve of `D` to the elements. -/
noncomputable def elementsOverFst (G : D ⥤ C) : M.elementsOver G ⟶ M.elements :=
  pullback.fst _ _

/-- The projection from the elements over the nerve of `D` to the nerve of `D`. -/
noncomputable def elementsOverSnd (G : D ⥤ C) : M.elementsOver G ⟶ nerve D :=
  pullback.snd _ _

lemma isPullback_elementsOver (G : D ⥤ C) : IsPullback (M.elementsOverFst G) (M.elementsOverSnd G)
    M.elementsπ (nerveToSimplicialNerve G) :=
  .of_hasPullback _ _

variable {G : D ⥤ C} {X : C}

/-- The map from the elements over the nerve of `D` to the model for the fibre over `X`, for a
cocone on `G` with cone point `X`. -/
noncomputable def elementsOverTransport (s : G ⟶ (Functor.const D).obj X) :
    M.elementsOver G ⟶ fiberModel.{u, v}.obj (M.obj X) :=
  transport _ _ (M.isPullback_elementsOver G).w s

private lemma transport_congr {L : Type (max u v)} [SmallCategory L] {T : L ⥤ C}
    {P : SSet.{max u v}} {a a' : P ⟶ M.elements} {b b' : P ⟶ nerve L}
    {s s' : T ⟶ (Functor.const L).obj X} (ha : a = a') (hb : b = b') (hs : s = s') (w w') :
    transport a b w s = transport a' b' w' s' := by
  subst ha hb hs
  rfl

section

variable (G)

/-- The canonical cocone on the restriction of `G` to the category of objects over `x`. -/
@[simps]
private def overCocone (x : D) : Over.forget x ⋙ G ⟶ (Functor.const (Over x)).obj (G.obj x) where
  app i := G.map i.hom
  naturality i j f := by
    refine (G.map_comp _ _).symm.trans ?_
    exact (congrArg G.map (Over.w f)).trans (Category.comp_id _).symm

private lemma overPart_w (x : D) :
    (overPartFst (M.elementsOverSnd G) x ≫ M.elementsOverFst G) ≫ M.elementsπ =
      overPartSnd (M.elementsOverSnd G) x ≫ nerveToSimplicialNerve (Over.forget x ⋙ G) := by
  rw [Category.assoc, (M.isPullback_elementsOver G).w, (isPullback_overPart _ x).w_assoc]
  rfl

/-- The map from the part of the elements over the objects over `x` to the model for the fibre over
`G x`. -/
private noncomputable def overPartTransport :
    overPart (M.elementsOverSnd G) ⟶ G ⋙ M.toFunctor ⋙ fiberModel.{u, v} where
  app x := transport _ _ (M.overPart_w G x) (overCocone G x)
  naturality x y f := by
    let p := M.elementsOverSnd G
    let s : Over.forget x ⋙ G ⟶ (Functor.const (Over x)).obj (G.obj y) :=
      Functor.whiskerLeft (Over.map f) (overCocone G y)
    have hs : s = overCocone G x ≫ (Functor.const _).map (G.map f) := by
      ext i
      exact G.map_comp i.hom f
    refine (comp_transport _ _ _ _ _).trans ?_
    refine (M.transport_congr (T := Over.forget y ⋙ G) (a' := overPartFst p x ≫ M.elementsOverFst G)
      (b' := overPartSnd p x ≫ nerveMap (Over.map f)) (overPart_map_fst_assoc p f _)
      (overPart_map_snd p f) rfl _ (M.overPart_w G x)).trans ?_
    refine (transport_whiskerLeft _ (overPartSnd p x) (Over.map f) (M.overPart_w G x)
      (overCocone G y)).symm.trans ?_
    exact (M.transport_congr rfl rfl hs (M.overPart_w G x) (M.overPart_w G x)).trans
      (transport_postcomp _ _ _ _ _)

private lemma isIso_fiberToOverPart_comp (x : D) :
    IsIso (fiberToOverPart (M.elementsOverSnd G) x ≫ (M.overPartTransport G).app x) := by
  let p := M.elementsOverSnd G
  have hl : IsIso ((overCocone G x).app (Over.mk (𝟙 x))) := by
    rw [overCocone_app]
    exact inferInstanceAs (IsIso (G.map (𝟙 x)))
  have h := comp_transport _ _ (M.overPart_w G x) (overCocone G x) (fiberToOverPart p x)
  refine h ▸ isIso_transport _ _ _ _ (Over.mk (𝟙 x)) (fun n y ↦ ?_) fun n e he ↦ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberToOverPart_snd p x) n) y).trans ?_
    rfl
  · let l : ComposableArrows D n.unop.len := (Functor.const _).obj x
    let z := (M.isPullback_elementsOver G).map ((evaluation _ _).obj n)
    obtain ⟨y, hy, hy'⟩ := Types.exists_of_isPullback z e l he
    refine ⟨⟨y, (mem_fiber_iff _ _ _).2 hy'⟩, ?_, fun y' h' ↦ Subtype.ext ?_⟩
    · refine .trans ?_ hy
      exact congrArg ((M.elementsOverFst G).app n) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (fiberToOverPart_fst p x) n) _)
    · refine Types.ext_of_isPullback z (.trans ?_ (h'.trans hy.symm))
        (((mem_fiber_iff _ _ _).1 y'.property).trans hy'.symm)
      exact (congrArg ((M.elementsOverFst G).app n) (ConcreteCategory.congr_hom
        (NatTrans.congr_app (fiberToOverPart_fst p x) n) _)).symm

end

/-- **The elements of a copresheaf over a filtered diagram.** If `M` sends a cocone on a filtered
diagram to a colimit cocone, then the elements of `M` over the diagram are weakly equivalent to the
model for the fibre over the cone point. -/
theorem isWeakHomotopyEquivalence_transport_of_isColimit [IsFiltered D] [EssentiallySmall.{v} D]
    [LeftFibration M.elementsπ] (s : G ⟶ (Functor.const D).obj X)
    (hs : IsColimit (M.toFunctor.mapCocone ⟨X, s⟩)) :
    IsWeakHomotopyEquivalence (M.elementsOverTransport s) := by
  have : LeftFibration (M.elementsOverSnd G) := .of_isPullback (M.isPullback_elementsOver G)
  have : IsFiltered (SmallModel.{v} D) := .of_equivalence (equivSmallModel.{v} D)
  have : PreservesColimitsOfShape D fiberModel.{u, v} :=
    preservesColimitsOfShape_of_equiv (equivSmallModel.{v} D).symm _
  refine isWeakHomotopyEquivalence_of_overPart (M.elementsOverSnd G)
    (isColimitOfPreserves fiberModel.{u, v} hs) (M.overPartTransport G) (fun x ↦ ?_) _ fun x ↦ ?_
  · have := M.isIso_fiberToOverPart_comp G x
    exact .of_isIso _
  · let p := M.elementsOverSnd G
    refine (comp_transport _ _ _ _ _).trans ?_
    refine (M.transport_congr rfl (isPullback_overPart p x).w rfl _ (M.overPart_w G x)).trans ?_
    refine (transport_whiskerLeft _ (overPartSnd p x) (Over.forget x) (M.overPart_w G x)
      s).symm.trans ?_
    refine (M.transport_congr rfl rfl ?_ (M.overPart_w G x) (M.overPart_w G x)).trans
      (transport_postcomp _ _ _ _ _)
    ext i
    exact ((s.naturality i.hom).trans (Category.comp_id _)).symm

end CategoryTheory.SimplicialCopresheaf
