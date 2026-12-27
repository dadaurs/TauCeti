/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.NerveFiberColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Comma
public import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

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

* `CategoryTheory.SimplicialCopresheaf.isWeakHomotopyEquivalence_transport_of_isColimit`.
* `CategoryTheory.SimplicialCopresheaf.isWeakHomotopyEquivalence_comma_map`: mapping spaces commute
  with strict filtered colimits.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4 and §5.3.4.
-/

public section

open CategoryTheory EnrichedCategory Simplicial Opposite Limits

universe w v u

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

private theorem isWeakHomotopyEquivalence_transport [IsFiltered D] [LeftFibration M.elementsπ]
    (s : G ⟶ (Functor.const D).obj X)
    (hs : IsColimit ((M.toFunctor ⋙ fiberModel.{u, v}).mapCocone ⟨X, s⟩)) :
    IsWeakHomotopyEquivalence (M.elementsOverTransport s) := by
  have : LeftFibration (M.elementsOverSnd G) := .of_isPullback (M.isPullback_elementsOver G)
  refine isWeakHomotopyEquivalence_of_overPart (M.elementsOverSnd G) hs (M.overPartTransport G)
    (fun x ↦ ?_) _ fun x ↦ ?_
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

/-- **The elements of a copresheaf over a filtered diagram.** If `M` sends a cocone on a filtered
diagram to a colimit cocone, then the elements of `M` over the diagram are weakly equivalent to the
model for the fibre over the cone point. -/
theorem isWeakHomotopyEquivalence_transport_of_isColimit [IsFiltered D] [EssentiallySmall.{v} D]
    [LeftFibration M.elementsπ] (s : G ⟶ (Functor.const D).obj X)
    (hs : IsColimit (M.toFunctor.mapCocone ⟨X, s⟩)) :
    IsWeakHomotopyEquivalence (M.elementsOverTransport s) := by
  have : IsFiltered (SmallModel.{v} D) := .of_equivalence (equivSmallModel.{v} D)
  have : PreservesColimitsOfShape D fiberModel.{u, v} :=
    preservesColimitsOfShape_of_equiv (equivSmallModel.{v} D).symm _
  exact M.isWeakHomotopyEquivalence_transport s (isColimitOfPreserves fiberModel.{u, v} hs)

section WithTerminal

/-- The cocone on the nerve of `D` in the nerve of the category obtained from `D` by adding a
terminal object, as a map from the join. -/
lemma exists_join_nerve_withTerminal (D : Type w) [SmallCategory D] :
    ∃ φ : join (nerve D) Δ[0] ⟶ nerve (WithTerminal D),
    join.inl _ _ ≫ φ = nerveMap WithTerminal.incl ∧
      join.inr _ _ ≫ φ = const (nerveEquiv.symm WithTerminal.star) := by
  have h : (nerve (WithTerminal D)).IsTerminalVertex (nerveEquiv.symm WithTerminal.star) :=
    (nerve.isTerminalVertex_iff _).2 ⟨WithTerminal.starTerminal⟩
  obtain ⟨c, hc⟩ := h.exists_coslice_π_app_eq (nerveMap (WithTerminal.incl (C := D)))
  refine ⟨(coslice.objEquiv c).val, (coslice.objEquiv c).property, ?_⟩
  rw [eq_const_yonedaEquiv (join.inr _ _ ≫ _), ← coslice.π_app, hc]

variable (H : WithTerminal D ⥤ C)

/-- The cocone on `H` given by its value at the terminal object. -/
@[expose]
def starCocone : H ⟶ (Functor.const _).obj (H.obj .star) where
  app i := H.map (WithTerminal.starTerminal.from i)
  naturality i j f := by
    refine (H.map_comp _ _).symm.trans ?_
    exact (congrArg H.map (WithTerminal.starTerminal.hom_ext _ _)).trans (Category.comp_id _).symm

private lemma isWeakHomotopyEquivalence_transport_starCocone [LeftFibration M.elementsπ] :
    IsWeakHomotopyEquivalence (M.elementsOverTransport (starCocone H)) := by
  have : HasTerminal (WithTerminal D) := WithTerminal.starTerminal.hasTerminal
  have : IsFiltered (WithTerminal D) := .of_hasTerminal _
  let F := H ⋙ M.toFunctor ⋙ fiberModel.{u, v}
  exact M.isWeakHomotopyEquivalence_transport _
    ((colimitOfDiagramTerminal WithTerminal.starTerminal F).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun i ↦ Category.comp_id _))

/-- **Mapping spaces commute with strict filtered colimits.** Let `H` be a functor from the
category obtained from a filtered category `D` by adding a terminal object to the simplicial
category `C`, and let `x` be an object of the simplicial nerve whose mapping spaces are given by a
Kan-valued copresheaf `M`, in the sense that `x` is the image of an initial vertex of the elements
of `M`. If `M` sends the cocone given by `H` to a colimit cocone of simplicial sets, then the
objects of `D` under `x` are weakly equivalent to the objects of `D ⋆ Δ[0]` under `x`. -/
theorem isWeakHomotopyEquivalence_comma_map [IsFiltered D] [EssentiallySmall.{v} D]
    [LeftFibration M.elementsπ] {e : M.elements _⦋0⦌} (he : M.elements.IsInitialVertex e)
    (hH : IsColimit (M.toFunctor.mapCocone
      ⟨H.obj .star, Functor.whiskerLeft WithTerminal.incl (starCocone H)⟩))
    {φ : join (nerve D) Δ[0] ⟶ nerve (WithTerminal D)}
    (hφ : join.inl _ _ ≫ φ = nerveMap WithTerminal.incl)
    (hφ' : join.inr _ _ ≫ φ = const (nerveEquiv.symm WithTerminal.star)) :
    IsWeakHomotopyEquivalence (comma.map (i := φ ≫ nerveToSimplicialNerve H)
      (b := M.elementsπ.app _ e) (join.inl (nerve D) Δ[0]) rfl) := by
  rw [comma.isWeakHomotopyEquivalence_map_iff_of_leftFibration M.elementsπ he]
  let ρ := M.elementsπ
  let i := φ ≫ nerveToSimplicialNerve H
  let G := WithTerminal.incl ⋙ H
  have hG : join.inl (nerve D) Δ[0] ≫ i = nerveToSimplicialNerve G := by
    rw [reassoc_of% hφ]
    rfl
  let P₁ := M.isPullback_elementsOver G
  let P₂ := M.isPullback_elementsOver H
  let Q := IsPullback.of_hasPullback i ρ
  let t₂ : pullback i ρ ⟶ M.elementsOver H := P₂.lift (pullback.snd _ _) (pullback.fst _ _ ≫ φ)
    (by rw [Category.assoc]; exact pullback.condition.symm)
  -- Both inclusions of the cone point are right anodyne.
  have ht₂ : IsWeakHomotopyEquivalence t₂ := by
    have : LeftFibration (M.elementsOverSnd H) := .of_isPullback P₂
    have : LeftFibration (pullback.fst i ρ) := .of_isPullback Q.flip
    have sq : IsPullback (pullback.fst i ρ) t₂ φ (M.elementsOverSnd H) :=
      .of_bot (by rw [P₂.lift_fst]; exact Q) (P₂.lift_snd _ _ _).symm P₂.flip
    have sq' := IsPullback.of_hasPullback (join.inr (nerve D) Δ[0]) (pullback.fst i ρ)
    have hs : (nerve (WithTerminal D)).IsTerminalVertex (nerveEquiv.symm WithTerminal.star) :=
      (nerve.isTerminalVertex_iff _).2 ⟨WithTerminal.starTerminal⟩
    have h₁ := anodyneExtensions.isWeakHomotopyEquivalence
      (rightAnodyneExtensions_le_anodyneExtensions _
        ((join.rightAnodyneExtensions_inr (nerve D)).of_isPullback sq'))
    have h₂ := anodyneExtensions.isWeakHomotopyEquivalence
      (rightAnodyneExtensions_le_anodyneExtensions _
        ((hφ' ▸ hs.rightAnodyneExtensions_const).of_isPullback (sq'.paste_vert sq)))
    exact .of_precomp (pullback.snd (join.inr (nerve D) Δ[0]) (pullback.fst i ρ)) _
  -- The two maps to the model for the fibre are weak homotopy equivalences.
  let s := Functor.whiskerLeft WithTerminal.incl (starCocone H)
  have h₁ : IsWeakHomotopyEquivalence (M.elementsOverTransport s) :=
    M.isWeakHomotopyEquivalence_transport_of_isColimit s hH
  have h₂ := M.isWeakHomotopyEquivalence_transport_starCocone H
  let m := pullback.map (join.inl _ _ ≫ i) ρ i ρ (join.inl (nerve D) Δ[0]) (𝟙 _) (𝟙 _)
    (by simp) (by simp)
  let t₁ : pullback (join.inl _ _ ≫ i) ρ ≅ M.elementsOver G :=
    (IsPullback.of_hasPullback _ ρ).flip.isoIsPullback _ _ (hG.symm ▸ P₁)
  have hm : t₁.hom ≫ M.elementsOverTransport s =
      m ≫ t₂ ≫ M.elementsOverTransport (starCocone H) := by
    have w : pullback.snd (join.inl _ _ ≫ i) ρ ≫ M.elementsπ =
        pullback.fst _ _ ≫ nerveToSimplicialNerve G := by
      rw [← hG]
      exact pullback.condition.symm
    refine ((comp_transport _ _ _ _ _).trans (M.transport_congr (a' := pullback.snd _ _)
      (b' := pullback.fst _ _) ?_ ?_ rfl _ w)).trans (.trans ?_ (congrArg (m ≫ ·)
        (comp_transport _ _ _ _ _)).symm)
    · exact IsPullback.isoIsPullback_hom_fst _ _ _ _
    · exact IsPullback.isoIsPullback_hom_snd _ _ _ _
    refine .trans ?_ (comp_transport _ _ _ _ _).symm
    refine (transport_whiskerLeft _ _ WithTerminal.incl w (starCocone H)).trans
      (M.transport_congr ?_ ?_ rfl _ _)
    · rw [P₂.lift_fst]
      simp [m]
    · rw [P₂.lift_snd, pullback.lift_fst_assoc, Category.assoc, hφ]
  have := IsWeakHomotopyEquivalence.of_isIso t₁.hom
  have : IsWeakHomotopyEquivalence (m ≫ t₂ ≫ M.elementsOverTransport (starCocone H)) :=
    hm ▸ inferInstance
  exact .of_postcomp m (t₂ ≫ M.elementsOverTransport (starCocone H))

end WithTerminal

end CategoryTheory.SimplicialCopresheaf
