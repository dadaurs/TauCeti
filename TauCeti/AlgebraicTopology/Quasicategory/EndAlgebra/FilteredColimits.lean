/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalFilteredColimit
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.EndFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberLimit
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjunctionRetract
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.ColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Retract
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ModuleAdjunction
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.ModuleObject
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.StageFactorization
import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.UndercategoryPresentable
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ULift
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.ULiftDescent

/-!
# The functor `End(1)` preserves filtered colimits

Let `C` be a `κ`-presentably symmetric monoidal quasicategory. We show that the functor
`End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)` preserves `κ`-filtered colimits. Together with its fully
faithful left adjoint `A ↦ Mod_A(C)`, this completes Theorem 3.11 of Scholze's *Geometry and Higher
Category Theory*: the functor `A ↦ Mod_A(C)` is a morphism of `Pr^L_κ`.

By the adjunction, it suffices that `A ↦ Mod_A(C)` preserves `κ`-compact objects. The `κ`-compact
commutative algebras are generated under `κ`-small colimits by the free algebras on `κ`-compact
objects `a` of `C`. For these, `Mod_A(C)` corepresents the functor `D ↦ Hom(a, End_D(1))`, and maps
from `a` to `End_D(1)` for a `κ`-filtered colimit `D` come from a stage of the colimit.

## Main results

* `SSet.UniversalPresentableFamily.isCardinalCompact_leftAdjoint`: the left adjoint preserves
  `κ`-compact objects.
* `SSet.UniversalPresentableFamily.EndFunctor.preservesCardinalFilteredColimits_functor`: the
  functor `End(1)` preserves `κ`-filtered colimits.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe w u v

open CategoryTheory Opposite Simplicial TauCeti SSet.InfinityOperad

namespace SSet

open QCat HomotopyCategory

open Functor.weightedNerve (π fiberIso)

private lemma isEquivalence_mapHomotopyCategory_hom {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] (e : X ≅ Y) : (mapHomotopyCategory e.hom).IsEquivalence := by
  let i : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk e.hom
  have : IsIso i := ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ e.hom_inv_id,
    ObjectProperty.hom_ext _ e.inv_hom_id⟩
  exact (IsCategoricalEquivalence.of_isIso i).isEquivalence_mapHomotopyCategory

private lemma isCardinalCompact_hom_app_iff {κ : Cardinal.{w}} {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] (e : X ≅ Y) (x : X _⦋0⦌) :
    IsCardinalCompact (e.hom.app _ x) κ ↔ IsCardinalCompact x κ := by
  let i : (⟨X, inferInstance⟩ : QCat.{u}) ⟶ ⟨Y, inferInstance⟩ := ObjectProperty.homMk e.hom
  have : IsIso i := ⟨ObjectProperty.homMk e.inv, ObjectProperty.hom_ext _ e.hom_inv_id,
    ObjectProperty.hom_ext _ e.inv_hom_id⟩
  exact (IsCategoricalEquivalence.of_isIso i).isCardinalCompact_iff x κ

private lemma isEquivalence_uliftDown (X : SSet.{u}) [X.Quasicategory] :
    (uliftDown.{v} X).IsEquivalence where
  essSurj := ⟨fun x ↦ by
    obtain ⟨x, rfl⟩ := objEquiv.symm.surjective x
    exact ⟨HomotopyCategory.mk ⟨x⟩, ⟨Iso.refl _⟩⟩⟩

/-- The functor on homotopy categories of a universe lift. -/
private noncomputable def mapUliftIso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) : mapHomotopyCategory (uliftFunctor.{v}.map f) ⋙ uliftDown.{v} Y ≅
      uliftDown.{v} X ⋙ mapHomotopyCategory f :=
  NatIso.ofComponents (fun x ↦ Iso.refl _) (by
    intro x y φ
    obtain ⟨x, rfl⟩ := objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := objEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := homMk_surjective φ
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (uliftDown.{v} Y).map ((mapHomotopyCategory (uliftFunctor.{v}.map f)).map (homMk e)) =
      (mapHomotopyCategory f).map ((uliftDown.{v} X).map (homMk e))
    rw [mapHomotopyCategory_map_homMk, uliftDown_map_homMk]
    refine (uliftDown_map_homMk _).trans
      ((congrArg homMk (Edge.ext ?_)).trans (mapHomotopyCategory_map_homMk _ _).symm)
    refine Eq.trans ?_ (Edge.map_edge _ _).symm
    rw [Edge.down_edge, Edge.map_edge, Edge.down_edge]
    rfl)

private noncomputable def invObjIso {B B' : Type*} [Category* B] [Category* B'] (G : B ⥤ B')
    [G.IsEquivalence] {b : B} {b' : B'} (h : b' = G.obj b) : G.inv.obj b' ≅ b :=
  G.inv.mapIso (eqToIso h) ≪≫ (G.asEquivalence.unitIso.app b).symm

namespace UniversalPresentableFamily

variable {κ : Cardinal.{w}} {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}
  (S : UniversalPresentableFamily hκ hκ')

/-- **The left adjoint of `End(1)` preserves `κ`-compact objects.** -/
theorem isCardinalCompact_leftAdjoint {c : S.base _⦋0⦌}
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {u₀ : ((S.member c).obj (.mk 0)) _⦋0⦌} (hR : IsEndFunctor S.family.functor c u₀ R)
    {L : (⟨uliftFunctor.{w + 2}.obj (commAlgebras (π (S.member c)) : SSet), inferInstance⟩ :
        QCat.{w + 2}) ⟶
          ⟨uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1}), inferInstance⟩}
    (adj : Bicategory.Adjunction L (ObjectProperty.homMk (uliftFunctor.{w + 2}.map R)))
    (x : (uliftFunctor.{w + 2}.obj (commAlgebras (π (S.member c)) : SSet)) _⦋0⦌)
    (hx : IsCardinalCompact x κ) : IsCardinalCompact (L.hom.app _ x) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have hq := S.isCardinalPresentablyMonoidal_member c
  obtain ⟨_, F, ⟨adjF⟩, -, hF⟩ := hq.isCardinalAccessible_algebraFunctors hκ'
  obtain ⟨_, _⟩ := S.isPresentable_undercategory c
  obtain ⟨_, _⟩ := S.isPresentable_commAlgebras_member c
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 2}
    (uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})) κ
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 2}
    (uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})) κ
  let e := commAlgebrasIso (π (S.member c))
  let f : (fiber (π (S.member c)) (FinPointed.mk 1).vertex : SSet) ≅ (S.member c).obj (.mk 1) :=
    fiberIso (S.member c) (.mk 1)
  let T (z : (algebraFunctors (π (S.member c))) _⦋0⦌) :
      (uliftFunctor.{w + 2}.obj (cosliceModel S.base c : SSet.{w + 1})) _⦋0⦌ :=
    L.hom.app _ ⟨e.inv.app _ z⟩
  have key (z) (hz : IsCardinalCompact z κ) : IsCardinalCompact (T z) κ := by
    refine hF (fun z ↦ IsCardinalCompact (T z) κ) (fun a ha ↦ ?_) (fun z z' ⟨i⟩ h ↦ ?_)
      (fun K hK p d hp hd ↦ ?_) z hz
    · have := isEquivalence_mapHomotopyCategory_hom f
      have := isEquivalence_mapHomotopyCategory_hom e
      have := isEquivalence_uliftDown.{w + 1, w + 2} (commAlgebras (π (S.member c)) : SSet)
      let U := mapHomotopyCategory f.hom
      let E := mapHomotopyCategory e.hom
      let D := uliftDown.{w + 2} (commAlgebras (π (S.member c)) : SSet)
      let A := (U.asEquivalence.symm.toAdjunction.comp adjF.mapHomotopyCategory).comp
        ((E.asEquivalence.symm.toAdjunction.comp D.asEquivalence.symm.toAdjunction).comp
          adj.mapHomotopyCategory)
      let j : (mapHomotopyCategory (uliftFunctor.{w + 2}.map R) ⋙ D ⋙ E) ⋙
          mapHomotopyCategory (algebraFunctors.forget _) ⋙ U ≅
            uliftDown (cosliceModel S.base c : SSet.{w + 1}) ⋙
              mapHomotopyCategory (commAlgebras.underlying R) := by
        refine Functor.isoWhiskerRight (mapUliftIso.{w + 1, w + 2} R)
          (E ⋙ mapHomotopyCategory (algebraFunctors.forget _) ⋙ U) ≪≫
            Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (eqToIso ?_)
        rw [commAlgebras.underlying_def, mapHomotopyCategory_comp, mapHomotopyCategory_comp,
          mapHomotopyCategory_comp]
      have ha' : IsCardinalCompact (f.hom.app _ a) κ := by
        exact (isCardinalCompact_hom_app_iff f a).2 ha
      refine isCardinalCompact_of_adjunction.{w, w + 2} (A.ofNatIsoRight j)
        (c := HomotopyCategory.mk (f.hom.app _ a))
        (fun J _ _ _ p d hd g ↦ S.exists_comp_map_leg_eq hR ha' hd g) ?_
      have h₁ : e.hom.app _ (e.inv.app _ (F.hom.app _ a)) = F.hom.app _ a := by
        rw [← NatTrans.comp_app_apply, e.inv_hom_id]
        rfl
      exact (mapHomotopyCategory L.hom).mapIso
        (D.inv.mapIso (E.inv.mapIso ((mapHomotopyCategory F.hom).mapIso
          (invObjIso U (b := HomotopyCategory.mk a) rfl)) ≪≫
            invObjIso E (b := HomotopyCategory.mk (e.inv.app _ (F.hom.app _ a)))
              (congrArg HomotopyCategory.mk h₁.symm)) ≪≫
          invObjIso D (b := HomotopyCategory.mk ⟨e.inv.app _ (F.hom.app _ a)⟩) rfl)
    · obtain ⟨i'⟩ : Nonempty (HomotopyCategory.mk (T z) ≅ HomotopyCategory.mk (T z')) := by
        have := isEquivalence_uliftDown.{w + 1, w + 2} (commAlgebras (π (S.member c)) : SSet)
        exact ⟨(mapHomotopyCategory L.hom).mapIso
          ((uliftDown.{w + 2} (commAlgebras (π (S.member c)) : SSet)).preimageIso
            (X := HomotopyCategory.mk ⟨e.inv.app _ z⟩) (Y := HomotopyCategory.mk ⟨e.inv.app _ z'⟩)
              ((mapHomotopyCategory e.inv).mapIso i))⟩
      exact .of_retract (y := T z') i'.retract
    · let ψ := uliftCocone.{w + 2} ((coslice.objEquiv d).val ≫ e.inv) ≫ L.hom
      have hψ : IsColimitCocone ψ := adj.isColimitCocone_comp
        ((isColimitCocone_uliftCocone_iff _).2
          ((isColimitCocone_comp_iff_of_isIso _ e.inv).2 ((isColimitCocone_iff d).2 hd)))
      have h₁ (k) : (join.inl _ _ ≫ ψ).app (op ⦋0⦌) k = T (p.app _ k.down) := by
        have h : join.inl _ _ ≫ ψ = uliftFunctor.{w + 2}.map (p ≫ e.inv) ≫ L.hom := by
          rw [inl_uliftCocone_assoc, reassoc_of% (coslice.objEquiv d).property]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) k
      have h₂ : (coslice.π (join.inl _ _ ≫ ψ)).app (op ⦋0⦌) (coslice.objEquiv.symm ⟨ψ, rfl⟩) =
          T ((coslice.π p).app _ d) := by
        rw [coslice.π_app, Equiv.apply_symm_apply, coslice.π_app]
        have h : join.inr _ _ ≫ ψ = uliftPointIso.hom ≫ uliftFunctor.{w + 2}.map
            (join.inr K Δ[0] ≫ (coslice.objEquiv d).val ≫ e.inv) ≫ L.hom := by
          rw [inr_uliftCocone_assoc]
        rw [h, yonedaEquiv_comp, NatTrans.comp_app_apply]
        refine congrArg (L.hom.app _) (ULift.ext ?_)
        refine Eq.trans ?_ (yonedaEquiv_comp _ _)
        rw [Category.assoc]
        exact congrArg ((join.inr K Δ[0] ≫ (coslice.objEquiv d).val ≫ e.inv).app (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      exact h₂ ▸ IsCardinalCompact.of_isColimit
        ((hasCardinalLT_N_uliftFunctor_obj_iff.{w, w + 2} K).2 hK) (fun k ↦ (h₁ k).symm ▸ hp k.down)
          ((isColimitCocone_iff_of_eq (φ := ψ) rfl).1 hψ)
  obtain ⟨x⟩ := x
  have hx' : IsCardinalCompact (e.hom.app _ x) κ := by
    refine (isCardinalCompact_hom_app_iff e x).2 ?_
    have : IsCardinalCompact ((commAlgebras (π (S.member c)) : SSet).uliftFunctorObjEquiv.{w + 2}
      (op ⦋0⦌) x) κ := by
      rwa [show (commAlgebras (π (S.member c)) : SSet).uliftFunctorObjEquiv.{w + 2} (op ⦋0⦌) x =
        ⟨x⟩ from ULift.ext (uliftFunctorObjEquiv_down _ _ _)]
    exact isCardinalCompact_of_uliftFunctorObjEquiv.{w, w + 2, w + 1}
  have h := key _ hx'
  have hx'' : e.inv.app _ (e.hom.app _ x) = x := by
    rw [← NatTrans.comp_app_apply, e.hom_inv_id]
    rfl
  exact hx'' ▸ h

/-- **`End(1)` preserves `κ`-filtered colimits**, for the members of the universal family. -/
theorem preservesCardinalFilteredColimits_strict {c : S.base _⦋0⦌}
    {R : (cosliceModel S.base c : SSet.{w + 1}) ⟶ commAlgebras (π (S.member c))}
    {u₀ : ((S.member c).obj (.mk 0)) _⦋0⦌} (hR : IsEndFunctor S.family.functor c u₀ R) :
    PreservesCardinalFilteredColimits (uliftFunctor.{w + 2}.map R) κ := by
  obtain ⟨_, _⟩ := S.isPresentable_commAlgebras_member c
  have : IsCardinalAccessible (uliftFunctor.{w + 2}.obj
      (commAlgebras (π (S.member c)) : SSet)) κ :=
    isCardinalAccessible_uliftFunctor_obj.{w, w + 2, w + 1}
  obtain ⟨L, ⟨adj⟩, -⟩ := S.exists_adjunction_strict hR
  exact adj.preservesCardinalFilteredColimits_right (S.isCardinalCompact_leftAdjoint hR adj)

variable {S} {X : SSet.{w + 2}} {q : X ⟶ nerve FinPointed.{w + 2}}

/-- **The functor `End(1) : CAlg(Mod_C(Pr^L_κ)) ⟶ CAlg(C)` preserves `κ`-filtered colimits** (the
last part of Theorem 3.11 of Scholze's *Geometry and Higher Category Theory*). Hence its fully
faithful left adjoint `A ↦ Mod_A(C)` is a morphism of `Pr^L_κ`. -/
theorem EndFunctor.preservesCardinalFilteredColimits_functor (E : S.EndFunctor q)
    (hq : IsCardinalPresentablyMonoidal.{w, w + 2} κ q) :
    PreservesCardinalFilteredColimits E.functor κ := by
  have := hq.symmetricMonoidal
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hR := RexTensor.isCardinalPresentablyMonoidal_proj hκ hκ'
  have := hR.symmetricMonoidal
  have : CoCartesianFibration (RexTensor.proj.{w, w + 1} κ) :=
    SymmetricMonoidal.toCoCartesianFibration
  have := hR.hasColimitsOfSize
  have := (hR.modulesOver hκ' (S.algebra E.vertex)).innerFibration
  have h₁ := S.preservesCardinalFilteredColimits_strict E.isEndFunctor
  obtain ⟨_, -, ⟨a⟩, -⟩ := E.isCategoricalEquivalence_under.exists_mutual_adjunction
  obtain ⟨_, -, ⟨b⟩, -⟩ := E.isCategoricalEquivalence_algebraComparison.exists_mutual_adjunction
  have h₂ : PreservesCardinalFilteredColimits E.under κ :=
    a.leftAdjoint_preservesCardinalFilteredColimits κ
  have h₃ : PreservesCardinalFilteredColimits E.algebraComparison κ :=
    b.leftAdjoint_preservesCardinalFilteredColimits κ
  rw [E.functor_def]
  exact inferInstanceAs (PreservesCardinalFilteredColimits
    (E.under ≫ uliftFunctor.{w + 2}.map E.strict ≫ E.algebraComparison) κ)

end UniversalPresentableFamily

end SSet
