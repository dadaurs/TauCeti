/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.ArrowFiber
public import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Map
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerveTerminal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeightedPath
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SectionTerminal
import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.ArrowUniversal
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Universal arrows in families

Let `f : Y ⟶ X` be a natural transformation of diagrams of quasicategories on a category `I`, and
let `x` be a compatible family of objects of `X`. If each comma quasicategory of `f i` over `x i`
has a terminal object `f i (y i) ⟶ x i`, then the objects `y i` are the values of a section `y` of
the unstraightening of `Y`, and the arrows form a transformation `ε` from the image of `y` in the
unstraightening of `X` to the section `x`. We prove the universal property of `ε`: for any
`p : V ⟶ N(I)` and any lift `c` of `p` to the unstraightening of `Y`, each transformation over
`N(I)` from the image of `c` to `x` factors through `ε` by a transformation from `c` to `y`
over `N(I)`, whose class is unique.

## Main definitions and results

* `SSet.arrowComma.arrowDiagram f x hx`: the diagram of the quasicategories of arrows
  `f i c ⟶ x i`.
* `SSet.arrowComma.toArrowDiagram f x hx`: the comparison of the two diagrams of comma
  quasicategories.

## References

* J. Lurie, *Higher Topos Theory*, §§4.3.1 and 5.2.4.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite Functor.weightedNerve

namespace SSet.arrowComma

variable {I : Type u} [Category.{v} I] {Y X : I ⥤ SSet.{max u v}} (f : Y ⟶ X)
  (x : ∀ i, (X.obj i) _⦋0⦌) (hx : ∀ {i j : I} (g : i ⟶ j), (X.map g).app _ (x i) = x j)

/-- A compatible family of vertices, as a transformation from the constant diagram at the point. -/
@[expose, simps]
noncomputable def vertexDiagram : (Functor.const I).obj Δ[0] ⟶ X where
  app i := const (x i)
  naturality i j g := by
    rw [const_comp, hx]
    exact Category.id_comp _

/-- The diagram of the quasicategories of arrows of `X` with target `x`. -/
noncomputable def targetDiagram : I ⥤ SSet.{max u v} :=
  pullback (evalAtDiagram X (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{max u v}) _⦋0⦌))
    (vertexDiagram x hx)

/-- The inclusion of the arrows with target `x` into all arrows. -/
noncomputable def targetDiagramι : targetDiagram x hx ⟶ X ⋙ ihom Δ[1] :=
  pullback.fst _ _

/-- The diagram of the comma quasicategories of `f` over `x`, in the model whose objects are pairs
of an object `c` and a vertex of `Fun(Δ[1], X i)` from `f c` to `x i`. -/
noncomputable def arrowDiagram : I ⥤ SSet.{max u v} :=
  pullback (targetDiagramι x hx ≫ evalAtDiagram X (stdSimplex.obj₀Equiv.symm 0)) f

/-- The projection of the diagram of arrows to the diagram of targets. -/
noncomputable def arrowDiagramArrow : arrowDiagram f x hx ⟶ targetDiagram x hx :=
  pullback.fst _ _

/-- The projection of the diagram of arrows to the source of the transformation. -/
noncomputable def arrowDiagramπ : arrowDiagram f x hx ⟶ Y :=
  pullback.snd _ _

lemma isPullback_targetDiagram (i : I) :
    IsPullback ((targetDiagramι x hx).app i) (stdSimplex.isTerminalObj₀.from _)
      (evalAt (stdSimplex.obj₀Equiv.symm 1) (X.obj i)) (const (x i)) := by
  have h := (IsPullback.of_hasPullback
    (evalAtDiagram X (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{max u v}) _⦋0⦌))
      (vertexDiagram x hx)).map ((evaluation _ _).obj i)
  have key {t t' : (targetDiagram x hx).obj i ⟶ Δ[0]} (h : IsPullback
      ((targetDiagramι x hx).app i) t (evalAt (stdSimplex.obj₀Equiv.symm 1) (X.obj i))
        (const (x i))) : IsPullback ((targetDiagramι x hx).app i) t'
          (evalAt (stdSimplex.obj₀Equiv.symm 1) (X.obj i)) (const (x i)) := by
    rwa [stdSimplex.isTerminalObj₀.hom_ext t' t]
  exact key h

lemma isPullback_arrowDiagram (i : I) :
    IsPullback ((arrowDiagramArrow f x hx).app i) ((arrowDiagramπ f x hx).app i)
      ((targetDiagramι x hx).app i ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) (X.obj i)) (f.app i) :=
  (IsPullback.of_hasPullback (targetDiagramι x hx ≫
    evalAtDiagram X (stdSimplex.obj₀Equiv.symm 0)) f).map ((evaluation _ _).obj i)

/-- The families of arrows of the tautological cocones of the comma quasicategories, as a
transformation of diagrams. -/
@[expose, simps]
noncomputable def coconeArrowDiagram : leftComma.diagram f x hx ⟶ X ⋙ ihom Δ[1] where
  app i := coconeArrow (leftComma.coconeMap (f.app i) (x i))
  naturality i j g := by
    refine (comp_coconeArrow _ _).trans (Eq.trans ?_ (coconeArrow_comp _ _).symm)
    exact congrArg coconeArrow (leftComma.map_map_coconeMap (f.naturality g) (hx g))

/-- The comparison of the two diagrams of comma quasicategories. -/
noncomputable def toArrowDiagram : leftComma.diagram f x hx ⟶ arrowDiagram f x hx :=
  pullback.lift (pullback.lift (coconeArrowDiagram f x hx)
    { app i := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }
    (NatTrans.ext (funext fun i ↦ (coconeArrow_evalAt_one _).trans
      (congrArg (stdSimplex.isTerminalObj₀.from _ ≫ ·) (leftComma.inr_coconeMap _ _)))))
    (leftComma.diagramπ f x hx) (by
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      exact NatTrans.ext (funext fun i ↦ (coconeArrow_evalAt_zero _).trans
        (leftComma.inl_coconeMap _ _)))

lemma toArrowDiagram_π : toArrowDiagram f x hx ≫ arrowDiagramπ f x hx =
    leftComma.diagramπ f x hx :=
  pullback.lift_snd _ _ _

lemma toArrowDiagram_arrow : toArrowDiagram f x hx ≫ arrowDiagramArrow f x hx ≫
    targetDiagramι x hx = coconeArrowDiagram f x hx :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

/-- The simplicial set of lifts to the weighted nerve of the constant diagram at a point is a
point. -/
private noncomputable def isTerminalIhomOverPoint {V : SSet.{max u v}} (p : V ⟶ nerve I) :
    IsTerminal (ihomOver (π ((Functor.const I).obj (Δ[0] : SSet.{max u v}))) p : SSet) :=
  .ofUniqueHom (fun Z ↦ ihomOver.homEquiv.symm ⟨ofPush (fst _ _ ≫ p)
    { app _ := stdSimplex.isTerminalObj₀.from _
      naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _ }, ofPush_π _ _⟩)
    fun Z m ↦ ihomOver.hom_ext (hom_ext_push
      (by rw [(ihomOver.homEquiv _).property, (ihomOver.homEquiv _).property])
        fun _ _ _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)

private lemma exists_isPullback_ihomOver_targetDiagram {V : SSet.{max u v}} (p : V ⟶ nerve I) :
    ∃ d, ∃ t : (ihomOver (π (targetDiagram x hx)) p : SSet) ⟶ Δ[0],
      IsPullback (ihomOver.map (map (targetDiagramι x hx)) (map_π _) p ≫ toPath X Δ[1] p)
      t (evalAt (stdSimplex.obj₀Equiv.symm 1) _) (const d) := by
  let T := isTerminalIhomOverPoint p
  let e := T.uniqueUpToIso stdSimplex.isTerminalObj₀
  let j := e.inv ≫ ihomOver.map (map (vertexDiagram x hx)) (map_π _) p
  have hj : j = const (yonedaEquiv j) := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have h₁ := ihomOver.isPullback_map (Functor.weightedNerve.isPullback_map
    (a₁ := targetDiagramι x hx) (a₂ := pullback.snd _ _)
    (β₁ := evalAtDiagram X (stdSimplex.obj₀Equiv.symm 1)) (β₂ := vertexDiagram x hx) fun i ↦
      (IsPullback.of_hasPullback
        (evalAtDiagram X (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{max u v}) _⦋0⦌))
          (vertexDiagram x hx)).map ((evaluation _ _).obj i)) (map_π _) (map_π _) (map_π _)
          (map_π _) p
  have h₂ : IsPullback (toPath X Δ[1] p) (ihomOver.map (map (evalAtDiagram X
      (stdSimplex.obj₀Equiv.symm 1))) (map_π _) p) (evalAt (stdSimplex.obj₀Equiv.symm 1) _)
        (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [toPath_evalAt, Category.comp_id]⟩
  refine ⟨yonedaEquiv j, T.from _ ≫ e.hom, ?_⟩
  rw [← hj]
  exact (h₁.paste_horiz h₂).of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) (by simp [j])

/-- **The universal property of universal arrows in families.** Let `s` be a section of the
unstraightening of the diagram of comma quasicategories with terminal values. For each
`p : V ⟶ N(I)`, the lifts of `p` which `s` defines have the universal property of a universal
arrow in the quasicategories of lifts of `p`. -/
theorem bijective_of_section [∀ i, (Y.obj i).Quasicategory] [∀ i, (X.obj i).Quasicategory]
    {s : nerve I ⟶ (leftComma.diagram f x hx).weightedNerve} (hs : s ≫ π _ = 𝟙 _)
    (hs' : ∀ k, IsTerminalVertexOver (π (leftComma.diagram f x hx)) (s.app _ k))
    {V : SSet.{max u v}} (p : V ⟶ nerve I) {c₀ : (ihomOver (π Y) p : SSet) _⦋0⦌}
    {d : (ihomOver (π X) p : SSet) _⦋0⦌}
    (hc₀ : (ihomOver.obj₀Equiv c₀).val = p ≫ s ≫ map (leftComma.diagramπ f x hx))
    (ε : Edge ((ihomOver.map (map f) (map_π f) p).app _ c₀) d)
    (hε : (toPath X Δ[1] p).app _ (ihomOver.obj₀Equiv.symm
      ⟨p ≫ s ≫ map (coconeArrowDiagram f x hx), by
        rw [Category.assoc, Category.assoc, map_π, hs, Category.comp_id]⟩) =
          (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm ε.edge))
    (c : (ihomOver (π Y) p : SSet) _⦋0⦌) :
    Function.Bijective fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk c₀ ↦
      (mapHomotopyCategory (ihomOver.map (map f) (map_π f) p)).map φ ≫
        HomotopyCategory.homMk ε := by
  obtain ⟨d', t, hd'⟩ := exists_isPullback_ihomOver_targetDiagram x hx p
  have h₂ := ihomOver.isPullback_map 
    (Functor.weightedNerve.isPullback_map (isPullback_arrowDiagram f x hx))
    (map_π _) (map_π _) (map_π (targetDiagramι x hx ≫ evalAtDiagram X _)) (map_π _) p
  have h₃ : ihomOver.map (map (targetDiagramι x hx ≫ evalAtDiagram X
      (stdSimplex.obj₀Equiv.symm 0))) (map_π _) p =
      (ihomOver.map (map (targetDiagramι x hx)) (map_π _) p ≫ toPath X Δ[1] p) ≫
        evalAt (stdSimplex.obj₀Equiv.symm 0) _ := by
    rw [Category.assoc, toPath_evalAt, ihomOver.map_comp_map]
    congr 1
  rw [h₃] at h₂
  have (i : I) : Quasicategory ((arrowDiagram f x hx).obj i) :=
    have := rightFibration_comp_evalAt_zero (isPullback_targetDiagram x hx i)
    have : RightFibration ((arrowDiagramπ f x hx).app i) :=
      .of_isPullback (isPullback_arrowDiagram f x hx i)
    quasicategory_of_innerFibration ((arrowDiagramπ f x hx).app i)
  let z : (ihomOver (π (arrowDiagram f x hx)) p : SSet) _⦋0⦌ := ihomOver.obj₀Equiv.symm
    ⟨p ≫ s ≫ map (toArrowDiagram f x hx), by
      rw [Category.assoc, Category.assoc, map_π, hs, Category.comp_id]⟩
  have hz : (ihomOver (π (arrowDiagram f x hx)) p : SSet).IsTerminalVertex z := by
    refine ihomOver.isTerminalVertex_of_forall fun k ↦ ?_
    rw [Equiv.apply_symm_apply, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    obtain ⟨i, hi⟩ := nerveEquiv.symm.surjective (p.app _ k)
    obtain ⟨y, hy, hsy⟩ := exists_isTerminalVertex_of_section hs hs' i
    have h₄ := leftComma.isTerminalVertex_of_coconeArrow (isPullback_targetDiagram x hx i)
      (isPullback_arrowDiagram f x hx i) ((toArrowDiagram f x hx).app i)
        (congrArg (fun α ↦ α.app i) (toArrowDiagram_π f x hx))
        (congrArg (fun α ↦ α.app i) (toArrowDiagram_arrow f x hx)) hy
    rw [← hi, hsy, ← NatTrans.comp_app_apply, ι_map, NatTrans.comp_app_apply]
    have h₅ := (h₄.map_iso (fiberIso _ i).symm).isTerminalVertexOver
    have h₆ {y : ((arrowDiagram f x hx).obj i) _⦋0⦌} :
        ((fiberIso _ i).inv.app _ y).val = (ι (arrowDiagram f x hx) i).app _ y := by
      rw [← fiberIso_inv_ι, NatTrans.comp_app_apply]
      rfl
    rw [← h₆]
    exact h₅
  have hzε : ((ihomOver.map (map (arrowDiagramArrow f x hx)) (map_π _) p ≫
      ihomOver.map (map (targetDiagramι x hx)) (map_π _) p ≫ toPath X Δ[1] p).app _ z) =
        (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm ε.edge) := by
    refine Eq.trans ?_ hε
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    refine congrArg _ (ihomOver.obj₀Equiv.injective (Subtype.ext ?_))
    rw [ihomOver.obj₀Equiv_map_app_coe, ihomOver.obj₀Equiv_map_app_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    simp only [Category.assoc, ← map_comp, toArrowDiagram_arrow]
  obtain rfl : d' = d := by
    have h₇ := congrArg ((evalAt (stdSimplex.obj₀Equiv.symm 1) _).app _) hzε
    rw [evalAt_one_app_arrow, ← NatTrans.comp_app_apply, Category.assoc, hd'.w,
      ← Category.assoc, comp_const] at h₇
    refine Eq.trans ?_ h₇
    simp [const_app, SimplexCategory.const_eq_id]
  refine leftComma.bijective_of_isTerminalVertex_arrow hd' h₂ hz ?_ ε hzε c
  refine ihomOver.obj₀Equiv.injective (Subtype.ext ?_)
  rw [ihomOver.obj₀Equiv_map_app_coe, hc₀, Equiv.apply_symm_apply, Category.assoc,
    Category.assoc, ← map_comp, toArrowDiagram_π]

end SSet.arrowComma

end
