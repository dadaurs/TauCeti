/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.LocalDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.OuterHornLift
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion

/-!
# coCartesian edges of correspondences over the nerve of a category

Let `q : D ⟶ N(Bᵒᵖ)` be a categorical fibration and `(D, F)` a geometric setup such that `q` sends
the edges in `F` to isomorphisms. A span `x ⟵ w ⟶ y` whose first leg is `q`-Cartesian and whose
second leg is an equivalence is a coCartesian edge of the projection `SSet.corr.toNerve : corr D F ⟶
N(B)` (`SSet.corr.isCoCartesian_toNerve`).

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {B : Type u} [SmallCategory B] {D : SSet.{u}} (q : D ⟶ nerve Bᵒᵖ) {F : Set (D _⦋1⦌)}

/-- The image in `N(Bᵒᵖ)` of a simplex of correspondences, as a functor on the intervals. -/
noncomputable def toLocalDiagram (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence) :
    corr D F ⟶ localDiagram B where
  app _ := ↾fun s ↦ ⟨functorOfDiagram (s.val ≫ q), isLocal_functorOfDiagram q hF s.property⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun s ↦
    Subtype.ext (functorOfDiagram_map_comp θ.unop (s.val ≫ q))

@[reassoc]
lemma toLocalDiagram_chain (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence) :
    toLocalDiagram q hF ≫ localDiagram.chain B = toNerve q hF := rfl

/-- A map on twisted arrows is determined by the interval diagrams of the simplices. -/
lemma twistedArrow_hom_ext {X C : SSet.{u}} {g g' : twistedArrow.obj X ⟶ C}
    (h : ∀ (n : SimplexCategory) (x : X.obj (op n)), diagram g x = diagram g' x) : g = g' := by
  ext m x
  have key (g : twistedArrow.obj X ⟶ C) :
      (diagram g x).app _ (Double.chain (𝟙 (Double.ord m.unop))) = g.app m x :=
    (diagram_chain g x (𝟙 (Double.ord m.unop))).trans
      (congrArg (g.app m) (ConcreteCategory.congr_hom (X.map_id _) x))
  exact (key g).symm.trans ((congrArg (fun d : shape.obj (Double.ord m.unop) ⟶ C ↦ d.app m
    (Double.chain (𝟙 (Double.ord m.unop)))) (h _ x)).trans (key g'))

lemma diagram_comp {X C S : SSet.{u}} (g : twistedArrow.obj X ⟶ C) (q : C ⟶ S)
    {n : SimplexCategory} (x : X.obj (op n)) : diagram (g ≫ q) x = diagram g x ≫ q := by
  simp only [diagram, Category.assoc]

lemma diagram_map_comp {X Y C : SSet.{u}} (i : X ⟶ Y) (g : twistedArrow.obj Y ⟶ C)
    {n : SimplexCategory} (x : X.obj (op n)) :
    diagram (twistedArrow.map i ≫ g) x = diagram g (i.app _ x) := by
  rw [diagram, diagram, ← yonedaEquiv_symm_comp, Functor.map_comp, Category.assoc]

variable [Quasicategory D] [CategoricalFibration q]

private lemma isIso_of_comp_eq {A : Type*} [Category* A] {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) (hg : IsIso g) (hh : IsIso h) : IsIso f := by
  subst w
  exact IsIso.of_isIso_comp_right f g

/-- A span whose first leg is `q`-Cartesian and whose second leg is an equivalence is a coCartesian
edge over the nerve of a category. -/
theorem isCoCartesian_toNerve (hE : IsGeometricSetup D F)
    (hF : ∀ e ∈ F, (Edge.mk' (q.app _ e)).IsEquivalence) {x y : (corr D F) _⦋0⦌}
    (f : (corr D F).Edge x y) (h₁ : (Edge.mk' (fstLeg f.edge)).IsCartesian q)
    (h₂ : (Edge.mk' (sndLeg f.edge)).IsEquivalence) : f.IsCoCartesian (toNerve q hF) := by
  refine Edge.isCoCartesian_of_hornFilling_zero f _ fun N σ₀ τ hσ hτ ↦ ?_
  -- Lift the image of the horn to a diagram of spans in `N(Bᵒᵖ)`.
  have sq : CommSq (σ₀ ≫ toLocalDiagram q hF) Λ[N + 2, 0].ι (localDiagram.chain B) τ :=
    ⟨by rw [Category.assoc, toLocalDiagram_chain, hτ]⟩
  have := localDiagram.rlp_monomorphisms_chain (B := B) Λ[N + 2, 0].ι
    (MorphismProperty.monomorphisms.infer_property _)
  let G := yonedaEquiv sq.lift
  have hG (n : SimplexCategory) (x : (Λ[N + 2, 0] : SSet.{u}).obj (op n)) :
      functorOfDiagram ((σ₀.app _ x).val ≫ q) = indexMap (stdSimplex.objEquiv x.val) ⋙ G.val := by
    have h₁ : (toLocalDiagram q hF).app _ (σ₀.app _ x) = sq.lift.app _ x.val :=
      (ConcreteCategory.congr_hom (congr_app sq.fac_left (op n)) x).symm
    have h₂ : sq.lift.app _ x.val = (localDiagram B).map (stdSimplex.objEquiv x.val).op G := by
      rw [← yonedaEquiv_symm_app, Equiv.symm_apply_apply]
    exact congrArg Subtype.val (h₁.trans h₂)
  let b : shape.obj ⦋N + 2⦌ ⟶ nerve Bᵒᵖ := nerveMap G.val
  have hb : toTwistedArrow σ₀ ≫ q = hornInclusion 0 ≫ b := by
    refine twistedArrow_hom_ext fun n x ↦ ?_
    rw [hornInclusion_comp, diagram_map_comp, diagram_twistedArrowIso_hom_comp, diagram_comp,
      diagram_toTwistedArrow, ← nerveMap_functorOfDiagram ((σ₀.app _ x).val ≫ q), hG]
    rfl
  obtain ⟨σ, hσ₀, hσq⟩ := exists_lift_horn_zero hE q σ₀ b hb (by
    rw [nerve.isEquivalence_mk'_iff]
    exact isIso_of_comp_eq (G.val.map_comp
      (incl (Fin.zero_le (Fin.last (N + 2))) (Fin.le_last 1) (Fin.zero_le 1) le_rfl)
      (incl (Fin.le_last 1) le_rfl (Fin.le_last _) le_rfl)).symm (G.property 1 _ (Fin.le_last _))
      (G.property 0 _ (Fin.zero_le _))) (by rwa [hσ]) (by rwa [hσ])
  refine ⟨σ, hσ₀, ?_⟩
  rw [← toLocalDiagram_chain, ← Category.assoc, ← sq.fac_right]
  congr 1
  refine yonedaEquiv.injective (Subtype.ext ?_)
  refine Eq.trans ?_ (functorOfDiagram_nerveMap G.val)
  exact congrArg functorOfDiagram hσq

end SSet.corr
