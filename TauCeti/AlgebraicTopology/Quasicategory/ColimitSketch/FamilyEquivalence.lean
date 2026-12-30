/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Fiber
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.InertComponents
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SequenceEquivalence
import TauCeti.AlgebraicTopology.SimplicialNerve.InnerFibration
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Family

/-!
# Equivalences in functors associated with families of commutative monoids

Let `M` be a family of homotopy commutative monoids in quasicategories with colimits of given
shapes, and let `Φ` be an associated functor to the commutative algebras in the symmetric monoidal
`∞`-category of multilinear functors. If `Φ` sends a morphism to an equivalence, then the map of
underlying quasicategories given by `M` is an equivalence. We also prove the converse.

## Main results

* `SSet.IsMultilinearFamily.IsAssociated.isCategoricalEquivalence_transition`
* `SSet.IsMultilinearFamily.IsAssociated.isEquivalence_map_toDiagram`: the converse.

## References

* J. Lurie, *Higher Algebra*, §2.4.2 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

open scoped Prod

namespace SSet.IsMultilinearFamily

open MultilinearOperators HomotopyCategory QCat InfinityOperad

attribute [local instance] uliftCategory

variable {ι : Type w'} {K : ι → SSet.{u}} {T : Type u} [SmallCategory T]
  {M : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (M.obj l)]
  {P : SSet.{u} → Prop} [IsColimitClass K P] {T' : Type (u + 1)} [SmallCategory T']

omit [∀ l, Quasicategory (M.obj l)] [IsColimitClass K P] in
/-- The morphisms that represent `M(⟨1⟩, f)` have one component, and this component is equivalent to
`M(⟨1⟩, f)`. -/
private lemma exists_equivalentFunctors_unaryPart (hP : ∀ t, P (M.obj (.mk 1, t))) {t t' : T}
    (f : t ⟶ t') {g : MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2) (.mk 1, t) ⟶
      MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2) (.mk 1, t')}
    (hg : MultilinearDiagram.Represents (M := monoidFamily M) (fun l _ ↦ hP l.2)
      (l := (.mk 1, t)) (l' := (.mk 1, t')) (𝟙 _ ×ₘ f) g) :
    ∃ (_ : g.1.IsInert) (j₀ : Fin (FinPointed.mk.{u} 1).len) (i₀ : FinPointed.Hom.Over g.1 j₀)
      (_ : Subsingleton (FinPointed.Hom.Over g.1 j₀)),
        EquivalentFunctors (unaryPart g j₀ i₀) (monoidFamily.transition M f) := by
  have hg₁ : g.1.IsInert := by
    rw [hg.1]
    exact (FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)
  let j₀ : Fin (FinPointed.mk.{u} 1).len := (0 : Fin 1)
  let i₀ : FinPointed.Hom.Over g.1 j₀ :=
    ⟨j₀, congrArg (fun φ : FinPointed.mk.{u} 1 ⟶ .mk 1 ↦ φ.toFun j₀.succ) hg.1⟩
  have := subsingleton_over_of_isInert hg₁ j₀
  have hρ : FinPointed.ρ j₀ = 𝟙 (FinPointed.mk 1) := FinPointed.hom_ext fun x ↦
    (FinPointed.ρ_toFun (n := .mk 1) j₀ x).trans (by
      obtain rfl | rfl : x = 0 ∨ x = 1 := by
        obtain h | h := eq_or_ne x 0
        exacts [.inl h, .inr (Fin.eq_one_of_ne_zero x h)]
      · exact ite_eq_right (Fin.succ_ne_zero j₀).symm
      · exact ite_eq_left rfl)
  have h₁ (t : T) : M.map (FinPointed.ρ j₀ ×ₘ 𝟙 t) = 𝟙 _ := by
    rw [hρ]
    exact M.map_id _
  refine ⟨hg₁, j₀, i₀, this, ?_⟩
  refine .trans (.of_eq ?_) (.trans (hg.2 j₀) (.of_eq ?_))
  · refine Eq.trans ?_ (congrArg (piObj.lift _ ≫ ·) (proj_unaryPart g j₀ i₀))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (piObj.lift_proj _ i₀)).symm
    exact ((congrArg (· ≫ unaryPart g j₀ i₀) (h₁ _)).trans (Category.id_comp _)).symm
  · exact (congrArg (_ ≫ ·) (h₁ _)).trans (Category.comp_id _)

variable {hM : IsMultilinearFamily K M}

/-- **Morphisms with invertible values.** If an associated functor sends `f` to an equivalence, then
the map `M(⟨1⟩, f)` is an equivalence of quasicategories. -/
theorem IsAssociated.isCategoricalEquivalence_transition {hP : ∀ t, P (M.obj (.mk 1, t))}
    (h₀ : ∀ t, ∃ a, (M.obj (.mk 1, t)).IsInitialVertex a)
    (hS : ∀ t (n : FinPointed.{u}), QCat.IsCategoricalEquivalence
      (X := ⟨(monoidFamily.member M t).obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ (monoidFamily.member M t).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk
          (piObj.lift fun i ↦ (monoidFamily.member M t).map (FinPointed.ρ i))))
    {E : T' ⥤ ULift.{u + 1} T}
    {Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))} (hΦ : hM.IsAssociated hP E Φ)
    {i j : T'} (f : i ⟶ j) (hf : ((nerve.edgeMk f).map Φ).IsEquivalence) :
    IsCategoricalEquivalence (X := ⟨M.obj (.mk 1, (E.obj i).down), inferInstance⟩)
      (Y := ⟨M.obj (.mk 1, (E.obj j).down), inferInstance⟩)
        (ObjectProperty.homMk (monoidFamily.transition M
          (show (E.obj i).down ⟶ (E.obj j).down from E.map f))) := by
  have hq : InnerFibration (projection (toFinPointed K P)) := inferInstance
  have : (SimplicialNerve (MultilinearOperators K P)).Quasicategory :=
    quasicategory_of_innerFibration (projection (toFinPointed K P))
  obtain ⟨e, he, h⟩ := hΦ.exists_edges h₀ hS
  obtain ⟨g, hg⟩ := hM.isMultilinear.exists_represents (fun l _ ↦ hP l.2)
    (show ((FinPointed.mk 1, (E.obj i).down) : FinPointed.{u} × T) ⟶
      (.mk 1, (E.obj j).down) from 𝟙 _ ×ₘ (E.map f))
  have h' := h (i := (.mk 1, i)) (j := (.mk 1, j)) (𝟙 _ ×ₘ f) g hg
  have hf' := commAlgebras.isEquivalence_toDiagram_map f hf
  have hg' : (edgeMk g).IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hf' ⊢
    have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he (.mk 1, i))
    have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he (.mk 1, j))
    exact (isIso_comp_right_iff _ (homMk (e (.mk 1, j)))).1 (h' ▸ IsIso.comp_isIso' h₁ hf')
  obtain ⟨hg₁, j₀, i₀, _, h₂⟩ := exists_equivalentFunctors_unaryPart hP _ hg
  have hu := isCategoricalEquivalence_unaryPart_of_isCoCartesian hg₁
    (hg'.isCoCartesian (projection (toFinPointed K P))) j₀ i₀
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge (Y := M.obj (.mk 1, (E.obj j).down)).1
    h₂
  exact hu.of_isEquivalence α hα

/-- **Invertible morphisms of a family.** If the map `M(⟨1⟩, f)` is an equivalence of
quasicategories, then an associated functor sends `f` to an equivalence, on underlying objects. The
class `P` is supposed to be given by the objects of a subcategory of quasicategories. -/
theorem IsAssociated.isEquivalence_map_toDiagram (PQ : ObjectProperty QCat.{u})
    (W : QCat.FunctorProperty.{u}) [W.IsMultiplicative] [IsLinearPart K P PQ W]
    {hP : ∀ t, P (M.obj (.mk 1, t))} (h₀ : ∀ t, ∃ a, (M.obj (.mk 1, t)).IsInitialVertex a)
    (hS : ∀ t (n : FinPointed.{u}), QCat.IsCategoricalEquivalence
      (X := ⟨(monoidFamily.member M t).obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ (monoidFamily.member M t).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk
          (piObj.lift fun i ↦ (monoidFamily.member M t).map (FinPointed.ρ i))))
    {E : T' ⥤ ULift.{u + 1} T}
    {Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))} (hΦ : hM.IsAssociated hP E Φ)
    {i j : T'} (f : i ⟶ j)
    (hf : IsCategoricalEquivalence (X := ⟨M.obj (.mk 1, (E.obj i).down), inferInstance⟩)
      (Y := ⟨M.obj (.mk 1, (E.obj j).down), inferInstance⟩)
        (ObjectProperty.homMk (monoidFamily.transition M
          (show (E.obj i).down ⟶ (E.obj j).down from E.map f)))) :
    ((nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} 1) ×ₘ f)).map
      (commAlgebras.toDiagram Φ)).IsEquivalence := by
  have hq : InnerFibration (projection (toFinPointed K P)) := inferInstance
  have : (SimplicialNerve (MultilinearOperators K P)).Quasicategory :=
    quasicategory_of_innerFibration (projection (toFinPointed K P))
  obtain ⟨e, he, h⟩ := hΦ.exists_edges h₀ hS
  obtain ⟨g, hg⟩ := hM.isMultilinear.exists_represents (fun l _ ↦ hP l.2)
    (show ((FinPointed.mk 1, (E.obj i).down) : FinPointed.{u} × T) ⟶
      (.mk 1, (E.obj j).down) from 𝟙 _ ×ₘ (E.map f))
  have h' := h (i := (.mk 1, i)) (j := (.mk 1, j)) (𝟙 _ ×ₘ f) g hg
  obtain ⟨hg₁, j₀, i₀, _, h₂⟩ := exists_equivalentFunctors_unaryPart hP _ hg
  have hsub : Subsingleton (Fin (FinPointed.mk.{u} 1).len) := inferInstanceAs (Subsingleton (Fin 1))
  have hg' : (edgeMk g).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _
      (projection (toFinPointed K P))).2 ⟨isCoCartesian_of_isCategoricalEquivalence_unaryPart PQ W
        hg₁ fun j' i' _ ↦ ?_, ?_⟩
    · obtain rfl : j' = j₀ := hsub.elim _ _
      obtain rfl : i' = i₀ := Subsingleton.elim _ _
      obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge
        (Y := M.obj (.mk 1, (E.obj j).down)).1 h₂.symm
      exact hf.of_isEquivalence α hα
    · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
        (Edge.isEquivalence_id (FinPointed.mk.{u + 1} 1).vertex)
      refine (congrArg Edge.edge (nerve.edgeMk_id (FinPointed.mk.{u + 1} 1))).symm.trans
        (.trans ?_ ((Edge.map_edge _ _).trans (projection_app_edgeMk_edge _ g)).symm)
      refine congrArg (fun β : FinPointed.mk.{u + 1} 1 ⟶ .mk 1 ↦ (nerve.edgeMk β).edge) ?_
      exact FinPointed.hom_ext fun x ↦ (congrArg (fun β : FinPointed.mk.{u} 1 ⟶ .mk 1 ↦
        β.toFun x) hg.1).symm
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hg' ⊢
  have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he (.mk 1, i))
  have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he (.mk 1, j))
  exact (isIso_comp_left_iff (homMk (e (.mk 1, i))) _).1 (h' ▸ IsIso.comp_isIso' hg' h₂)

end SSet.IsMultilinearFamily

end
