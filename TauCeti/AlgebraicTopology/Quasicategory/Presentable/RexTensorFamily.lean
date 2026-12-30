/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensor
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Family
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSmallModel
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexPresentation
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection

/-!
# Equivalent members of families of monoids in `Rex_κ`

Let `M` be a functor on `Fin_* × T` whose members are monoidal `∞`-categories with `κ`-small
colimits and tensor products that preserve them, and let `Φ : N(T) ⟶ CAlg(Rex_κ)` be an associated
functor. If the functor `M(⟨1⟩, t) ⟶ M(⟨1⟩, t')` given by a morphism `f : t ⟶ t'` is an equivalence,
then so is `Φ(f)`. In particular `Φ` factors through the localization of `T` at such morphisms.

## Main results

* `SSet.RexTensor.isEquivalence_map_of_isAssociated`

## References

* P. Scholze, G. Stefanich, *Gestalten*, §3.
* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad
open scoped Prod

namespace SSet.RexTensor

open HomotopyCategory QCat

variable {κ : Cardinal.{w}} {T : Type (max w u)} [SmallCategory T]
  {M : FinPointed.{max w u} × T ⥤ SSet.{max w u}} [∀ l, Quasicategory (M.obj l)]

/-- The enriched functor that sends `A` to the sequence `(A, …, A)`. -/
private noncomputable abbrev constantFunctor (κ : Cardinal.{w}) (n : FinPointed.{max w u}) :
    EnrichedFunctor SSet (RexSimplicial.{w, max w u} κ)
      (MultilinearOperators (shape.{w, u} κ) (objects.{w, u} κ)) :=
  (Power.lift fun _ : Fin n.len ↦ EnrichedFunctor.id SSet _).comp SSet
    (MultilinearOperators.embedding n)

/-- The map `M(⟨n⟩, f)` is represented by the family of `n` copies of `M(⟨1⟩, f)`. -/
private lemma exists_represents_transition
    (hC : ∀ t, IsRexObject κ ⟨M.obj (.mk 1, t), inferInstance⟩)
    {t t' : T} (f : t ⟶ t') (hf : IsCategoricalEquivalence
      (X := ⟨M.obj (.mk 1, t), inferInstance⟩) (Y := ⟨M.obj (.mk 1, t'), inferInstance⟩)
        (ObjectProperty.homMk (monoidFamily.transition M f))) (n : FinPointed.{max w u}) :
    ∃ g : MultilinearDiagram.sequence (shape.{w, u} κ) (P := objects.{w, u} κ) (monoidFamily M)
        (fun l _ ↦ ⟨inferInstance, hC l.2⟩) (n, t) ⟶
      MultilinearDiagram.sequence (shape.{w, u} κ) (monoidFamily M)
        (fun l _ ↦ ⟨inferInstance, hC l.2⟩) (n, t'),
      MultilinearDiagram.Represents (M := monoidFamily M) (fun l _ ↦ ⟨inferInstance, hC l.2⟩)
        (l := (n, t)) (l' := (n, t')) (𝟙 n ×ₘ f) g ∧ (edgeMk g).IsEquivalence := by
  let G := constantFunctor.{u, w} κ n
  let φ := rexHom (hC t) (hC t') _ hf.preservesCardinalSmallColimits
  let g := (eHomEquiv SSet).symm (eHomEquiv SSet φ ≫ G.map _ _)
  refine ⟨g, ⟨rfl, fun j ↦ ⟨eqToIso (congrArg (fun F ↦ HomotopyCategory.mk
    ((ihomObj₀Equiv _ _).symm F)) ?_)⟩⟩, ?_⟩
  · let F : (⟨M.obj (.mk 1, t), inferInstance⟩ : QCat) ⟶ ⟨M.obj (.mk 1, t'), inferInstance⟩ :=
      ObjectProperty.homMk (monoidFamily.transition M f)
    have h₁ : (g.2 j).val = (unary (fun _ : FinPointed.Hom.Over (𝟙 n) j ↦ M.obj (.mk 1, t))
      ⟨j, rfl⟩ (M.obj (.mk 1, t'))).app _
        ((rexι (hC t) (hC t')).app _ (homEquiv' _ _ φ)) := rfl
    have h : MultilinearOperators.functor g j =
        piObj.proj _ ⟨j, rfl⟩ ≫ monoidFamily.transition M f := by
      refine (congrArg (ihomObj₀Equiv _ _) h₁).trans ?_
      rw [unary_eq]
      refine (ihomObj₀Equiv_pre_app _ _).trans ?_
      refine congrArg (piObj.proj (fun _ : FinPointed.Hom.Over (𝟙 n) j ↦ M.obj (.mk 1, t))
        ⟨j, rfl⟩ ≫ ·) ?_
      exact (congrArg (ihomObj₀Equiv _ _) (rexι_app_homEquiv' _ _ F _)).trans
        (Equiv.apply_symm_apply _ _)
    refine (congrArg (piObj.lift _ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (piObj.lift_proj _ _)).trans ?_
    refine (M.map_comp _ _).symm.trans (Eq.trans (congrArg M.map ?_) (M.map_comp _ _))
    exact Prod.ext rfl ((Category.id_comp f).trans (Category.comp_id f).symm)
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      ((isEquivalence_edgeEquiv_rexCardinal hf (hC t) (hC t')).map (simplicialNerveMap G))
    refine (congrArg (fun e ↦ (e.map (simplicialNerveMap G)).edge)
      (edgeEquiv_symm_eq_edgeMk_rexHom (hC t) (hC t') _ hf.preservesCardinalSmallColimits)).trans ?_
    exact (congrArg Edge.edge (edgeMk_map_simplicialNerveMap G φ)).trans (Edge.ofEq_edge _ _ _)

attribute [local instance] uliftCategory

/-- **Equivalent members of a family have equivalent algebras.** If the map `M(⟨1⟩, f)` is an
equivalence of quasicategories, then an associated functor sends `f` to an equivalence. -/
theorem isEquivalence_map_of_isAssociated (hκ : Cardinal.aleph0 < κ)
    {hM : IsMultilinearFamily (shape.{w, u} κ) M}
    {hC : ∀ t, IsRexObject κ ⟨M.obj (.mk 1, t), inferInstance⟩}
    (hS : ∀ t (n : FinPointed.{max w u}), IsCategoricalEquivalence
      (X := ⟨(monoidFamily.member M t).obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ (monoidFamily.member M t).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk
          (piObj.lift fun i ↦ (monoidFamily.member M t).map (FinPointed.ρ i))))
    {T' : Type (max w u + 1)} [SmallCategory T'] {E : T' ⥤ ULift.{max w u + 1} T}
    {Φ : nerve T' ⟶ commAlgebras (proj.{w, u} κ)}
    (hΦ : hM.IsAssociated (P := objects.{w, u} κ) (fun t ↦ ⟨inferInstance, hC t⟩) E Φ)
    {i j : T'} (f : i ⟶ j) (hf : IsCategoricalEquivalence
      (X := ⟨M.obj (.mk 1, (E.obj i).down), inferInstance⟩)
      (Y := ⟨M.obj (.mk 1, (E.obj j).down), inferInstance⟩)
        (ObjectProperty.homMk (monoidFamily.transition M
          (show (E.obj i).down ⟶ (E.obj j).down from E.map f)))) :
    ((nerve.edgeMk f).map Φ).IsEquivalence := by
  have := symmetricMonoidal.{w, u} hκ
  obtain ⟨e, he, h⟩ := hΦ.exists_edges (fun t ↦
    have := (hC t).hasCardinalSmallColimits
    HasCardinalSmallColimits.exists_isInitialVertex.{u, w} (M.obj (.mk 1, t)) hκ.le) hS
  obtain ⟨g, hg, hg'⟩ := exists_represents_transition hC
    (show (E.obj i).down ⟶ (E.obj j).down from E.map f) hf (.mk 1)
  refine commAlgebras.isEquivalence_map_of_toDiagram f ?_
  have h' := h (i := (.mk 1, i)) (j := (.mk 1, j)) (𝟙 _ ×ₘ f) g hg
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hg' ⊢
  have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he (.mk 1, i))
  have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he (.mk 1, j))
  exact (isIso_comp_left_iff (homMk (e (.mk 1, i))) _).1 (h'.symm ▸
    IsIso.comp_isIso' hg' h₂)

end SSet.RexTensor

end
