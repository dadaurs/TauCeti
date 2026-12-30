/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Classification.ClassifyingMap
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.StrictFamily
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableTensorInclusion
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactProducts
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentableDuality
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Initial
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PreservingMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.SubcategorySimplices

/-!
# Strict families classified by `CAlg(Pr^L_κ)` preserve compact objects

Let `M` be a strict diagram of presentable quasicategories with an associated functor to the
category of functors of several variables. If this functor factors through the wide subcategory of
the functors that preserve `κ`-compact objects, then the maps of `M` send tuples of `κ`-compact
objects to `κ`-compact objects. This applies to the strict families with a classifying map to the
commutative algebras of `Pr^L_κ`, in particular to the universal family.

## Main results

* `SSet.MultilinearDiagram.Represents.isCardinalCompact`
* `SSet.MultilinearDiagram.IsMultilinear.IsAssociated.isCardinalCompact`
* `SSet.PresentableFamily.IsClassifiedBy.preservesCompactObjects`
* `SSet.UniversalPresentableFamily.preservesCompactObjects`

## References

* J. Lurie, *Higher Algebra*, Lemma 5.3.2.12.
-/

public section

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve SSet.InfinityOperad

namespace SSet

open QCat MultilinearOperators HomotopyCategory PresentableTensor

variable {κ : Cardinal.{w}}

/-- A functor of several variables which is equivalent to one that preserves `κ`-compact objects
preserves `κ`-compact objects. -/
private lemma preserving_of_edge_eq
    {x y : (SimplicialNerve (MultilinearOperators smallShape.{w, u} (objects.{w, u} κ))) _⦋0⦌}
    {X' Y' : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)}
    {a : Edge ((vertexEquiv _).symm X') x} (ha : a.IsEquivalence)
    {b : Edge ((vertexEquiv _).symm Y') y} (hb : b.IsEquivalence) {d : Edge x y} {g : X' ⟶ Y'}
    (h : homMk a ≫ homMk d = homMk (edgeMk g) ≫ homMk b)
    {X Y : MultilinearOperators smallShape.{w, u} (objects.{w, u} κ)} {f : X ⟶ Y}
    (hf : (compactRestriction.{w, u} κ).preserving f) (h₁ : (edgeMk f).edge = d.edge) :
    (compactRestriction.{w, u} κ).preserving g := by
  obtain rfl : (vertexEquiv _).symm X = x := by rw [← (edgeMk f).src_eq, h₁, d.src_eq]
  obtain rfl : (vertexEquiv _).symm Y = y := by rw [← (edgeMk f).tgt_eq, h₁, d.tgt_eq]
  obtain rfl := Edge.ext h₁
  have ha' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ha
  have hb' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hb
  obtain ⟨c, hc⟩ := homMk_surjective (inv (homMk a))
  obtain ⟨c', hc'⟩ := homMk_surjective (inv (homMk b))
  have hce : c.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 (by
    rw [hc]
    infer_instance)
  have hce' : c'.IsEquivalence := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 (by
    rw [hc']
    infer_instance)
  obtain ⟨c, rfl⟩ := edgeMk_surjective c
  obtain ⟨c', rfl⟩ := edgeMk_surjective c'
  refine preserving_of_homMk_comp_eq hce hce' hf ?_
  rw [hc, hc', IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

namespace MultilinearDiagram

attribute [local instance] uliftCategory

variable {L : Type (max w u)} [SmallCategory L] {M : MultilinearDiagram L}
  [∀ l, Quasicategory (M.functor.obj l)]

omit [∀ l, Quasicategory (M.functor.obj l)] in
/-- If the morphism that represents a map of `M` sends tuples of `κ`-compact objects to `κ`-compact
objects, then so does the map. -/
theorem Represents.isCardinalCompact [hq : ∀ l i, Quasicategory (M.factor l i)]
    {hA : ∀ l i, objects.{w, u} κ (M.factor l i)}
    {m n : L} {β : m ⟶ n} {g : sequence smallShape.{w, u} M hA m ⟶
      sequence smallShape.{w, u} M hA n} (hg : Represents hA β g)
    (hg' : (compactRestriction.{w, u} κ).preserving g) (x : (M.functor.obj m) _⦋0⦌)
    (hx : ∀ i, IsCardinalCompact ((M.proj m i).app _ x) κ) (j) :
    IsCardinalCompact ((M.functor.map β ≫ M.proj n j).app _ x) κ := by
  obtain ⟨g, g'⟩ := g
  obtain ⟨rfl, hg⟩ := hg
  have : ((sequence smallShape.{w, u} M hA n).fam j).Quasicategory := hq n j
  obtain ⟨c⟩ := EquivalentFunctors.nonempty_iso_app
    (Y := (sequence smallShape.{w, u} M hA n).fam j) (hg j) x
  obtain ⟨c, hc⟩ := nonempty_iso_mk_iff.1 ⟨c⟩
  exact hc.isCardinalCompact_iff.1
    ((preserving_iff_forall_isCardinalCompact _).1 hg' j _ fun i ↦ hx i.val)

/-- If an associated functor factors through the wide subcategory of the functors of several
variables that preserve `κ`-compact objects, then the maps of the diagram send tuples of `κ`-compact
objects to `κ`-compact objects. -/
theorem IsMultilinear.IsAssociated.isCardinalCompact [∀ l i, Quasicategory (M.factor l i)]
    (hS : ∀ l, IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
      (Y := ⟨piObj (M.factor l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (M.proj l))))
    {hA : ∀ l i, objects.{w, u} κ (M.factor l i)}
    {hM' : M.IsMultilinear smallShape.{w, u}} {I : Type (max w u + 1)} [SmallCategory I]
    {E : I ⥤ ULift.{max w u + 1} L}
    {s : nerve I ⟶ SimplicialNerve (MultilinearOperators smallShape.{w, u} (objects.{w, u} κ))}
    (hs : hM'.IsAssociated hA E s) {b : nerve I ⟶ PresentableTensor.{w, u} κ}
    (hb : b ≫ PresentableTensor.ι κ = s) {m n : I} (γ : m ⟶ n)
    (x : (M.functor.obj (E.obj m).down) _⦋0⦌)
    (hx : ∀ i, IsCardinalCompact ((M.proj (E.obj m).down i).app _ x) κ) (j) :
    IsCardinalCompact ((M.functor.map (show (E.obj m).down ⟶ (E.obj n).down from E.map γ) ≫
      M.proj (E.obj n).down j).app _ x) κ := by
  have h₀ (l i) : ∃ a, (M.factor l i).IsInitialVertex a :=
    have : HasColimitsOfSize.{w, u} (M.factor l i) := (hA l i).choose_spec.2
    HasColimitsOfSize.exists_isInitialVertex.{w, u}
  obtain ⟨e, he, h⟩ := hs.exists_edges h₀ hS
  obtain ⟨g, hg⟩ := hM'.exists_represents hA (l := (E.obj m).down) (l' := (E.obj n).down) (E.map γ)
  obtain ⟨X, Y, f, hf, hf'⟩ := exists_preserving_edge (b.app _ (nerve.edgeMk γ).edge)
  refine Represents.isCardinalCompact hg (preserving_of_edge_eq (he m) (he n) (h γ g hg) hf
    (hf'.trans ?_)) x hx j
  subst hb
  exact (Edge.map_edge (nerve.edgeMk γ) (b ≫ ι κ)).symm

end MultilinearDiagram

namespace PresentableFamily

attribute [local instance] uliftCategory

variable {K : SSet.{w + 1}} {S : PresentableFamily κ K}
  {hκ : κ.IsRegular} {hκ' : Cardinal.aleph0 < κ}

/-- **Families classified by functors to `CAlg(Pr^L_κ)` preserve compact objects.** -/
theorem IsClassifiedBy.preservesCompactObjects
    {Ψ : uliftFunctor.{w + 2}.obj K ⟶ commAlgebras (RexTensor.proj.{w, w + 1} κ)}
    (h : S.IsClassifiedBy (Ψ ≫ functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ'))) :
    S.PreservesCompactObjects := by
  obtain ⟨s, hs, -⟩ := PresentableTensor.exists_quasiInverse_hom_eq hκ hκ'
  have hb : (commAlgebras.toDiagram (SimplexIndex.lastVertex _ ≫ Ψ) ≫ s) ≫ PresentableTensor.ι κ =
      commAlgebras.toDiagram (SimplexIndex.lastVertex _ ≫ Ψ ≫
        functors.map (𝟙 _) (PresentableTensor.quasiInverse hκ hκ')) := by
    rw [commAlgebras.toDiagram_def, commAlgebras.toDiagram_def, Category.assoc, ← hs,
      Category.assoc]
    exact congrArg (_ ≫ ·) (functors.homEquiv_comp_map_ι_coe _ _ _).symm
  intro l l' β x hx j
  have : (SimplexIndex.ofULift K).IsEquivalence :=
    (SimplexIndex.ofULiftEquivalence K).isEquivalence_functor
  let E := familyIndex (SimplexIndex.ofULift K)
  let m := (FinPointed.mk l.1.len, (SimplexIndex.ofULiftEquivalence K).inverse.obj ⟨l.2⟩)
  let n := (FinPointed.mk l'.1.len, (SimplexIndex.ofULiftEquivalence K).inverse.obj ⟨l'.2⟩)
  have : E.IsEquivalence := inferInstanceAs (familyIndex (SimplexIndex.ofULift K)).IsEquivalence
  obtain ⟨γ, hγ⟩ := E.map_surjective (X := m) (Y := n) β
  have key := MultilinearDiagram.IsMultilinear.IsAssociated.isCardinalCompact
    (M := monoidFamily S.functor) (fun l ↦ S.isSegalDiagram l.2 l.1) h hb γ x hx j
  rw [← hγ]
  exact key

end PresentableFamily

/-- The universal family preserves `κ`-compact objects. -/
theorem UniversalPresentableFamily.preservesCompactObjects {hκ : κ.IsRegular}
    {hκ' : Cardinal.aleph0 < κ} (S : UniversalPresentableFamily hκ hκ') :
    S.family.PreservesCompactObjects :=
  S.isClassifiedBy.preservesCompactObjects

end SSet

end
