/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalUniversal
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.SegalUnstraightening
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerveTerminal
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.InertEdges
public import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit

/-!
# The endomorphism algebra of the unit, in families

Let `V` be a strict symmetric monoidal quasicategory `C^⊗`, and let `X` be a family of strict
symmetric monoidal quasicategories `D_t^⊗` with symmetric monoidal functors `f_t : C ⟶ D_t`. Let `x`
be a compatible family of objects of the quasicategories `D_t^⊗⟨n⟩`; the example is the family of
units. If the functors `f_t` have right adjoints, then `x (n, t)` has a universal arrow
`f_t c ⟶ x (n, t)` from an object of `C^⊗⟨n⟩`. These objects form a functor from `T` to the
commutative algebras of `C`. For the units, its values are the endomorphism algebras `End_{D_t}(1)`.

## Main definitions and results

* `SSet.IsEndAlgebra f x hx R`: the functor `R` to commutative algebras is given by the universal
  arrows `f_t c ⟶ x (n, t)`.
* `SSet.exists_isEndAlgebra`: such functors exist.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
* J. Lurie, *Higher Algebra*, §§4.8.5 and 7.3.2.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite TauCeti Functor.weightedNerve

open scoped Prod

namespace SSet

open InfinityOperad

variable {T : Type u} [SmallCategory T] {V : FinPointed.{u} ⥤ SSet.{u}}
  {X : FinPointed.{u} × T ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  [∀ l, Quasicategory (X.obj l)] (f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X)
  (x : ∀ l, (X.obj l) _⦋0⦌) (hx : ∀ {l l' : FinPointed.{u} × T} (g : l ⟶ l'),
    (X.map g).app _ (x l) = x l')

instance quasicategory_diagram (l) : Quasicategory ((leftComma.diagram f x hx).obj l) :=
  have : Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj l) :=
    inferInstanceAs (Quasicategory (V.obj l.1))
  leftComma.quasicategory _ _

/-- The comparison map from the family of comma quasicategories to `C^⊗`. -/
noncomputable def arrowsToBase :
    (leftComma.diagram f x hx).weightedNerve ⟶ V.weightedNerve :=
  map (leftComma.diagramπ f x hx) ≫ baseChange V (CategoryTheory.Prod.fst _ _)

omit [∀ n, Quasicategory (V.obj n)] [∀ l, Quasicategory (X.obj l)] in
@[reassoc (attr := simp)]
lemma arrowsToBase_π : arrowsToBase f x hx ≫ π V =
    π _ ≫ nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T) := by
  rw [arrowsToBase, Category.assoc, baseChange_π, map_π_assoc]

include hx in
/-- The images of coCartesian edges are coCartesian. -/
lemma isCoCartesian_map_arrowsToBase {a b : (leftComma.diagram f x hx).weightedNerve _⦋0⦌}
    (e : Edge a b) (he : e.IsCoCartesian (π _)) :
    (e.map (arrowsToBase f x hx)).IsCoCartesian (π V) :=
  have : ∀ l, Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj l) :=
    fun l ↦ inferInstanceAs (Quasicategory (V.obj l.1))
  ((Edge.isCoCartesian_iff_map_of_isPullback (isPullback_baseChange V _) _).1
    ((mapCoCartesianFunctor (leftComma.diagramπ f x hx)).isCoCartesian_map e he)).of_edge_eq
      (by simp [arrowsToBase])

/-- A functor `R` from `T` to the commutative algebras of `C` is an *endomorphism functor* of the
family `f_t : C ⟶ D_t` at the objects `x` if its values are the sources of the universal arrows
`f_t c ⟶ x (n, t)`, naturally in `(n, t)`. -/
@[expose]
def IsEndAlgebra (R : nerve T ⟶ commAlgebras (π V)) : Prop :=
  ∃ s : nerve (FinPointed.{u} × T) ⟶ (leftComma.diagram f x hx).weightedNerve,
    s ≫ π _ = 𝟙 _ ∧ (∀ k : (nerve (FinPointed.{u} × T)) _⦋0⦌,
      IsTerminalVertexOver (π (leftComma.diagram f x hx)) (s.app _ k)) ∧
    commAlgebras.toDiagram R = s ≫ arrowsToBase f x hx

/-- **The endomorphism algebra in families.** -/
theorem exists_isEndAlgebra (hV : IsSegalDiagram V)
    (hX : ∀ t, IsSegalDiagram (CategoryTheory.Prod.sectL _ t ⋙ X))
    (h : ∀ l, ∃ z, (leftComma (f.app l) (x l)).IsTerminalVertex z) :
    ∃ R : nerve T ⟶ commAlgebras (π V), IsEndAlgebra f x hx R := by
  have := hV.symmetricMonoidal_π
  obtain ⟨s, hs, hs', hs''⟩ := exists_section_isTerminalVertex (leftComma.diagram f x hx) h
  have hρ (n : FinPointed.{u}) (i : Fin n.len) (t : T) :
      ((nerve.edgeMk (FinPointed.ρ i ×ₘ 𝟙 t : (n, t) ⟶ (.mk 1, t))).map s).IsCoCartesian
        (π (leftComma.diagram f x hx)) := by
    obtain ⟨z, hz, hz'⟩ := hs'' (n, t)
    obtain ⟨w, hw, hw'⟩ := hs'' (.mk 1, t)
    have H : ((leftComma.diagram f x hx).obj (.mk 1, t)).IsTerminalVertex
        (((leftComma.diagram f x hx).map (FinPointed.ρ i ×ₘ 𝟙 t)).app _ z) :=
      hV.isTerminalVertex_leftComma_map_ρ (hX t)
        { app m := f.app (m, t), naturality _ _ β := f.naturality (β ×ₘ 𝟙 t) } i _ (h _) hz
    refine (isCoCartesian_of_isTerminalVertex _ H hw (.ofEq
      ((nerve.edgeMk (FinPointed.ρ i ×ₘ 𝟙 t : (n, t) ⟶ (.mk 1, t))).map s) hz' hw') ?_).of_edge_eq
        ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) _
    · rfl
  obtain ⟨R, hR⟩ := commAlgebras.exists_toDiagram_eq (q := π V) (s := s ≫ arrowsToBase f x hx)
    (by rw [Category.assoc, arrowsToBase_π, reassoc_of% hs]) fun t a b e he ↦ by
      refine isCoCartesian_map_of_forall_ρ ?_ (fun n i ↦ ?_) e he
      · rw [Category.assoc, Category.assoc, arrowsToBase_π, reassoc_of% hs]
        rfl
      · refine (isCoCartesian_map_arrowsToBase f x hx _ (hρ n i t)).of_edge_eq ?_
        exact (commAlgebras.edgeMk_map_sectL t (s ≫ arrowsToBase f x hx) (FinPointed.ρ i)).symm
  exact ⟨R, s, hs, hs', hR⟩

end SSet

end
