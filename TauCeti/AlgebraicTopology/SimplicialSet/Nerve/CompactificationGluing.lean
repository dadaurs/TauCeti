/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Gluing
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CompactificationPresheaf
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridClass.UpperEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition

/-!
# Marked commuting grids and the ordinary nerve have the same diagrams

Let `C` be a category with pullbacks and let `E₁`, `E₂` be classes of morphisms such that every
morphism of `C` is a morphism of `E₂` followed by one of `E₁`. Under the usual closure
properties, restriction of a marked commuting grid to its diagonal induces equivalences of
homotopy categories of diagrams in every quasicategory.

By the comparison of a bisimplicial set with its restricted diagonal, the square grids can be
replaced by the upper triangular ones. A chain in `C` is the diagonal of the upper triangular
grids given by its compactifications, which form a weakly contractible category. A chain of
compactifications together with a chain of indices of the same length determines an upper
triangular grid, whose vertical maps combine those of the compactifications with the
comparisons between them.

## Main declarations

* `TauCeti.compactificationInterpolation`: the interpolating grids.
* `TauCeti.commutingGridNerveToNerve_isEquivalence_hoFunctor`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet Limits MorphismProperty

universe u v

namespace TauCeti

noncomputable section

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}

open GridClass

/-- Evaluate a chain of compactifications along a chain of indices, on the upper triangle. -/
@[expose]
def compactificationGrid {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1)) :
    Index m ⥤ C :=
  ((inclusion m ⋙ CategoryTheory.Prod.fst _ _).prod' (UpperTriangularGrid.reindex a)) ⋙
    Functor.uncurry.obj (A ⋙ IntervalCompactification.forget E₂ E₁ F)

lemma compactificationGrid_map {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1))
    {p q : Index m} (f : p ⟶ q) : (compactificationGrid A a).map f =
      (A.map (homOfLE (leOfHom f).1)).val.app ((UpperTriangularGrid.reindex a).obj p) ≫
        (A.obj q.val.1).diagram.map ((UpperTriangularGrid.reindex a).map f) := rfl

variable [E₁.HasOfPostcompProperty E₁] [E₁.IsStableUnderComposition]

/-- The evaluated grid is marked on every rectangle in the triangle. -/
lemma upperMem_compactificationGrid {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1)) :
    (GridClass.marked E₁ E₂).UpperMem (compactificationGrid A a) := by
  refine fun pq x ↦ ⟨fun i i' hi j ↦ ?_, fun i j j' hj ↦ ?_⟩
  · rw [Functor.comp_map, compactificationGrid_map]
    exact E₁.comp_mem _ _ (IntervalCompactification.comparison_mem E₂ E₁ F _ _)
      (IntervalCompactification.vert _ _ rfl)
  · rw [Functor.comp_map, compactificationGrid_map]
    have e : A.map (homOfLE (leOfHom ((rectangle x).map
        ((𝟙 i, homOfLE hj) : ((i, j) : Fin _ × Fin _) ⟶ (i, j')))).1) = 𝟙 _ := A.map_id _
    erw [e, Category.id_comp]
    exact IntervalCompactification.horiz _ _ rfl

variable (E₁ E₂) in
/-- The family of upper triangular grids over a chain. -/
@[expose]
def compactificationGrids (x : (nerve C).Elements) :
    stdSimplex.obj x.obj.unop ⊗ (IntervalCompactification.presheaf E₂ E₁).obj x ⟶
      (GridClass.marked E₁ E₂).upperNerve where
  app _ := TypeCat.ofHom fun z ↦
    ⟨compactificationGrid (F := IntervalCompactification.chain x) z.2 z.1.down.toOrderHom,
      upperMem_compactificationGrid _ _⟩
  naturality _ _ _ := rfl

omit [E₁.HasOfPostcompProperty E₁] [E₁.IsStableUnderComposition] in
/-- A constant chain of compactifications is evaluated by reindexing. -/
private lemma compactificationGrid_functorConst {m n : ℕ} {F : ComposableArrows C n}
    (A : IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1)) :
    compactificationGrid ((Functor.const _).obj A) a =
      UpperTriangularGrid.reindex a ⋙ A.diagram := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun p q f ↦ ?_)
  change 𝟙 _ ≫ A.diagram.map _ = 𝟙 _ ≫ A.diagram.map _ ≫ 𝟙 _
  rw [Category.comp_id]
  rfl

/-- Reindexing the chain of indices restricts the compactifications. -/
private lemma compactificationGrids_naturality ⦃x y : (nerve C).Elements⦄ (g : x ⟶ y) :
    stdSimplex.map g.hom.unop ▷ (IntervalCompactification.presheaf E₂ E₁).obj x ≫
        compactificationGrids E₁ E₂ x =
      stdSimplex.obj y.obj.unop ◁ (IntervalCompactification.presheaf E₂ E₁).map g ≫
        compactificationGrids E₁ E₂ y := rfl

omit [E₁.HasOfPostcompProperty E₁] [E₁.IsStableUnderComposition] in
/-- Along the diagonal the comparisons are identities, so only the given chain remains. -/
private lemma diagonal_compactificationGrid {m n : ℕ} {F : ComposableArrows C n}
    (A : Fin (m + 1) ⥤ IntervalCompactification E₂ E₁ F) (a : Fin (m + 1) →o Fin (n + 1)) :
    UpperTriangularGrid.diagonal m ⋙ compactificationGrid A a = a.monotone.functor ⋙ F := by
  refine CategoryTheory.Functor.ext (fun i ↦ (A.obj i).obj_diag (a i)) (fun i j f ↦ ?_)
  have h := Functor.congr_hom (A.obj j).diag (a.monotone.functor.map f)
  have h' := (A.map (homOfLE (leOfHom ((UpperTriangularGrid.diagonal m).map f)).1)).property (a i)
  rw [Functor.comp_map, compactificationGrid_map]
  erw [h', h]
  exact eqToHom_trans_assoc _ _ _

private lemma compactificationGrids_comp (x : (nerve C).Elements) :
    compactificationGrids E₁ E₂ x ≫ (GridClass.marked E₁ E₂).upperNerveToNerve =
      fst _ _ ≫ yonedaEquiv.symm x.val := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro z
  exact diagonal_compactificationGrid (F := IntervalCompactification.chain x) z.2
    z.1.down.toOrderHom

omit [E₁.HasOfPostcompProperty E₁] [E₁.IsStableUnderComposition] in
/-- Along a constant chain of indices the grid does not depend on the compactifications. -/
private lemma compactificationGrid_const {n : ℕ} {F : ComposableArrows C n}
    (A : Fin 2 ⥤ IntervalCompactification E₂ E₁ F) (i : Fin (n + 1)) :
    compactificationGrid A (OrderHom.const _ i) = (Functor.const _).obj (F.obj i) := by
  refine CategoryTheory.Functor.ext (fun p ↦ (A.obj p.val.1).obj_diag i) (fun p q f ↦ ?_)
  have h : (A.obj q.val.1).diagram.map ((UpperTriangularGrid.reindex (OrderHom.const _ i)).map f) =
      𝟙 _ := (A.obj q.val.1).diagram.map_id _
  have h' := (A.map (homOfLE (leOfHom f).1)).property i
  rw [compactificationGrid_map, h]
  erw [Category.comp_id, h']
  have e := (A.obj p.val.1).obj_diag i
  have e' := (A.obj q.val.1).obj_diag i
  exact (show eqToHom (e.trans e'.symm) = eqToHom e ≫ 𝟙 _ ≫ eqToHom e'.symm by
    rw [Category.id_comp, eqToHom_trans])

private lemma isEquivalence_compactificationGrids (x : (nerve C).Elements)
    (i : (stdSimplex.obj x.obj.unop : SSet.{max u v}) _⦋0⦌)
    (r : ((IntervalCompactification.presheaf E₂ E₁).obj x) _⦋1⦌) :
    (Edge.mk' ((compactificationGrids E₁ E₂ x).app _
      ((stdSimplex.obj x.obj.unop).σ 0 i, r))).IsEquivalence := by
  let N := (IntervalCompactification.presheaf E₂ E₁).obj x
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
    (Edge.isEquivalence_id ((compactificationGrids E₁ E₂ x).app _ (i, N.δ 1 r)))
  rw [Edge.id_edge, Edge.mk'_edge]
  let a : Fin 2 →o Fin (x.obj.unop.len + 1) :=
    ((stdSimplex.obj x.obj.unop : SSet.{max u v}).σ 0 i).down.toOrderHom
  have ha : a = OrderHom.const _ (i.down.toOrderHom 0) :=
    OrderHom.ext _ _ (funext fun _ ↦ congrArg i.down.toOrderHom (Fin.fin_one_eq_zero _))
  have h (A : Fin 2 ⥤ IntervalCompactification E₂ E₁ (IntervalCompactification.chain x)) :
      compactificationGrid A a = (Functor.const _).obj _ :=
    ha ▸ compactificationGrid_const A _
  exact Subtype.ext ((h (N.σ 0 (N.δ 1 r))).trans (h r).symm)

variable (E₁ E₂) in
/-- Interpolation of chains in `C` by their compactifications. The parameters are the simplices
themselves, and only their degenerate edges are marked. -/
def compactificationInterpolation :
    Interpolation (GridClass.marked E₁ E₂).upperNerveToNerve where
  M := IntervalCompactification.presheaf E₂ E₁
  S := (Functor.Elements.π _).leftOp ⋙ stdSimplex
  X := (Functor.Elements.π _).leftOp ⋙ stdSimplex
  ι := 𝟙 _
  W x := Set.range ((stdSimplex.obj x.obj.unop : SSet.{max u v}).σ 0)
  map_mem x y g := by
    rintro _ ⟨w, rfl⟩
    exact ⟨(stdSimplex.map g.hom.unop).app _ w, rfl⟩
  φ := compactificationGrids E₁ E₂
  φ_naturality := compactificationGrids_naturality
  φ_mem x w hw r := by
    obtain ⟨i, rfl⟩ := hw
    exact isEquivalence_compactificationGrids x i r
  ψ x := compactificationGrids E₁ E₂ x ≫ (GridClass.marked E₁ E₂).upperNerveToNerve
  ψ_naturality x y g := rfl
  ψ_mem x w hw r := by
    obtain ⟨i, rfl⟩ := hw
    exact (isEquivalence_compactificationGrids x i r).mk'_app
      (GridClass.marked E₁ E₂).upperNerveToNerve
  φ_comp x := rfl
  d x := 𝟙 _
  d_naturality x y g := rfl
  d_mem x y := ⟨_, rfl⟩
  d_ψ x := by
    rw [compactificationGrids_comp]
    exact whiskerRight_fst_assoc _ _ _

/-- The compactification given by the upper triangle of a square grid. -/
@[expose]
def gridCompactification {n : ℕ} {F : Fin (n + 1) × Fin (n + 1) ⥤ C} (hF : IsMarkedGrid E₁ E₂ F) :
    IntervalCompactification E₂ E₁ (Functor.diag _ ⋙ F) where
  diagram := inclusion n ⋙ F
  diag := rfl
  horiz {p q} f h := by
    obtain ⟨⟨i, j⟩, hp⟩ := p
    obtain ⟨⟨i', j'⟩, hq⟩ := q
    obtain rfl : i = i' := h
    exact hF.snd_mem i (leOfHom f).2
  vert {p q} f h := by
    obtain ⟨⟨i, j⟩, hp⟩ := p
    obtain ⟨⟨i', j'⟩, hq⟩ := q
    obtain rfl : j = j' := h
    exact hF.fst_mem (leOfHom f).1 j

omit [E₁.HasOfPostcompProperty E₁] [E₁.IsStableUnderComposition] in
private lemma restrict_vertex {m n : ℕ} {F : ComposableArrows C n} {G : ComposableArrows C m}
    (a : Fin (m + 1) →o Fin (n + 1)) (e : a.monotone.functor ⋙ F = G)
    (A : IntervalCompactification E₂ E₁ F) (B : IntervalCompactification E₂ E₁ G)
    (h : UpperTriangularGrid.reindex a ⋙ A.diagram = B.diagram) :
    𝟙 Δ[0] ≫ SSet.yonedaEquiv.symm (nerveEquiv.symm B) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm A) ≫
        nerveMap (IntervalCompactification.restrict E₂ E₁ a e) := by
  refine (Category.id_comp _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
  refine congrArg SSet.yonedaEquiv.symm (Eq.trans ?_ (nerveMap_app_nerveEquiv_symm _ _).symm)
  exact congrArg nerveEquiv.symm (IntervalCompactification.ext h.symm)

variable (E₁ E₂) in
/-- The compactifications given by square grids are compatible with the simplicial operators. -/
def compactificationSection :
    (Functor.const (GridClass.marked E₁ E₂).squareNerve.Elements).obj Δ[0] ⟶
      ((GridClass.marked E₁ E₂).toUpperNerve ≫
        (GridClass.marked E₁ E₂).upperNerveToNerve).mapElements ⋙
          IntervalCompactification.presheaf E₂ E₁ where
  app y := SSet.yonedaEquiv.symm (nerveEquiv.symm (gridCompactification y.val.property))
  naturality y z g := by
    let e := ((GridClass.marked E₁ E₂).toUpperNerve ≫
      (GridClass.marked E₁ E₂).upperNerveToNerve).mapElements.map g
    have h : inclusion _ ⋙ ((GridClass.marked E₁ E₂).squareNerve.map g.hom y.val).val =
        inclusion _ ⋙ z.val.val := congrArg (fun F ↦ inclusion _ ⋙ F.val) g.map_val
    exact restrict_vertex e.hom.unop.toOrderHom e.map_val _ _ h

variable [E₁.HasPullbacks] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderComposition]
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (hfac : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      ∃ (Z : C) (q : X ⟶ Z) (p : Z ⟶ Y), E₂ q ∧ E₁ p ∧ q ≫ p = f)

include h₁ hfac

/-- Restriction from chains to upper triangular marked grids induces equivalences of homotopy
categories of diagrams. -/
theorem upperNerveToNerve_isEquivalence_hoFunctor (Q : SSet.{max u v}) [Q.Quasicategory] :
    (hoFunctor.map ((MonoidalClosed.pre
      (GridClass.marked E₁ E₂).upperNerveToNerve).app Q)).toFunctor.IsEquivalence := by
  let F := compactificationInterpolation (C := C) E₁ E₂
  have : IsIso F.ι := inferInstanceAs (IsIso (𝟙 _))
  exact F.isEquivalence_hoFunctor_map_pre F.hasExtensions_of_isIso
    (IntervalCompactification.isWeaklyContractible_presheaf_obj h₁ hfac)
    (GridClass.marked E₁ E₂).toUpperNerve (compactificationSection E₁ E₂)
    (fun y ↦ SSet.yonedaEquiv.symm y.val ≫ (GridClass.marked E₁ E₂).toUpperNerve)
    (fun y z g ↦ by
      change stdSimplex.map g.hom.unop ≫ SSet.yonedaEquiv.symm y.val ≫ _ = _
      rw [← Category.assoc, ← SSet.yonedaEquiv_symm_map, Quiver.Hom.op_unop, g.map_val]
      rfl)
    (fun y w hw ↦ by
      obtain ⟨i, rfl⟩ := hw
      let h := SSet.yonedaEquiv.symm y.val ≫ (GridClass.marked E₁ E₂).toUpperNerve
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (Edge.isEquivalence_id (h.app _ i))
      rw [Edge.id_edge, Edge.mk'_edge]
      exact (SSet.σ_naturality_apply h 0 i).symm)
    (fun y ↦ by
      refine NatTrans.ext (funext fun _ ↦ ?_)
      apply ConcreteCategory.hom_ext
      intro z
      exact Subtype.ext (compactificationGrid_functorConst
        (gridCompactification y.val.property) z.1.down.toOrderHom))
    (fun y ↦ Category.id_comp _)
    (GridClass.marked E₁ E₂).toUpperNerve_isEquivalence_hoFunctor Q

/-- Restriction from chains to marked commuting grids along the diagonal induces equivalences of
homotopy categories of diagrams. -/
theorem commutingGridNerveToNerve_isEquivalence_hoFunctor (Q : SSet.{max u v}) [Q.Quasicategory] :
    (hoFunctor.map ((MonoidalClosed.pre
      (commutingGridNerveToNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence :=
  ((GridClass.marked E₁ E₂).squareNerveToNerve_isEquivalence_hoFunctor_iff_upper Q).mpr
    (upperNerveToNerve_isEquivalence_hoFunctor h₁ hfac Q)

end

end TauCeti
