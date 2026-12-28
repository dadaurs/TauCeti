/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.RestrictedDiagonal
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Multinerve
public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.PosetSquare
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.QCat

/-!
# Square grids and correspondences

Let `E` be a class of edges of a simplicial set `C`. A cartesian grid `F` in the directions of `E`
and of all edges, with the second direction reversed, defines the interval diagram
`[i, j] ↦ F(i, j)`. We prove that the resulting map `δ*(C; E, all) ⟶ corr C E` is a weak categorical
equivalence (`SSet.corr.weakCategoricalEquivalences_ofCartesianGrid`). This is an instance of the
theorem of Liu and Zheng that the restriction from the diagonal of a bisimplicial set to its
restricted diagonal is a categorical equivalence.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 4.27.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  CategoryTheory.nerve CategoryTheory.Prod

namespace SSet.corr

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : ℕ} {m : SimplexCategory}

variable (C E) in
/-- The grids of pullback squares in `C` with first edges in `E`, with the second direction
reversed. -/
abbrev cartesianGrids : SSet.{u} :=
  cartesianMultinerve C (fun i : Option PUnit.{u + 1} ↦ i.elim E fun _ ↦ Set.univ)
    (some '' Set.univ)

/-- The multi-index with given coordinates. -/
def pairIndex (i j : Fin (n + 1)) : MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) n :=
  fun k ↦ k.elim i fun _ ↦ j

lemma pairIndex_mono {i j i' j' : Fin (n + 1)} (hi : i ≤ i') (hj : j' ≤ j) :
    pairIndex.{u} i j ≤ pairIndex i' j' := by
  rintro (_ | _)
  · exact ⟨fun _ ↦ hi, fun h ↦ by simp at h⟩
  · exact ⟨fun h ↦ by simp at h, fun _ ↦ hj⟩

lemma pairIndex_eta (x : MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) n) :
    pairIndex (x none) (x (some ⟨⟩)) = x := funext fun i ↦ by rcases i with _ | _ <;> rfl

/-- The endpoints of an interval, as a multi-index. -/
def endpointIndex (m : SimplexCategory) :
    Index.{u} m →o MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len where
  toFun J := pairIndex (OrderDual.ofDual J.down).fst (OrderDual.ofDual J.down).snd
  monotone' _ _ h := pairIndex_mono h.1 h.2

@[inherit_doc endpointIndex]
def endpointDiagram (m : SimplexCategory) :
    shape.{u}.obj m ⟶ nerve (MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len) :=
  nerveMap (endpointIndex m).monotone.functor

/-- The grid of all multi-indices in two directions, with the second one reversed. -/
def standardGrid (m : SimplexCategory) :
    (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶
    nerve (MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len) where
  app _ := TypeCat.ofHom fun z ↦ Monotone.functor
    (f := fun i ↦ pairIndex (z.1.down.toOrderHom i) (z.2.down.toOrderHom i).rev) fun _ _ h ↦
      pairIndex_mono (z.1.down.toOrderHom.monotone h)
        (Fin.rev_le_rev.mpr (z.2.down.toOrderHom.monotone h))
  naturality _ _ _ := rfl

/-- The coordinates of a multi-index in two directions. -/
def standardGridInv (m : SimplexCategory) :
    nerve (MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len) ⟶
      (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) where
  app _ := ↾fun s ↦
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨fun i ↦ s.obj i none, fun _ _ h ↦
        (s.monotone h none).1 (by simp)⟩),
      stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨fun i ↦ (s.obj i (some ⟨⟩)).rev, fun _ _ h ↦
        Fin.rev_le_rev.mpr ((s.monotone h (some ⟨⟩)).2 (by simp))⟩))
  naturality _ _ _ := rfl

lemma standardGridInv_standardGrid (m : SimplexCategory) :
    standardGridInv.{u} m ≫ standardGrid m = 𝟙 _ := by
  refine hom_ext_of_preorder fun v ↦ funext fun i ↦ ?_
  rcases i with _ | ⟨⟩
  exacts [rfl, Fin.rev_rev _]

lemma standardGrid_standardGridInv (m : SimplexCategory) :
    standardGrid.{u} m ≫ standardGridInv m = 𝟙 _ := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Prod.ext ?_ ?_
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    rfl
  · apply stdSimplex.objEquiv.injective
    ext i : 3
    exact Fin.rev_rev _

lemma endpointDiagram_comp_multiIndexMap {m' : SimplexCategory} (θ : m ⟶ m') :
    endpointDiagram.{u} m ≫ multiIndexMap _ θ.toOrderHom = shape.map θ ≫ endpointDiagram m' := by
  refine hom_ext_of_preorder fun _ ↦ funext fun i ↦ ?_
  rcases i with _ | _ <;> rfl

lemma standardGrid_comp_multiIndexMap {m' : SimplexCategory} (θ : m ⟶ m') :
    standardGrid.{u} m ≫ multiIndexMap _ θ.toOrderHom =
      (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map (SimplexCategory.rev.map θ)) ≫
        standardGrid m' := by
  refine hom_ext_of_preorder fun _ ↦ funext fun i ↦ ?_
  rcases i with _ | _
  exacts [rfl, (Fin.rev_rev _).symm]

lemma gridRect_comp_endpointDiagram {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (x : (compactificationBisimplex.{u}.obj m).obj pq) :
    gridRect x ≫ endpointDiagram m =
      (SSet.stdSimplex.map x.val.down.1 ⊗ₘ
        SSet.stdSimplex.map (SimplexCategory.rev.map x.val.down.2)) ≫ standardGrid m := by
  refine hom_ext_of_preorder fun _ ↦ funext fun i ↦ ?_
  rcases i with _ | _
  exacts [rfl, (Fin.rev_rev _).symm]

/-- The product of two edges is a square of multi-indices. -/
lemma tensorHom_comp_standardGrid (a b : ⦋1⦌ ⟶ m) :
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ standardGrid.{u} m =
      square (d := pairIndex (a.toOrderHom 0) (b.toOrderHom 0).rev)
        (a := pairIndex (a.toOrderHom 1) (b.toOrderHom 0).rev)
        (b := pairIndex (a.toOrderHom 0) (b.toOrderHom 1).rev)
        (c := pairIndex (a.toOrderHom 1) (b.toOrderHom 1).rev)
        (pairIndex_mono (a.toOrderHom.monotone (Fin.zero_le 1)) le_rfl)
        (pairIndex_mono le_rfl (Fin.rev_le_rev.mpr (b.toOrderHom.monotone (Fin.zero_le 1))))
        (pairIndex_mono le_rfl (Fin.rev_le_rev.mpr (b.toOrderHom.monotone (Fin.zero_le 1))))
        (pairIndex_mono (a.toOrderHom.monotone (Fin.zero_le 1)) le_rfl) := by
  refine eq_square _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [square.vertex_def] <;>
    exact funext fun i ↦ by rcases i with _ | _ <;> rfl

lemma isGrid_standardGrid_comp
    {F : nerve (MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len) ⟶ C}
    (hF : IsCartesianMultigrid (fun i : Option PUnit.{u + 1} ↦ i.elim E fun _ ↦ Set.univ) F) :
    IsGrid E (standardGrid m ≫ F) where
  mem a b := by
    refine Set.mem_of_eq_of_mem (congrArg (F.app _) ?_) (hF.mem none
      (x := pairIndex (a.down.toOrderHom 0) (b.down.toOrderHom 0).rev)
      (y := pairIndex (a.down.toOrderHom 1) (b.down.toOrderHom 0).rev)
      (pairIndex_mono (a.down.toOrderHom.monotone (Fin.zero_le 1)) le_rfl) ?_)
    · exact ComposableArrows.ext₁ (funext fun i ↦ by rcases i with _ | _ <;> rfl)
        (funext fun i ↦ by rcases i with _ | _ <;> rfl) (Subsingleton.elim _ _)
    · rintro (_ | _) hi
      exacts [(hi rfl).elim, rfl]
  isPullbackSquare a b := by
    change IsPullbackSquare ((SSet.stdSimplex.map a.down ⊗ₘ SSet.stdSimplex.map b.down) ≫ _)
    rw [← Category.assoc, tensorHom_comp_standardGrid]
    refine hF.isPullbackSquare (i := none) (j := some ⟨⟩) (by simp) _ _ _ _ ?_ ?_ ?_ ?_ <;>
      · rintro (_ | _) hi <;> first | rfl | exact (hi rfl).elim

lemma isCartesianMultigrid_standardGridInv_comp
    {φ : (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶ C} (hφ : IsGrid E φ) :
    IsCartesianMultigrid (fun i : Option PUnit.{u + 1} ↦ i.elim E fun _ ↦ Set.univ)
      (standardGridInv m ≫ φ) where
  mem i x y h hxy := by
    rcases i with _ | i
    · refine Set.mem_of_eq_of_mem (congrArg (φ.app _) (Prod.ext ?_ ?_))
        (hφ.mem (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (x none) (y none)
          ((h none).1 (by simp))))
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (x (some ⟨⟩)).rev)))
      · apply stdSimplex.objEquiv.injective
        ext i : 3
        fin_cases i <;> rfl
      · apply stdSimplex.objEquiv.injective
        ext i : 3
        fin_cases i
        · rfl
        · exact congrArg Fin.rev (hxy (some ⟨⟩) (by simp)).symm
    · exact Set.mem_univ _
  isPullbackSquare i j hij w x y z hwx hwy hxz hyz h₁ h₂ h₃ h₄ := by
    have key {i i' j j' : Fin (m.len + 1)} (hi : i ≤ i') (hj : j' ≤ j) :
        IsPullbackSquare (square (pairIndex_mono hi le_rfl) (pairIndex_mono le_rfl hj)
          (pairIndex_mono le_rfl hj) (pairIndex_mono hi le_rfl) ≫ standardGridInv.{u} m ≫ φ) := by
      let a : ⦋1⦌ ⟶ m := SimplexCategory.mkOfLe i i' hi
      let b : ⦋1⦌ ⟶ m := SimplexCategory.mkOfLe j.rev j'.rev (Fin.rev_le_rev.mpr hj)
      have := hφ.isPullbackSquare (SSet.stdSimplex.objEquiv.symm a)
        (SSet.stdSimplex.objEquiv.symm b)
      change IsPullbackSquare ((SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ φ) at this
      rw [← Category.id_comp φ, ← standardGrid_standardGridInv, Category.assoc,
        ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_standardGrid] at this
      convert! this using 2
      refine eq_square _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [nerveEquiv_vertex_square] <;>
        exact congrArg₂ pairIndex rfl (Fin.rev_rev _).symm
    have key' {w x y z : MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len} (hwx : w ≤ x)
        (hwy : w ≤ y) (hxz : x ≤ z) (hyz : y ≤ z) (h₁ : w (some ⟨⟩) = x (some ⟨⟩))
        (h₂ : w none = y none) (h₃ : x none = z none) (h₄ : y (some ⟨⟩) = z (some ⟨⟩)) :
        IsPullbackSquare (square hwx hwy hxz hyz ≫ standardGridInv.{u} m ≫ φ) := by
      convert! key (i := w none) (i' := x none) (j := w (some ⟨⟩)) (j' := y (some ⟨⟩))
        ((hwx none).1 (by simp)) ((hwy (some ⟨⟩)).2 (by simp)) using 2
      refine eq_square _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [nerveEquiv_vertex_square]
      · exact (pairIndex_eta w).symm
      · exact (pairIndex_eta x).symm.trans (congrArg₂ pairIndex rfl h₁.symm)
      · exact (pairIndex_eta y).symm.trans (congrArg₂ pairIndex h₂.symm rfl)
      · exact (pairIndex_eta z).symm.trans (congrArg₂ pairIndex h₃.symm h₄.symm)
    rcases i with _ | ⟨⟨⟩⟩ <;> rcases j with _ | ⟨⟨⟩⟩
    · exact (hij rfl).elim
    · exact key' _ _ _ _ (h₁ _ (by simp)) (h₂ _ (by simp)) (h₃ _ (by simp)) (h₄ _ (by simp))
    · rw [isPullbackSquare_square_comm]
      exact key' _ _ _ _ (h₂ _ (by simp)) (h₁ _ (by simp)) (h₄ _ (by simp)) (h₃ _ (by simp))
    · exact (hij rfl).elim

lemma isSimplex_endpointDiagram
    {F : nerve (MultiIndex (some '' (Set.univ : Set PUnit.{u + 1})) m.len) ⟶ C}
    (hF : IsCartesianMultigrid (fun i : Option PUnit.{u + 1} ↦ i.elim E fun _ ↦ Set.univ) F) :
    IsSimplex E (endpointDiagram m ≫ F) where
  mem a j h := by
    rw [← Category.assoc, yonedaEquiv_comp]
    refine Set.mem_of_eq_of_mem (congrArg (F.app _) ?_) (hF.mem none
      (x := pairIndex (a.toOrderHom 0) j) (y := pairIndex (a.toOrderHom 1) j)
      (pairIndex_mono (a.toOrderHom.monotone (Fin.zero_le 1)) le_rfl) ?_)
    · exact ComposableArrows.ext₁ (funext fun i ↦ by rcases i with _ | _ <;> rfl)
        (funext fun i ↦ by rcases i with _ | _ <;> rfl) (Subsingleton.elim _ _)
    · rintro (_ | _) hi
      exacts [(hi rfl).elim, rfl]
  cartesian a b h := by
    have ha := a.toOrderHom.monotone (Fin.zero_le 1)
    have hb := b.toOrderHom.monotone (Fin.zero_le 1)
    have := hF.isPullbackSquare (i := none) (j := some ⟨⟩) (by simp)
      (w := pairIndex (a.toOrderHom 0) (b.toOrderHom 1))
      (x := pairIndex (a.toOrderHom 1) (b.toOrderHom 1))
      (y := pairIndex (a.toOrderHom 0) (b.toOrderHom 0))
      (z := pairIndex (a.toOrderHom 1) (b.toOrderHom 0))
      (pairIndex_mono ha le_rfl) (pairIndex_mono le_rfl hb) (pairIndex_mono le_rfl hb)
      (pairIndex_mono ha le_rfl)
      (by rintro (_ | _) hi <;> first | rfl | exact (hi rfl).elim)
      (by rintro (_ | _) hi <;> first | rfl | exact (hi rfl).elim)
      (by rintro (_ | _) hi <;> first | rfl | exact (hi rfl).elim)
      (by rintro (_ | _) hi <;> first | rfl | exact (hi rfl).elim)
    rw [← Category.assoc]
    convert! this using 2
    refine eq_square _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [square.vertex_def] <;>
      exact funext fun i ↦ by rcases i with _ | _ <;> rfl

variable (C E) in
/-- The correspondences given by a cartesian grid: the interval `[i, j]` is sent to the value at
`(i, j)`. -/
def ofCartesianGrid : cartesianGrids C E ⟶ corr C E where
  app m := ↾fun F ↦ ⟨endpointDiagram m.unop ≫ F.val,
    isSimplex_endpointDiagram F.property⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.val)
      (endpointDiagram_comp_multiIndexMap θ.unop)).trans (Category.assoc _ _ _)))

variable (C E) in
/-- The cartesian grids are the diagonal of the bisimplicial set of grids. -/
def cartesianGridsToDiagonal :
    cartesianGrids C E ⟶ Functor.diag SimplexCategoryᵒᵖ ⋙ gridBinerve C E where
  app m := ↾fun F ↦ ⟨standardGrid m.unop ≫ F.val, isGrid_standardGrid_comp F.property⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.val)
      (standardGrid_comp_multiIndexMap θ.unop)).trans (Category.assoc _ _ _)))

instance isIso_cartesianGridsToDiagonal : IsIso (cartesianGridsToDiagonal C E) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun m ↦ (isIso_iff_bijective _).2
    ⟨fun F F' h ↦ Subtype.ext ?_, fun φ ↦
      ⟨⟨_, isCartesianMultigrid_standardGridInv_comp φ.property⟩, Subtype.ext ?_⟩⟩
  · have h' : standardGrid m.unop ≫ F.val = standardGrid m.unop ≫ F'.val := congrArg Subtype.val h
    rw [← Category.id_comp F.val, ← Category.id_comp F'.val, ← standardGridInv_standardGrid,
      Category.assoc, Category.assoc, h']
  · change standardGrid m.unop ≫ standardGridInv m.unop ≫ φ.val = φ.val
    rw [← Category.assoc, standardGrid_standardGridInv, Category.id_comp]

lemma ofCartesianGrid_comp_toRestrictedDiagonal :
    ofCartesianGrid C E ≫ toRestrictedDiagonal C E = cartesianGridsToDiagonal C E ≫
      (bisimplexOpCompYonedaObjIso (gridBinerve C E)).inv ≫
        restrictedDiagonalMap (gridBinerve C E) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun F ↦ ?_)
  refine NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
  let F' := (cartesianGridsToDiagonal C E).app m F
  have h : (((cartesianGridsToDiagonal C E ≫ (bisimplexOpCompYonedaObjIso (gridBinerve C E)).inv ≫
      restrictedDiagonalMap (gridBinerve C E)).app m F).app pq x) =
        (gridBinerve C E).map (x.val.down.1.op ×ₘ x.val.down.2.op) F' := by
    refine (congrArg (fun τ ↦ τ.app pq x) (restrictedDiagonalMap_app_apply (gridBinerve C E)
      ((bisimplexOpCompYonedaObjIso (gridBinerve C E)).inv.app m F'))).trans ?_
    rw [bisimplexOpCompYonedaObjIso_inv_app_apply]
    refine (bisimplexHomEquiv_symm_apply_app (gridBinerve C E) m.unop F' pq
      ((compactificationBisimplexToBisimplex.app m.unop).app pq x)).trans ?_
    rw [bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app]
    rfl
  rw [h]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.val)
    (gridRect_comp_endpointDiagram x)).trans (Category.assoc _ _ _))

/-- **Square grids and correspondences have the same diagrams.** The map from cartesian grids, with
the second direction reversed, to correspondences is a weak categorical equivalence. -/
theorem weakCategoricalEquivalences_ofCartesianGrid :
    weakCategoricalEquivalences (ofCartesianGrid C E) := by
  have h : weakCategoricalEquivalences (ofCartesianGrid C E ≫ toRestrictedDiagonal C E) := by
    rw [ofCartesianGrid_comp_toRestrictedDiagonal]
    exact weakCategoricalEquivalences.comp_mem _ _ (weakCategoricalEquivalences.of_isIso _)
      (weakCategoricalEquivalences.comp_mem _ _ (weakCategoricalEquivalences.of_isIso _)
        ((weakCategoricalEquivalences_iff_isLocalization _).2
          (restrictedDiagonalMap_isLocalization_empty _)))
  exact weakCategoricalEquivalences.of_postcomp _ _ (weakCategoricalEquivalences.of_isIso _) h

end SSet.corr
