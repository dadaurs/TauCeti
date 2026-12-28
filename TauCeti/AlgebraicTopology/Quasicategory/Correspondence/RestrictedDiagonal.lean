/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Grid
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic

/-!
# Correspondences as a restricted diagonal

Let `X` be the bisimplicial set whose `(p, q)`-bisimplices are the grids of pullback squares
`Δ[p] × Δ[q]ᵒᵖ ⟶ C` with first edges in `E`. An interval diagram `[i, j] ↦ s [i, j]` restricts to
a grid on every rectangle of intervals `{[α a, β b]}` with `α a ≤ β b` for all `a` and `b`, that
is, on every bisimplex of `Cpt_n`. Every chain of intervals lies in such a rectangle, and we deduce
that the simplicial set `corr C E` of correspondences is the restricted diagonal of `X`
(`SSet.corr.toRestrictedDiagonal`, `SSet.corr.isIso_toRestrictedDiagonal`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  CategoryTheory.Prod

namespace SSet.corr

variable {A B A' B' C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : SimplexCategory}
  {pq pq' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}

lemma IsGrid.tensorHom_comp {φ : A ⊗ B ⟶ C} (hφ : IsGrid E φ) (f : A' ⟶ A) (g : B' ⟶ B) :
    IsGrid E ((f ⊗ₘ g) ≫ φ) where
  mem a b := by
    have := hφ.mem (f.app _ a) (g.app _ b)
    rwa [← σ_naturality_apply] at this
  isPullbackSquare a b := by
    rw [tensorHom_comp_tensorHom_assoc, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact hφ.isPullbackSquare _ _

variable (C E) in
/-- The bisimplicial set of grids in `C`, contravariant in the second direction. -/
def gridBinerve : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u where
  obj pq := {φ : (stdSimplex.obj pq.1.unop ⊗ stdSimplex.obj pq.2.unop : SSet.{u}) ⟶ C // IsGrid E φ}
  map f := ↾fun φ ↦ ⟨
    (stdSimplex.map f.1.unop ⊗ₘ stdSimplex.map (SimplexCategory.rev.map f.2.unop)) ≫
    φ.val, φ.property.tensorHom_comp _ _⟩
  map_id _ := by ext φ; simp
  map_comp _ _ := by ext φ; simp

lemma interval_congr {i j i' j' : Fin (n.len + 1)} {h : i ≤ j} {h' : i' ≤ j'} (hi : i = i')
    (hj : j = j') : interval.{u} i j h = interval i' j' h' := by
  subst hi hj
  rfl

/-- A bisimplex of `Cpt_n` is a rectangle of intervals. -/
def gridRect (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    (stdSimplex.obj pq.1.unop ⊗ stdSimplex.obj pq.2.unop : SSet.{u}) ⟶ shape.obj n where
  app _ := ↾fun z ↦ (show Monotone (fun i ↦ interval (n := n)
    (x.val.down.1.toOrderHom (z.1.down.toOrderHom i))
    (x.val.down.2.toOrderHom (z.2.down.toOrderHom i).rev) (x.property _ _)) from
    fun _ _ h ↦ ⟨x.val.down.1.toOrderHom.monotone (z.1.down.toOrderHom.monotone h),
      x.val.down.2.toOrderHom.monotone
        (Fin.rev_le_rev.mpr (z.2.down.toOrderHom.monotone h))⟩).functor
  naturality _ _ _ := rfl

lemma gridRect_map (f : pq ⟶ pq') (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    gridRect ((compactificationBisimplex.{u}.obj n).map f x) =
      (stdSimplex.map f.1.unop ⊗ₘ stdSimplex.map (SimplexCategory.rev.map f.2.unop)) ≫
        gridRect x := by
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine nerve.ext_of_isThin (funext fun i ↦ interval_congr rfl ?_)
  exact congrArg x.val.down.2.toOrderHom (Fin.rev_rev _).symm

lemma gridRect_map_app {n' : SimplexCategory} (θ : n ⟶ n')
    (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    gridRect ((compactificationBisimplex.{u}.map θ).app pq x) = gridRect x ≫ shape.map θ := rfl

lemma IsSimplex.isGrid {s : shape.obj n ⟶ C} (hs : IsSimplex E s)
    (x : (compactificationBisimplex.{u}.obj n).obj pq) : IsGrid E (gridRect x ≫ s) where
  mem a b := by
    refine Set.mem_of_eq_of_mem ?_ (hs.mem (a.down ≫ x.val.down.1)
      (x.val.down.2.toOrderHom (b.down.toOrderHom 0).rev) (x.property _ _))
    rw [yonedaEquiv_comp]
    refine congrArg (s.app _) (nerve.ext_of_isThin (funext fun i ↦ interval_congr rfl ?_))
    exact congrArg (fun k ↦ x.val.down.2.toOrderHom (Fin.rev (b.down.toOrderHom k)))
      (Subsingleton.elim (α := Fin 1) _ _)
  isPullbackSquare a b := by
    have := hs.cartesian (a.down ≫ x.val.down.1) (SimplexCategory.rev.map b.down ≫ x.val.down.2)
      (x.property _ _)
    convert! this using 1
    rw [← Category.assoc]
    refine congrArg (· ≫ s) (nerve.hom_ext_of_preorder fun v ↦ ?_)
    refine interval_congr rfl ?_
    exact congrArg (fun k ↦ x.val.down.2.toOrderHom (Fin.rev (b.down.toOrderHom k)))
      (Fin.rev_rev _).symm

variable (C E) in
/-- Restriction of interval diagrams to the rectangles of intervals. -/
def toRestrictedDiagonal : corr C E ⟶ restrictedDiagonal (gridBinerve C E) where
  app _ := ↾fun s ↦
    { app _ := ↾fun x ↦ ⟨gridRect x ≫ s.val, s.property.isGrid x⟩
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
        ((congrArg (· ≫ s.val) (gridRect_map f x)).trans (Category.assoc _ _ _)) }
  naturality _ _ _ := rfl

/-- The rectangle of intervals given by the endpoints of a chain of intervals. -/
def chainRect {d : SimplexCategory} (v : (shape.{u}.obj n).obj (op d)) :
    (compactificationBisimplex.{u}.obj n).obj (op d, op d) :=
  ⟨⟨(SimplexCategory.mkHom ⟨fun i ↦ (OrderDual.ofDual (v.obj i).down).fst,
      fun _ _ h ↦ (v.monotone h).1⟩,
    SimplexCategory.mkHom ⟨fun i ↦ (OrderDual.ofDual (v.obj i.rev).down).snd,
      fun _ _ h ↦ (v.monotone (Fin.rev_le_rev.mpr h)).2⟩)⟩, fun i j ↦
    (v.monotone (Fin.le_last i)).1.trans
      ((OrderDual.ofDual (v.obj (Fin.last _)).down).fst_le_snd.trans
      (v.monotone (Fin.le_last j.rev)).2)⟩

/-- Every chain of intervals is the diagonal of its rectangle. -/
lemma gridRect_chainRect {d : SimplexCategory} (v : (shape.{u}.obj n).obj (op d)) :
    lift (𝟙 _) (𝟙 _) ≫ gridRect (chainRect v) = yonedaEquiv.symm v := by
  refine nerve.hom_ext_of_preorder fun w ↦ ?_
  let k : Fin (d.len + 1) := w.down.toOrderHom 0
  exact interval_congr (i' := (OrderDual.ofDual (v.obj k).down).fst)
    (j' := (OrderDual.ofDual (v.obj k).down).snd)
    (h' := (OrderDual.ofDual (v.obj k).down).fst_le_snd)
    rfl (congrArg (fun k ↦ (OrderDual.ofDual (v.obj k).down).snd) (Fin.rev_rev k))

/-- The rectangle of a chain of intervals in a given rectangle. -/
lemma chainRect_gridRect (x : (compactificationBisimplex.{u}.obj n).obj pq) {d : SimplexCategory}
    (a : d ⟶ pq.1.unop) (b : d ⟶ pq.2.unop) :
    chainRect ((gridRect x).app (op d) (stdSimplex.objEquiv.symm a, stdSimplex.objEquiv.symm b)) =
      (compactificationBisimplex.{u}.obj n).map (a.op ×ₘ (SimplexCategory.rev.map b).op) x := rfl

/-- A restriction of a grid along a pair of maps, evaluated on the diagonal. -/
lemma lift_comp_gridBinerve_map (φ : (gridBinerve C E).obj pq) {d : SimplexCategory}
    (a : d ⟶ pq.1.unop) (b : d ⟶ pq.2.unop) :
    lift (𝟙 _) (𝟙 _) ≫ ((gridBinerve C E).map (Y := (op d, op d))
      (a.op ×ₘ (SimplexCategory.rev.map b).op) φ).val =
        yonedaEquiv.symm (stdSimplex.objEquiv.symm a, stdSimplex.objEquiv.symm b) ≫ φ.val := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ.val) ?_)
  change lift (𝟙 _) (𝟙 _) ≫ (stdSimplex.map a ⊗ₘ
    stdSimplex.map (SimplexCategory.rev.map (SimplexCategory.rev.map b))) = _
  rw [SimplexCategory.rev_map_rev_map, lift_map, Category.id_comp, Category.id_comp]
  rfl

section Inverse

variable (ψ : compactificationBisimplex.{u}.obj n ⟶ gridBinerve C E)

/-- The value of a compatible family of grids on a chain of intervals. -/
def ofRestrictedDiagonalApp (d : SimplexCategory) (v : (shape.{u}.obj n).obj (op d)) :
    C.obj (op d) :=
  yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ (ψ.app _ (chainRect v)).val)

lemma ofRestrictedDiagonalApp_gridRect (x : (compactificationBisimplex.{u}.obj n).obj pq)
    {d : SimplexCategory} (z : (stdSimplex.obj pq.1.unop ⊗ stdSimplex.obj pq.2.unop : SSet.{u}).obj
      (op d)) :
    ofRestrictedDiagonalApp ψ d ((gridRect x).app _ z) = (ψ.app _ x).val.app _ z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
  rw [ofRestrictedDiagonalApp, chainRect_gridRect, ψ.naturality_apply, lift_comp_gridBinerve_map,
    yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  rfl

/-- The interval diagram given by a compatible family of grids. -/
def ofRestrictedDiagonal : shape.obj n ⟶ C where
  app d := ↾ofRestrictedDiagonalApp ψ d.unop
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    -- The chain `v` and its faces lie in the rectangle of `v`.
    have hv : (gridRect (chainRect v)).app d (stdSimplex.objEquiv.symm (𝟙 d.unop),
        stdSimplex.objEquiv.symm (𝟙 d.unop)) = v :=
      (congrArg yonedaEquiv (gridRect_chainRect v)).trans (Equiv.apply_symm_apply _ _)
    have h (d') (z) := ofRestrictedDiagonalApp_gridRect ψ (chainRect v) (d := d') z
    change ofRestrictedDiagonalApp ψ d'.unop ((shape.obj n).map θ v) =
      C.map θ (ofRestrictedDiagonalApp ψ d.unop v)
    rw [← hv, ← (gridRect (chainRect v)).naturality_apply, h, h,
      (ψ.app _ (chainRect v)).val.naturality_apply]

lemma gridRect_comp_ofRestrictedDiagonal (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    gridRect x ≫ ofRestrictedDiagonal ψ = (ψ.app _ x).val :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    ofRestrictedDiagonalApp_gridRect ψ x z)

lemma isSimplex_ofRestrictedDiagonal : IsSimplex E (ofRestrictedDiagonal ψ) where
  mem a j h := by
    let x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋0⦌) :=
      ⟨⟨(a, SimplexCategory.const _ _ j)⟩,
        fun i _ ↦ (a.toOrderHom.monotone (Fin.le_last i)).trans h⟩
    have := (ψ.app _ x).property.mem (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    rw [← gridRect_comp_ofRestrictedDiagonal] at this
    exact this
  cartesian a b h := by
    let x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌) :=
      ⟨⟨(a, b)⟩, fun i j ↦ (a.toOrderHom.monotone (Fin.le_last i)).trans
        (h.trans (b.toOrderHom.monotone (Fin.zero_le j)))⟩
    have := (ψ.app _ x).property.isPullbackSquare (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have h₁ : yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 𝟙 (Δ[1] : SSet.{u}) :=
      yonedaEquiv.symm_apply_apply (𝟙 (Δ[1] : SSet.{u}))
    rw [← gridRect_comp_ofRestrictedDiagonal] at this
    rwa [h₁, id_tensorHom_id, Category.id_comp] at this

end Inverse

/-- The correspondences are the restricted diagonal of the bisimplicial set of grids. -/
instance isIso_toRestrictedDiagonal : IsIso (toRestrictedDiagonal C E) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ (isIso_iff_bijective _).2
    ⟨fun s s' h ↦ Subtype.ext ?_, fun ψ ↦ ?_⟩
  · refine NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_)
    have hs (s : (corr C E).obj n) : s.val.app d v = yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫
        (((toRestrictedDiagonal C E).app n s).app _ (chainRect (d := d.unop) v)).val) := by
      refine Eq.trans ?_ (congrArg yonedaEquiv (Category.assoc _ _ _))
      rw [gridRect_chainRect, yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rw [hs, hs, h]
  · refine ⟨⟨_, isSimplex_ofRestrictedDiagonal ψ⟩, ?_⟩
    exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (gridRect_comp_ofRestrictedDiagonal ψ x))

end SSet.corr
