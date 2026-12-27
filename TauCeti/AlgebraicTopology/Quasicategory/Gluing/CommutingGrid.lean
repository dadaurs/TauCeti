/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Compactification
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.GridNerve
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory
public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Gluing
import TauCeti.AlgebraicTopology.Quasicategory.Gluing.SquareComparison
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square

/-!
# Commuting grids in a quasicategory

Let `(C, E)` be a geometric setup on a quasicategory and let `E'` be a class of edges which contains
the degenerate edges, is closed under composition, and such that every edge of `C` is an edge of
`E'` followed by an edge of `E`. We consider the grids in `C` whose maps in the first direction lie
in `E` and whose maps in the second direction lie in `E'`, and prove that restriction to the
diagonal is a weak categorical equivalence from the simplicial set of these grids to `C`.

The triangular grids with a given diagonal `Δ[n] ⟶ C` form a weakly contractible simplicial set, by
the contractibility of the space of compactifications. A chain `g₀ ⟶ ⋯ ⟶ gₘ` of such grids and a
chain `a₀ ≤ ⋯ ≤ aₘ` in `{0, …, n}` give a triangular grid `(i, j) ↦ gᵢ (aᵢ, aⱼ)` of size `m`. Its
maps in the first direction lie in `E` because the components of a map of grids over a fixed
diagonal do. These grids interpolate between `C` and the simplicial set of triangular grids.

## Main declarations

* `TauCeti.commutingSquares`: the squares with edges in `E` and `E'`.
* `TauCeti.gridsOver`: the simplicial set of triangular grids with a given diagonal.
* `TauCeti.chainGrid`: the grid given by a chain of grids and a chain of indices.
* `TauCeti.weakCategoricalEquivalences_upperNerveToBase`,
  `TauCeti.weakCategoricalEquivalences_squareNerveToBase`: triangular and square commuting grids
  have the same diagrams as `C`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite CategoryTheory.nerve MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed

namespace TauCeti

variable {C : SSet.{u}} {m n k : SimplexCategory}

/-- The first coordinate, as a map from the triangle to the simplex. -/
noncomputable def triangleRow (n : SimplexCategory) :
    triangleNerve.{u}.obj n ⟶ SSet.stdSimplex.obj n :=
  triangleInclusion n ≫ fst _ _

@[reassoc (attr := simp)]
lemma triangleDiagonal_comp_row (n : SimplexCategory) :
    triangleDiagonal.{u} n ≫ triangleRow n = 𝟙 _ := by
  rw [triangleRow, triangleDiagonal_comp_inclusion_assoc, lift_fst]

lemma triangleNerve_map_comp_row (θ : m ⟶ n) :
    triangleNerve.{u}.map θ ≫ triangleRow n = triangleRow m ≫ SSet.stdSimplex.map θ := rfl

/-- Evaluate a chain `g` of triangular grids along a chain `a` of indices: the value at `(i, j)` is
the value at `(a i, a j)` of the `i`-th grid. -/
noncomputable def chainGrid (a : m ⟶ n)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (triangleNerve.{u}.obj n)).obj C) :
    triangleNerve.obj m ⟶ C :=
  lift (triangleNerve.map a) (triangleRow m) ≫ uncurry g

lemma chainGrid_comp_left (θ : k ⟶ m) (a : m ⟶ n)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (triangleNerve.{u}.obj n)).obj C) :
    chainGrid (θ ≫ a) (SSet.stdSimplex.map θ ≫ g) = triangleNerve.map θ ≫ chainGrid a g := by
  rw [chainGrid, chainGrid, uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc,
    triangleNerve_map_comp_row, Functor.map_comp]

lemma chainGrid_comp_right (a : k ⟶ m) (θ : m ⟶ n)
    (g : SSet.stdSimplex.obj k ⟶ (ihom (triangleNerve.{u}.obj n)).obj C) :
    chainGrid (a ≫ θ) g = chainGrid a (g ≫ (pre (triangleNerve.map θ)).app C) := by
  rw [chainGrid, chainGrid, uncurry_pre_app, lift_whiskerRight_assoc, Functor.map_comp]

/-- A constant chain of grids is evaluated by reindexing. -/
lemma chainGrid_const (a : m ⟶ n) (L : triangleNerve.{u}.obj n ⟶ C) :
    chainGrid a (const ((ihomObj₀Equiv _ C).symm L)) = triangleNerve.map a ≫ L := by
  rw [chainGrid, const_ihomObj₀Equiv_symm, uncurry_curry, lift_fst_assoc]

/-- Along the diagonal only the diagonal of the grids of the chain remains. -/
lemma triangleDiagonal_comp_chainGrid (a : m ⟶ n)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (triangleNerve.{u}.obj n)).obj C)
    {c : SSet.stdSimplex.obj n ⟶ C}
    (hg : g ≫ (pre (triangleDiagonal n)).app C = const ((ihomObj₀Equiv _ C).symm c)) :
    triangleDiagonal m ≫ chainGrid a g = SSet.stdSimplex.map a ≫ c := by
  have := congrArg (fun h ↦ lift (SSet.stdSimplex.map a) (𝟙 _) ≫ uncurry h) hg
  rw [uncurry_pre_app, lift_whiskerRight_assoc, const_ihomObj₀Equiv_symm, uncurry_curry,
    lift_fst_assoc, stdSimplex_map_comp_triangleDiagonal] at this
  rw [← this, chainGrid, comp_lift_assoc, triangleDiagonal_comp_row]

/-- The first coordinate of an edge in the second direction is degenerate. -/
private lemma triangleRow_app_leEdge {t t' : Triangle.{u} n.len} (h : t ≤ t')
    (e : t.row = t'.row) : (triangleRow n).app _ (leEdge h).edge =
      (Edge.id ((triangleRow n).app _ (vert t))).edge := by
  apply SSet.stdSimplex.objEquiv.injective
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  fin_cases i
  · rfl
  · exact (Fin.ext e).symm

/-- The triangle on one vertex is a point. -/
lemma triangleRow_comp_diagonal_zero :
    triangleRow.{u} ⦋0⦌ ≫ triangleDiagonal ⦋0⦌ = 𝟙 _ := by
  refine hom_ext_of_preorder fun x ↦ ?_
  have h (y : Triangle.{u} 0) : y.row = 0 ∧ y.col = 0 := by
    have := y.row_le_col
    have := y.col_le
    lia
  exact Triangle.ext_iff'.2 ⟨(h _).1.trans (h _).1.symm, (h _).2.trans (h _).2.symm⟩

/-- Along a constant chain of indices the grid does not depend on the grids of the chain. -/
lemma chainGrid_eq_of_factor (π : m ⟶ ⦋0⦌) (b : ⦋0⦌ ⟶ n)
    (g g' : SSet.stdSimplex.obj m ⟶ (ihom (triangleNerve.{u}.obj n)).obj C)
    (h : g ≫ (pre (triangleDiagonal n)).app C = g' ≫ (pre (triangleDiagonal n)).app C) :
    chainGrid (π ≫ b) g = chainGrid (π ≫ b) g' := by
  have e : triangleNerve.{u}.map b =
      triangleRow ⦋0⦌ ≫ SSet.stdSimplex.map b ≫ triangleDiagonal n := by
    rw [stdSimplex_map_comp_triangleDiagonal, ← Category.assoc, triangleRow_comp_diagonal_zero,
      Category.id_comp]
  rw [chainGrid_comp_right, chainGrid_comp_right, e, pre_map, pre_map]
  simp only [NatTrans.comp_app, ← Category.assoc, h]

/-- The squares in `C` whose edges in the first direction lie in `E` and whose edges in the second
direction lie in `E'`. -/
def commutingSquares (E E' : Set (C _⦋1⦌)) : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :=
  {σ | (∀ b, (square.edgeFst σ b).edge ∈ E) ∧ ∀ a, (square.edgeSnd σ a).edge ∈ E'}

private lemma nerveEquiv_vertex_triangleRect
    (x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌)) (a b : Fin 2) :
    nerveEquiv (square.vertex (triangleRect x) a b) =
      (⟨⟨(x.val.down.1.toOrderHom a, x.val.down.2.toOrderHom b), x.property _ _⟩⟩ :
        Triangle.{u} n.len) := by
  rw [square.vertex_def]
  fin_cases a <;> fin_cases b <;> rfl

/-- All squares of a triangular grid belong to `commutingSquares E E'` if and only if its maps in
the two coordinates lie in `E` and `E'`. -/
lemma forall_triangleRect_comp_mem_commutingSquares_iff {E E' : Set (C _⦋1⦌)}
    (φ : triangleNerve.{u}.obj n ⟶ C) :
    (∀ x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌),
      triangleRect x ≫ φ ∈ commutingSquares E E') ↔
      (∀ (t t' : Triangle.{u} n.len) (h : t ≤ t'), t.col = t'.col →
        φ.app _ (leEdge h).edge ∈ E) ∧
      ∀ (t t' : Triangle.{u} n.len) (h : t ≤ t'), t.row = t'.row →
        φ.app _ (leEdge h).edge ∈ E' := by
  refine ⟨fun H ↦ ⟨fun t t' h e ↦ ?_, fun t t' h e ↦ ?_⟩, fun H x ↦ ⟨fun b ↦ ?_, fun b ↦ ?_⟩⟩
  · let x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌) :=
      ⟨⟨(SimplexCategory.mkOfLe t.down.val.1 t'.down.val.1 h.1,
        SimplexCategory.const _ _ t'.down.val.2)⟩, fun i j ↦
          ((SimplexCategory.mkOfLe t.down.val.1 t'.down.val.1 h.1).toOrderHom.monotone
            (Fin.le_last i)).trans t'.down.property⟩
    have := (H x).1 0
    rw [square.edgeFst_comp_edge] at this
    refine Set.mem_of_eq_of_mem (congrArg _ (edge_eq_of_eq _ _ ?_ ?_)) this
    · refine nerveEquiv.injective (Eq.trans ?_ (nerveEquiv_vertex_triangleRect x 0 0).symm)
      exact Triangle.ext_iff'.2 ⟨rfl, e⟩
    · exact nerveEquiv.injective (nerveEquiv_vertex_triangleRect x 1 0).symm
  · let x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌) :=
      ⟨⟨(SimplexCategory.const _ _ t.down.val.1,
        SimplexCategory.mkOfLe t.down.val.2 t'.down.val.2 h.2)⟩, fun _ j ↦
          t.down.property.trans
            ((SimplexCategory.mkOfLe t.down.val.2 t'.down.val.2 h.2).toOrderHom.monotone
              (Fin.zero_le j))⟩
    have := (H x).2 0
    rw [square.edgeSnd_comp_edge] at this
    refine Set.mem_of_eq_of_mem (congrArg _ (edge_eq_of_eq _ _ ?_ ?_)) this
    · exact nerveEquiv.injective (nerveEquiv_vertex_triangleRect x 0 0).symm
    · refine nerveEquiv.injective (Eq.trans ?_ (nerveEquiv_vertex_triangleRect x 0 1).symm)
      exact Triangle.ext_iff'.2 ⟨e.symm, rfl⟩
  · obtain ⟨h, e⟩ := edge_eq_leEdge (square.edgeFst (triangleRect x) b) rfl rfl
    rw [square.edgeFst_comp_edge]
    refine Set.mem_of_eq_of_mem (congrArg (φ.app _) e) (H.1 _ _ _ ?_)
    rw [nerveEquiv_vertex_triangleRect, nerveEquiv_vertex_triangleRect]
    rfl
  · obtain ⟨h, e⟩ := edge_eq_leEdge (square.edgeSnd (triangleRect x) b) rfl rfl
    rw [square.edgeSnd_comp_edge]
    refine Set.mem_of_eq_of_mem (congrArg (φ.app _) e) (H.2 _ _ _ ?_)
    rw [nerveEquiv_vertex_triangleRect, nerveEquiv_vertex_triangleRect]
    rfl

/-- The squares in `C` whose vertices satisfy `P`. -/
def squaresOn (P : C _⦋0⦌ → Prop) : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :=
  {σ | ∀ a b, P (square.vertex σ a b)}

/-- All squares of a triangular grid have vertices in `P` if and only if its values satisfy `P`. -/
lemma forall_triangleRect_comp_mem_squaresOn_iff {P : C _⦋0⦌ → Prop}
    (φ : triangleNerve.{u}.obj n ⟶ C) :
    (∀ x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌),
      triangleRect x ≫ φ ∈ squaresOn P) ↔
      ∀ t : (triangleNerve.{u}.obj n) _⦋0⦌, P (φ.app _ t) := by
  refine ⟨fun H t ↦ ?_, fun H x a b ↦ ?_⟩
  · let s : Triangle.{u} n.len := nerveEquiv t
    let x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌) :=
      ⟨⟨(SimplexCategory.const _ _ s.down.val.1, SimplexCategory.const _ _ s.down.val.2)⟩,
        fun _ _ ↦ s.down.property⟩
    have h := H x 0 0
    rw [square.vertex_comp] at h
    refine Set.mem_of_eq_of_mem (s := {v | P v}) (congrArg (φ.app _) (nerveEquiv.injective ?_)) h
    exact (nerveEquiv_vertex_triangleRect x 0 0).symm
  · rw [square.vertex_comp]
    exact H _

/-- The simplices of `C` whose edges lie in `E₀` and whose vertices satisfy `P`. -/
def gridBase (E₀ : Set (C _⦋1⦌)) (P : C _⦋0⦌ → Prop) : C.Subcomplex :=
  wideSubcategory C E₀ ⊓ C.fullEnhancedSubcategory P

/-- A map factors through `gridBase E₀ P` if and only if its values on edges lie in `E₀` and its
values on vertices satisfy `P`. -/
lemma range_le_gridBase_iff {E₀ : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop} {Y : SSet.{u}} (f : Y ⟶ C) :
    Subcomplex.range f ≤ gridBase E₀ P ↔
      (∀ e : Y _⦋1⦌, f.app _ e ∈ E₀) ∧ ∀ y : Y _⦋0⦌, P (f.app _ y) := by
  rw [gridBase, le_inf_iff, range_le_wideSubcategory_iff, range_le_fullEnhancedSubcategory_iff]

/-- The value of the uncurried form of a family of maps at a pair of edges, the second of which is
degenerate. -/
lemma uncurry_app_tensor_id {K Y : SSet.{u}} (g : Y ⟶ (ihom K).obj C) {x x' : K _⦋0⦌}
    (e : K.Edge x x') (y : Y _⦋0⦌) :
    ((e.tensor (Edge.id y)).map (uncurry g)).edge =
      (ihomObj₀Equiv _ C (g.app _ y)).app _ e.edge := by
  rw [ihomObj₀Equiv_app]
  refine congrArg ((uncurry g).app _) (Prod.ext rfl ?_)
  exact (Edge.id_edge y).trans (σ_zero_eq_yonedaEquiv_const y)

/-- The value of the uncurried form of a family of maps at a pair of edges, the first of which is
degenerate. -/
lemma uncurry_app_id_tensor {K Y : SSet.{u}} (g : Y ⟶ (ihom K).obj C) (x : K _⦋0⦌)
    {y y' : Y _⦋0⦌} (f : Y.Edge y y') :
    (((Edge.id x).tensor f).map (uncurry g)).edge = (f.map (g ≫ evalAt x C)).edge := by
  rw [evalAt_eq, uncurry_eq]
  refine congrArg (((ihom.ev K).app C).app (op ⦋1⦌))
    (a₁ := ((Edge.id x).edge, g.app _ f.edge)) (a₂ := ((const x : (ihom K).obj C ⟶ K).app _
      (g.app _ f.edge), g.app _ f.edge)) (Prod.ext ?_ rfl)
  exact (Edge.id_edge x).trans (σ_zero_eq_yonedaEquiv_const x)

section

variable [Quasicategory C] {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E) {K Y : SSet.{u}}
  (g : Y ⟶ (ihom K).obj C) {x x' : K _⦋0⦌} (e : K.Edge x x') {y y' : Y _⦋0⦌} (f : Y.Edge y y')
include hE

omit [Quasicategory C] in
/-- An edge of a product maps to `E` if its two components do. -/
private lemma map_uncurry_tensor_mem
    (h : (ihomObj₀Equiv _ C (g.app _ y)).app _ e.edge ∈ E)
    (h' : (f.map (g ≫ evalAt x' C)).edge ∈ E) :
    ((e.tensor f).map (uncurry g)).edge ∈ E := by
  rw [← uncurry_app_tensor_id] at h
  rw [← uncurry_app_id_tensor] at h'
  exact hE.mem_of_compStruct (((Edge.CompStruct.compId e).tensor (.idComp f)).map (uncurry g)) h h'

/-- In the naturality square of an edge of `Fun(K, C)` at `e`, if three sides lie in `E`, so does
the fourth. -/
private lemma edge_map_evalAt_mem
    (h : (ihomObj₀Equiv _ C (g.app _ y)).app _ e.edge ∈ E)
    (h' : (ihomObj₀Equiv _ C (g.app _ y')).app _ e.edge ∈ E)
    (hf : (f.map (g ≫ evalAt x' C)).edge ∈ E) : (f.map (g ≫ evalAt x C)).edge ∈ E := by
  have hc := map_uncurry_tensor_mem hE g e f h hf
  rw [← uncurry_app_tensor_id] at h'
  rw [← uncurry_app_id_tensor]
  exact hE.mem_of_postcomp (((Edge.CompStruct.idComp e).tensor (.compId f)).map (uncurry g)) h' hc

end

section

variable (R : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))

/-- The simplicial set of triangular grids with squares in `R` and diagonal `c`. -/
noncomputable def gridsOver (n : SimplexCategory) (c : SSet.stdSimplex.obj n ⟶ C) :
    ((ihom (triangleNerve.{u}.obj n)).obj C).Subcomplex :=
  fiber ((pre (triangleDiagonal n)).app C) ((ihomObj₀Equiv _ C).symm c) ⊓
    fullEnhancedSubcategory _ (fun L ↦
      ∀ x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌),
        triangleRect x ≫ ihomObj₀Equiv _ C L ∈ R)

lemma range_le_gridsOver_iff {Y : SSet.{u}} (g : Y ⟶ (ihom (triangleNerve.{u}.obj n)).obj C)
    (c : SSet.stdSimplex.obj n ⟶ C) :
    Subcomplex.range g ≤ gridsOver R n c ↔
      g ≫ (pre (triangleDiagonal n)).app C = const ((ihomObj₀Equiv _ C).symm c) ∧
      ∀ (y : Y _⦋0⦌) (x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌)),
        triangleRect x ≫ ihomObj₀Equiv _ C (g.app _ y) ∈ R := by
  rw [gridsOver, le_inf_iff, range_le_fiber_iff, range_le_fullEnhancedSubcategory_iff]

/-- Reindexing the grids over a simplex. -/
noncomputable def gridsOver.map (θ : m ⟶ n) {c : SSet.stdSimplex.obj n ⟶ C}
    {c' : SSet.stdSimplex.obj m ⟶ C} (h : SSet.stdSimplex.map θ ≫ c = c') :
    (gridsOver R n c : SSet) ⟶ gridsOver R m c' :=
  Subcomplex.lift ((gridsOver R n c).ι ≫ (pre (triangleNerve.map θ)).app C) (by
    obtain ⟨h₁, h₂⟩ := (range_le_gridsOver_iff R (gridsOver R n c).ι c).1 (by simp)
    refine (range_le_gridsOver_iff R _ _).2 ⟨?_, fun y x ↦ ?_⟩
    · have e (A B D : SSet.{u}) (f : A ⟶ B) (g : B ⟶ D) :
        (pre g).app C ≫ (pre f).app C = (pre (f ≫ g)).app C := by rw [pre_map]; rfl
      rw [Category.assoc, e, ← stdSimplex_map_comp_triangleDiagonal, ← e, reassoc_of% h₁,
        const_comp, pre_app_app_ihomObj₀Equiv_symm, h]
    · obtain ⟨L, hL⟩ := (ihomObj₀Equiv _ C).symm.surjective ((gridsOver R n c).ι.app _ y)
      have := h₂ y ((compactificationBisimplex.{u}.map θ).app _ x)
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [← hL] at this ⊢
      rwa [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, ← Category.assoc,
        ← triangleRect_map_app, ← Equiv.apply_symm_apply (ihomObj₀Equiv _ C) L])

@[reassoc (attr := simp)]
lemma gridsOver.map_ι (θ : m ⟶ n) {c : SSet.stdSimplex.obj n ⟶ C}
    {c' : SSet.stdSimplex.obj m ⟶ C} (h : SSet.stdSimplex.map θ ≫ c = c') :
    gridsOver.map R θ h ≫ (gridsOver R m c').ι =
      (gridsOver R n c).ι ≫ (pre (triangleNerve.map θ)).app C :=
  Subcomplex.lift_ι _ _

/-- The simplicial sets of grids over the simplices of `C`. -/
noncomputable def gridsOver.functor : C.Elements ⥤ SSet.{u} where
  obj x := gridsOver R x.obj.unop (SSet.yonedaEquiv.symm x.val)
  map {x y} g := gridsOver.map R g.hom.unop
    (by rw [← SSet.yonedaEquiv_symm_map, Quiver.Hom.op_unop, g.map_val])
  map_id x := by
    rw [← cancel_mono (Subcomplex.ι _), gridsOver.map_ι]
    simp
  map_comp {x y z} g h := by
    rw [← cancel_mono (Subcomplex.ι _), gridsOver.map_ι, Category.assoc, gridsOver.map_ι,
      gridsOver.map_ι_assoc]
    simp [pre_map]

end

section

variable {E₀ E E' : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop}

/-- If `E'` contains the degenerate edges and is closed under composition, the commuting triangular
grids are the compactifications. -/
lemma forall_triangleRect_comp_mem_iff_isCompactification
    (hE'₀ : ∀ v : C _⦋0⦌, C.σ 0 v ∈ E')
    (hE' : ∀ ⦃x y z : C _⦋0⦌⦄ (f : C.Edge x y) (g : C.Edge y z) (h : C.Edge x z),
      Nonempty (Edge.CompStruct f g h) → f.edge ∈ E' → g.edge ∈ E' → h.edge ∈ E')
    (φ : triangleNerve.{u}.obj n ⟶ C) :
    (∀ x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌),
      triangleRect x ≫ φ ∈ commutingSquares E E') ↔ IsGeometricSetup.IsCompactification E E' φ := by
  rw [forall_triangleRect_comp_mem_commutingSquares_iff]
  refine and_congr Iff.rfl ⟨fun H t t' h e _ ↦ H t t' h e, fun H t t' h e ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.2
  change t'.col = t.col + k at hk
  induction k generalizing t' with
  | zero =>
    obtain rfl : t = t' := Triangle.ext_iff'.2 ⟨e, hk.symm⟩
    refine Set.mem_of_eq_of_mem ?_ (hE'₀ (φ.app _ (vert t)))
    refine Eq.trans ?_ (σ_naturality_apply φ 0 (vert t))
    exact congrArg (φ.app _) (edge_eq_of_eq (leEdge h) (Edge.id (vert t)) rfl rfl)
  | succ k ih =>
    have := t'.col_le
    have := t.row_le_col
    let s : Triangle.{u} n.len := Triangle.mk t.row (t.col + k) (by lia) (by lia)
    have h₁ : t ≤ s := Triangle.le_iff.2 ⟨le_rfl, Nat.le_add_right _ _⟩
    have h₂ : s ≤ t' := Triangle.le_iff.2 ⟨e.le, by rw [Triangle.col_mk]; lia⟩
    exact hE' ((leEdge h₁).map φ) ((leEdge h₂).map φ) ((leEdge h).map φ)
      ((nerve.nonempty_compStruct_iff (homOfLE h₁) (homOfLE h₂) (homOfLE h)).2
        rfl |>.map (·.map φ)) (ih s h₁ rfl rfl) (H _ _ h₂ e hk)

/-- **Chains have weakly contractible spaces of commuting triangular grids.** The chains are those
with edges in `E₀` and vertices satisfying `P`, and `P` passes from the target to the source of
every edge in `E`. -/
theorem isWeaklyContractible_gridsOver [Quasicategory C] (hE : IsGeometricSetup C E)
    (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀) (hE'₀ : ∀ v : C _⦋0⦌, C.σ 0 v ∈ E')
    (hE' : ∀ ⦃x y z : C _⦋0⦌⦄ (f : C.Edge x y) (g : C.Edge y z) (h : C.Edge x z),
      Nonempty (Edge.CompStruct f g h) → f.edge ∈ E' → g.edge ∈ E' → h.edge ∈ E')
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E' ∧ p.edge ∈ E)
    (hP : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), e.edge ∈ E → P y → P x)
    (c : SSet.stdSimplex.obj n ⟶ C) (hc : Subcomplex.range c ≤ gridBase E₀ P) :
    IsWeaklyContractible (gridsOver (commutingSquares E E' ∩ squaresOn P) n c : SSet) := by
  obtain ⟨hc₁, hc₀⟩ := (range_le_gridBase_iff c).1 hc
  have : Mono (show Δ[n.len] ⟶ nerve (Triangle.{u} n.len) from triangleDiagonal n) :=
    mono_of_mono_fac (triangleDiagonal_comp_row n)
  have h := hE.isWeaklyContractible_compactifications (E' := E') (triangleDiagonal.{u} n)
    (triangleInclusion n ≫ snd _ _) (fun _ ↦ rfl) (fun _ ↦ rfl) hE₀ hE₀' hfac
    ((ihomObj₀Equiv _ C).symm c) (fun e ↦ by rw [Equiv.apply_symm_apply]; exact hc₁ _)
  have e : gridsOver (commutingSquares E E' ∩ squaresOn P) n c =
      fiber ((pre (triangleDiagonal n)).app C) ((ihomObj₀Equiv _ C).symm c) ⊓
        fullEnhancedSubcategory _ (fun L ↦
          IsGeometricSetup.IsCompactification E E' (ihomObj₀Equiv _ C L)) := by
    refine le_antisymm ?_ ?_
    · refine inf_le_inf le_rfl fun k L hL ↦
        (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_
      exact (forall_triangleRect_comp_mem_iff_isCompactification hE'₀ hE' _).1
        fun x ↦ ((mem_fullEnhancedSubcategory_obj_iff _ _).1 hL v x).1
    · intro k L hL
      refine ⟨hL.1, (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v x ↦ ?_⟩
      have hv := (mem_fullEnhancedSubcategory_obj_iff _ _).1 hL.2 v
      refine ⟨(forall_triangleRect_comp_mem_iff_isCompactification hE'₀ hE' _).2 hv x, ?_⟩
      revert x
      refine (forall_triangleRect_comp_mem_squaresOn_iff _).2 fun t ↦ ?_
      obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
      refine hP ((leEdge t.le_diag).map _) (hv.1 _ _ t.le_diag rfl) ?_
      obtain ⟨φ, hφ⟩ := (ihomObj₀Equiv _ C).symm.surjective
        (((ihom (triangleNerve.{u}.obj n)).obj C).map v.op L)
      have hd : triangleDiagonal n ≫ φ = c := by
        refine (ihomObj₀Equiv _ C).symm.injective ?_
        rw [← pre_app_app_ihomObj₀Equiv_symm, hφ]
        refine ((mem_fiber_iff _ _ _).1 ((fiber ((pre (triangleDiagonal n)).app C)
          ((ihomObj₀Equiv _ C).symm c)).map v.op hL.1)).trans ?_
        rw [Subsingleton.elim (SimplexCategory.const _ _ 0) (𝟙 ⦋0⦌)]
        simp
      rw [← hφ, Equiv.apply_symm_apply]
      let r : (SSet.stdSimplex.obj n : SSet.{u}) _⦋0⦌ :=
        ⟨SimplexCategory.const _ _ t.down.val.2⟩
      refine Set.mem_of_eq_of_mem (s := {v | P v}) ?_ (hc₀ r)
      rw [← hd]
      exact congrArg (φ.app _) (nerveEquiv.injective rfl)
  rwa [e]

/-- The grid obtained from a chain of commuting grids over `c` is commuting. -/
lemma triangleRect_comp_chainGrid_mem [Quasicategory C] (hE : IsGeometricSetup C E) (a : m ⟶ n)
    {c : SSet.stdSimplex.obj n ⟶ C}
    (g : SSet.stdSimplex.obj m ⟶ (gridsOver (commutingSquares E E' ∩ squaresOn P) n c : SSet))
    (x : (compactificationBisimplex.{u}.obj m).obj (op ⦋1⦌, op ⦋1⦌)) :
    triangleRect x ≫ chainGrid a (g ≫ Subcomplex.ι _) ∈ commutingSquares E E' ∩ squaresOn P := by
  obtain ⟨hg, hR⟩ := (range_le_gridsOver_iff (commutingSquares E E' ∩ squaresOn P)
    (g ≫ Subcomplex.ι _) c).1
    (by rintro _ _ ⟨w, rfl⟩; exact (g.app _ w).property)
  generalize g ≫ Subcomplex.ι _ = g at hg hR
  have hRP y := (forall_triangleRect_comp_mem_squaresOn_iff _).1 fun x ↦ (hR y x).2
  replace hR y := (forall_triangleRect_comp_mem_commutingSquares_iff _).1 fun x ↦ (hR y x).1
  refine ⟨?_, (forall_triangleRect_comp_mem_squaresOn_iff _).2 (fun t ↦ ?_) x⟩
  swap
  · have := hRP ((triangleRow m).app _ t) ((triangleNerve.map a).app _ t)
    rwa [ihomObj₀Equiv_app_vertex] at this
  revert x
  rw [forall_triangleRect_comp_mem_commutingSquares_iff]
  have key (t t' : Triangle.{u} m.len) (h : t ≤ t') : (chainGrid a g).app _ (leEdge h).edge =
      (((leEdge ((Triangle.map a.toOrderHom).monotone h)).tensor
        ((leEdge h).map (triangleRow m))).map (uncurry g)).edge :=
    congrArg ((uncurry g).app _) (Prod.ext (edge_eq_of_eq ((leEdge h).map (triangleNerve.map a))
      (leEdge ((Triangle.map a.toOrderHom).monotone h)) rfl rfl) rfl)
  have hE₂ (t : Triangle.{u} n.len) {y y' : (SSet.stdSimplex.obj m : SSet.{u}) _⦋0⦌}
      (f : Edge y y') : (f.map (g ≫ evalAt (K := triangleNerve.obj n) (vert t) C)).edge ∈ E := by
    refine edge_map_evalAt_mem hE g (leEdge t.le_diag) f ((hR y).1 _ _ t.le_diag rfl)
      ((hR y').1 _ _ t.le_diag rfl) ?_
    let r : (SSet.stdSimplex.obj n : SSet.{u}) _⦋0⦌ :=
      ⟨SimplexCategory.const _ _ t.down.val.2⟩
    have hr : (triangleDiagonal n).app _ r = vert t.diag := nerveEquiv.injective rfl
    have := congrArg (· ≫ evalAt r C) hg
    rw [Category.assoc, pre_app_comp_evalAt, hr, const_comp] at this
    refine Set.mem_of_eq_of_mem ((congrArg (fun h ↦ h.app _ f.edge) this).trans ?_)
      (hE.mem_of_isEquivalence _ (Edge.isEquivalence_id
        ((evalAt r C).app _ ((ihomObj₀Equiv _ C).symm c))))
    exact ((Edge.id_edge _).trans (σ_zero_eq_yonedaEquiv_const _)).symm
  refine ⟨fun t t' h e ↦ ?_, fun t t' h e ↦ ?_⟩
  · rw [key]
    refine map_uncurry_tensor_mem hE g _ _ ((hR _).1 _ _ _ ?_) (hE₂ _ _)
    exact congrArg (fun i : Fin (m.len + 1) ↦ (a.toOrderHom i : ℕ)) (Fin.ext e)
  · rw [key]
    have h₁ := (hR ((triangleRow m).app _ (vert t))).2 _ _
      ((Triangle.map a.toOrderHom).monotone h)
      (congrArg (fun i : Fin (m.len + 1) ↦ (a.toOrderHom i : ℕ)) (Fin.ext e))
    have h₂ := uncurry_app_tensor_id g (leEdge ((Triangle.map a.toOrderHom).monotone h))
      ((triangleRow m).app _ (vert t))
    refine Set.mem_of_eq_of_mem (Eq.trans ?_ h₂) h₁
    exact congrArg (fun f ↦ (uncurry (A := triangleNerve.obj n) g).app (op ⦋1⦌)
      ((leEdge ((Triangle.map a.toOrderHom).monotone h)).edge, f)) (triangleRow_app_leEdge h e)

/-- Evaluate a chain of commuting grids over the simplex `x` along a chain of indices. -/
noncomputable def chainGrids [Quasicategory C] (hE : IsGeometricSetup C E) (x : C.Elements) :
    SSet.stdSimplex.obj x.obj.unop ⊗
        (gridsOver.functor (commutingSquares E E' ∩ squaresOn P)).obj x ⟶
      upperNerve (commutingSquares E E' ∩ squaresOn P) where
  app _ := TypeCat.ofHom fun z ↦ ⟨chainGrid z.1.down (SSet.yonedaEquiv.symm z.2 ≫ Subcomplex.ι _),
    triangleRect_comp_chainGrid_mem hE z.1.down _⟩
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    refine Eq.trans ?_ (chainGrid_comp_left θ.unop z.1.down _)
    refine congrArg (chainGrid _) ?_
    exact (congrArg (· ≫ Subcomplex.ι _) (SSet.yonedaEquiv_symm_map θ.unop z.2)).trans
      (Category.assoc _ _ _)

/-- Reindexing the chain of indices restricts the grids. -/
private lemma chainGrids_naturality [Quasicategory C] (hE : IsGeometricSetup C E)
    ⦃x y : C.Elements⦄ (g : x ⟶ y) :
    SSet.stdSimplex.map g.hom.unop ▷
        (gridsOver.functor (commutingSquares E E' ∩ squaresOn P)).obj x ≫
        chainGrids hE x =
      SSet.stdSimplex.obj y.obj.unop ◁
        (gridsOver.functor (commutingSquares E E' ∩ squaresOn P)).map g ≫
        chainGrids hE y := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
  refine (chainGrid_comp_right z.1.down g.hom.unop _).trans (congrArg (chainGrid _) ?_)
  let ζ : SSet.stdSimplex.obj m.unop ⟶ (gridsOver (commutingSquares E E' ∩ squaresOn P) x.obj.unop
    (SSet.yonedaEquiv.symm x.val) : SSet) := SSet.yonedaEquiv.symm z.2
  refine (Category.assoc ζ _ _).trans ((congrArg (ζ ≫ ·) (gridsOver.map_ι
    (commutingSquares E E' ∩ squaresOn P)
    g.hom.unop (by rw [← SSet.yonedaEquiv_symm_map, Quiver.Hom.op_unop, g.map_val])).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Subcomplex.ι _) (SSet.yonedaEquiv_symm_comp _ _))

/-- The diagonal of the grids over a simplex is that simplex. -/
private lemma chainGrids_comp [Quasicategory C] (hE : IsGeometricSetup C E) (x : C.Elements) :
    chainGrids (E' := E') (P := P) hE x ≫ upperNerveToBase _ =
      fst _ _ ≫ SSet.yonedaEquiv.symm x.val := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have h := (range_le_gridsOver_iff (commutingSquares E E' ∩ squaresOn P)
    (SSet.yonedaEquiv.symm z.2 ≫ Subcomplex.ι _) (SSet.yonedaEquiv.symm x.val)).1
    (by rintro _ _ ⟨w, rfl⟩; exact ((SSet.yonedaEquiv.symm z.2).app _ w).property)
  refine (congrArg SSet.yonedaEquiv (triangleDiagonal_comp_chainGrid z.1.down _ h.1)).trans ?_
  rw [← SSet.yonedaEquiv_symm_map, Equiv.apply_symm_apply]
  rfl

/-- Along a degenerate edge of indices, the family of grids is constant. -/
private lemma isEquivalence_chainGrids [Quasicategory C] (hE : IsGeometricSetup C E)
    (x : C.Elements) (i : (SSet.stdSimplex.obj x.obj.unop : SSet.{u}) _⦋0⦌)
    (r : ((gridsOver.functor (commutingSquares E E' ∩ squaresOn P)).obj x) _⦋1⦌) :
    (Edge.mk' ((chainGrids hE x).app _
      ((SSet.stdSimplex.obj x.obj.unop).σ 0 i, r))).IsEquivalence := by
  let N := (gridsOver.functor (commutingSquares E E' ∩ squaresOn P)).obj x
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
    (Edge.isEquivalence_id ((chainGrids hE x).app _ (i, N.δ 1 r)))
  rw [Edge.id_edge, Edge.mk'_edge]
  refine (σ_naturality_apply (chainGrids hE x) 0 (i, N.δ 1 r)).symm.trans ?_
  refine Subtype.ext (chainGrid_eq_of_factor (SimplexCategory.σ 0) i.down _ _ ?_)
  have h (r : N _⦋1⦌) := ((range_le_gridsOver_iff (commutingSquares E E' ∩ squaresOn P)
    (SSet.yonedaEquiv.symm r ≫ Subcomplex.ι _) (SSet.yonedaEquiv.symm x.val)).1
    (by rintro _ _ ⟨w, rfl⟩; exact ((SSet.yonedaEquiv.symm r).app _ w).property)).1
  exact (h _).trans (h r).symm

/-- Interpolation of the chains in a simplicial subset `D` of `C` by their spaces of commuting
triangular grids, if the diagonals of these grids lie in `D`. The parameters are the simplices
themselves, and only their degenerate edges are marked. -/
noncomputable def commutingInterpolation [Quasicategory C] (hE : IsGeometricSetup C E)
    {D : C.Subcomplex}
    (hD : Subcomplex.range (upperNerveToBase (commutingSquares E E' ∩ squaresOn P)) ≤ D) :
    Interpolation (Subcomplex.lift (upperNerveToBase _) hD) where
  M := NatTrans.mapElements D.ι ⋙ gridsOver.functor (commutingSquares E E' ∩ squaresOn P)
  S := (Functor.Elements.π _).leftOp ⋙ SSet.stdSimplex
  X := (Functor.Elements.π _).leftOp ⋙ SSet.stdSimplex
  ι := 𝟙 _
  W x := Set.range ((SSet.stdSimplex.obj x.obj.unop : SSet.{u}).σ 0)
  map_mem x y g := by
    rintro _ ⟨w, rfl⟩
    exact ⟨(SSet.stdSimplex.map g.hom.unop).app _ w, rfl⟩
  φ x := chainGrids hE ((NatTrans.mapElements D.ι).obj x)
  φ_naturality x y g := by
    exact chainGrids_naturality hE ((NatTrans.mapElements D.ι).map g)
  φ_mem x w hw r := by
    obtain ⟨i, rfl⟩ := hw
    exact isEquivalence_chainGrids hE ((NatTrans.mapElements D.ι).obj x) i r
  ψ x := chainGrids hE ((NatTrans.mapElements D.ι).obj x) ≫ Subcomplex.lift _ hD
  ψ_naturality x y g := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Subcomplex.lift _ hD)
      (chainGrids_naturality hE ((NatTrans.mapElements D.ι).map g))
  ψ_mem x w hw r := by
    obtain ⟨i, rfl⟩ := hw
    exact (isEquivalence_chainGrids hE ((NatTrans.mapElements D.ι).obj x) i r).mk'_app
      (Subcomplex.lift _ hD)
  φ_comp x := rfl
  d x := 𝟙 _
  d_naturality x y g := rfl
  d_mem x y := ⟨_, rfl⟩
  d_ψ x := by
    refine (cancel_mono D.ι).1 ?_
    let y := (NatTrans.mapElements D.ι).obj x
    have h : 𝟙 _ ▷ _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm y.val =
        fst _ ((gridsOver.functor (commutingSquares E E' ∩ squaresOn P)).obj y) ≫
          𝟙 _ ≫ SSet.yonedaEquiv.symm y.val :=
      whiskerRight_fst_assoc _ _ _
    refine (congrArg (𝟙 _ ▷ _ ≫ ·) (chainGrids_comp hE y)).trans (h.trans ?_)
    exact congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp x.val D.ι).symm

end

section

variable (R : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))

/-- A grid with squares in `R` as a vertex of the simplicial set of grids over its diagonal. -/
noncomputable def gridsOver.mk {c : SSet.stdSimplex.obj n ⟶ C} (L : triangleNerve.{u}.obj n ⟶ C)
    (hL : triangleDiagonal n ≫ L = c)
    (hL' : ∀ x : (compactificationBisimplex.{u}.obj n).obj (op ⦋1⦌, op ⦋1⦌),
      triangleRect x ≫ L ∈ R) : (gridsOver R n c : SSet) _⦋0⦌ :=
  ⟨(ihomObj₀Equiv _ C).symm L, by
    refine ⟨mem_fiber_of_app_eq_map _ _ _ (𝟙 _) ?_,
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 fun x ↦ ?_⟩
    · rw [pre_app_app_ihomObj₀Equiv_symm, hL]
      simp
    · rw [Equiv.apply_symm_apply]
      exact hL' x⟩

/-- Square grids give compatible vertices of the simplicial sets of triangular grids. -/
noncomputable def squareSection {D : C.Subcomplex}
    (hD : Subcomplex.range (upperNerveToBase R) ≤ D) :
    (Functor.const (squareNerve R).Elements).obj Δ[0] ⟶
      (toUpperNerve R ≫ Subcomplex.lift (upperNerveToBase R) hD).mapElements ⋙
        NatTrans.mapElements D.ι ⋙ gridsOver.functor R where
  app y := const (gridsOver.mk R (triangleInclusion y.obj.unop ≫ y.val.val)
    (SSet.yonedaEquiv.symm_apply_apply _).symm ((toUpperNerve R).app _ y.val).property)
  naturality y z g := by
    refine (comp_const _ _).trans ((const_comp _ _).symm ▸ congrArg const (Subtype.ext ?_))
    refine Eq.trans ?_ (pre_app_app_ihomObj₀Equiv_symm (triangleNerve.map g.hom.unop) _).symm
    exact congrArg (fun F : (squareNerve R).obj z.obj ↦
      (ihomObj₀Equiv _ C).symm (triangleInclusion z.obj.unop ≫ F.val)) g.map_val.symm

end

section

variable [Quasicategory C] {E₀ E E' : Set (C _⦋1⦌)} {P : C _⦋0⦌ → Prop}
  (hE : IsGeometricSetup C E) (hE₀ : IsGeometricSetup C E₀) (hE₀' : E ⊆ E₀) (hE₀'' : E' ⊆ E₀)

omit [Quasicategory C] in
include hE₀ hE₀' hE₀'' in
/-- The diagonal of a grid with maps in `E` and `E'` and vertices satisfying `P` has maps in `E₀`
and vertices satisfying `P`. -/
lemma range_upperNerveToBase_le :
    Subcomplex.range (upperNerveToBase (commutingSquares E E' ∩ squaresOn P)) ≤
      gridBase E₀ P := by
  refine (range_le_gridBase_iff _).2 ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have h := (forall_triangleRect_comp_mem_commutingSquares_iff _).1 fun x ↦ (φ.property x).1
    let x : Triangle.{u} 1 := Triangle.mk 0 0 le_rfl zero_le_one
    let y : Triangle.{u} 1 := Triangle.mk 1 1 le_rfl le_rfl
    let z : Triangle.{u} 1 := Triangle.mk 0 1 zero_le_one le_rfl
    have hxz : x ≤ z := Triangle.le_iff.2 ⟨le_rfl, zero_le_one⟩
    have hzy : z ≤ y := Triangle.le_iff.2 ⟨zero_le_one, le_rfl⟩
    obtain ⟨hxy, e⟩ := edge_eq_leEdge (a := x) (b := y)
      (Edge.mk' (SSet.yonedaEquiv (triangleDiagonal.{u} ⦋1⦌))) rfl rfl
    refine Set.mem_of_eq_of_mem (SSet.yonedaEquiv_comp (triangleDiagonal ⦋1⦌) φ.val) ?_
    refine Set.mem_of_eq_of_mem (congrArg (φ.val.app _) e) ?_
    exact hE₀.app_leEdge_mem_of_le φ.val hxz hzy (hE₀'' (h.2 _ _ hxz rfl)) (hE₀' (h.1 _ _ hzy rfl))
  · have h := (forall_triangleRect_comp_mem_squaresOn_iff _).1 fun x ↦ (φ.property x).2
    exact Set.mem_of_eq_of_mem (s := {v | P v}) (SSet.yonedaEquiv_comp _ _) (h _)

include hE₀ hE₀' hE₀'' in
omit [Quasicategory C] in
/-- The diagonal of a square grid with maps in `E` and `E'` and vertices satisfying `P` has maps in
`E₀` and vertices satisfying `P`. -/
lemma range_squareNerveToBase_le :
    Subcomplex.range (squareNerveToBase (commutingSquares E E' ∩ squaresOn P)) ≤
      gridBase E₀ P := by
  rw [← toUpperNerve_upperNerveToBase]
  let R := commutingSquares E E' ∩ squaresOn P
  exact le_trans (Subfunctor.range_comp_le (toUpperNerve R) (upperNerveToBase R))
    (range_upperNerveToBase_le hE₀ hE₀' hE₀'')

variable (hE'₀ : ∀ v : C _⦋0⦌, C.σ 0 v ∈ E')
  (hE' : ∀ ⦃x y z : C _⦋0⦌⦄ (f : C.Edge x y) (g : C.Edge y z) (h : C.Edge x z),
    Nonempty (Edge.CompStruct f g h) → f.edge ∈ E' → g.edge ∈ E' → h.edge ∈ E')
  (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E₀ → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
    (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ E' ∧ p.edge ∈ E)
  (hP : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), e.edge ∈ E → P y → P x)

include hE hE'₀ hE' hfac hP

/-- **Commuting grids and the quasicategory have the same diagrams.** Let `(C, E₀)` and `(C, E)` be
geometric setups on a quasicategory and let `E'` be a class of edges which contains the degenerate
edges and is closed under composition, with `E` and `E'` contained in `E₀`, such that every edge in
`E₀` is an edge of `E'` followed by an edge of `E`. Let `P` be a property of vertices which passes
from the target to the source of every edge in `E`. Then restriction to the diagonal, from the
triangular grids whose maps in the two directions lie in `E` and `E'` and whose vertices satisfy `P`
to the simplicial subset of `C` of edges in `E₀` and vertices satisfying `P`, is a weak categorical
equivalence. -/
theorem weakCategoricalEquivalences_upperNerveToBase :
    weakCategoricalEquivalences (Subcomplex.lift
      (upperNerveToBase (commutingSquares E E' ∩ squaresOn P))
        (range_upperNerveToBase_le hE₀ hE₀' hE₀'')) := by
  rw [weakCategoricalEquivalences_iff]
  intro Q _
  let R := commutingSquares E E' ∩ squaresOn P
  have hD := range_upperNerveToBase_le (P := P) hE₀ hE₀' hE₀''
  let F := commutingInterpolation hE hD
  have : IsIso F.ι := inferInstanceAs (IsIso (𝟙 _))
  exact F.isEquivalence_hoFunctor_map_pre F.hasExtensions_of_isIso
    (fun x ↦ isWeaklyContractible_gridsOver hE hE₀ hE₀' hE'₀ hE' hfac hP _ (by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
      exact x.val.property))
    (toUpperNerve R) (squareSection R hD) (fun y ↦ SSet.yonedaEquiv.symm y.val ≫ toUpperNerve R)
    (fun y z g ↦ by
      change SSet.stdSimplex.map g.hom.unop ≫ SSet.yonedaEquiv.symm y.val ≫ _ = _
      rw [← Category.assoc, ← SSet.yonedaEquiv_symm_map, Quiver.Hom.op_unop, g.map_val]
      rfl)
    (fun y w hw ↦ by
      obtain ⟨i, rfl⟩ := hw
      let h := SSet.yonedaEquiv.symm y.val ≫ toUpperNerve R
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp (Edge.isEquivalence_id (h.app _ i))
      rw [Edge.id_edge, Edge.mk'_edge]
      exact (σ_naturality_apply h 0 i).symm)
    (fun y ↦ by
      refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_)
      refine Eq.trans ?_ (chainGrid_const z.1.down (triangleInclusion y.obj.unop ≫ y.val.val))
      refine congrArg (chainGrid _) ?_
      refine (congrArg (· ≫ Subcomplex.ι _) ((SSet.yonedaEquiv_symm_comp z.2
        ((squareSection R hD).app y)).symm.trans (comp_const _ _))).trans (const_comp _ _))
    (fun y ↦ Category.id_comp _)
    ((weakCategoricalEquivalences_iff _).1 (weakCategoricalEquivalences_toUpperNerve R)) Q

/-- **Commuting square grids and the quasicategory have the same diagrams.** Under the hypotheses
of `weakCategoricalEquivalences_upperNerveToBase`, restriction to the diagonal, from the square
grids whose maps in the two directions lie in `E` and `E'` and whose vertices satisfy `P`, is a weak
categorical equivalence. -/
theorem weakCategoricalEquivalences_squareNerveToBase :
    weakCategoricalEquivalences (Subcomplex.lift
      (squareNerveToBase (commutingSquares E E' ∩ squaresOn P))
        (range_squareNerveToBase_le hE₀ hE₀' hE₀'')) := by
  have h := weakCategoricalEquivalences.comp_mem _ _ (weakCategoricalEquivalences_toUpperNerve _)
    (weakCategoricalEquivalences_upperNerveToBase hE hE₀ hE₀' hE₀'' hE'₀ hE' hfac hP)
  exact h

end

end TauCeti
