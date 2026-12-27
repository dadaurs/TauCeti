/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Marking
public import TauCeti.AlgebraicTopology.Quasicategory.TruncatedEdge
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridDiagonal

/-!
# Grids from families of cartesianizations

Let `τ` be a grid in a quasicategory `C`. A family `G₀, …, G_m` of cartesianizations of `τ` and an
`m`-simplex of interpolation parameters, with its grid of upper sets `U i j`, give the grid in `C`
with values `G_i (U i j)`. We determine the maps and the comparison maps of the squares of this
grid. If the maps of `τ` in the two directions lie in geometric setups `E₁` and `E₂`, then so do
those of the new grid. If all comparison maps of `τ` are `n`-truncated, so are those of the new
grid, and they are `(n - 1)`-truncated if the parameters lie in the simultaneous boxes.

## Main declarations

* `TauCeti.evalGrid`: the grid of a family of cartesianizations.
* `TauCeti.rect_comp_evalGrid_mem`: its squares.
* `TauCeti.rect_comp_evalGrid_mem_of_inBox`: its squares when the parameters lie in the boxes.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed CategoryTheory.nerve CategoryTheory.Cartesianization

namespace TauCeti

variable {C : SSet.{u}} {k m n n' : SimplexCategory}

lemma GridParameters.grid_mono (z : GridParameters (Fin (n.len + 1)) k.len)
    {a b : Fin (k.len + 1) × Fin (k.len + 1)} (h : a ≤ b) : z.grid.obj a ≤ z.grid.obj b :=
  leOfHom (z.grid.map (homOfLE h.1, homOfLE h.2))

/-- The grid of upper sets of a simplex of parameters, as a monotone map. -/
noncomputable def GridParameters.shapeGrid (z : GridParameters (Fin (n.len + 1)) m.len) :
    Fin (m.len + 1) × Fin (m.len + 1) →o GridShape.{u} n :=
  ⟨fun a ↦ ⟨z.grid.obj a⟩, fun _ _ h ↦ z.grid_mono h⟩

lemma GridParameters.π_shapeGrid (z : GridParameters (Fin (n.len + 1)) m.len)
    (i j : Fin (m.len + 1)) : Shape.π _ (z.shapeGrid.{u} (i, j)).down =
      ((Shape.π _ (z.x i)).1, (Shape.π _ (z.x j)).2) := z.π_grid i j

lemma GridParameters.π_x_mono (z : GridParameters (Fin (n.len + 1)) m.len) {i i' : Fin (m.len + 1)}
    (h : i ≤ i') : Shape.π _ (z.x i) ≤ Shape.π _ (z.x i') :=
  (Shape.π _).monotone (z.x.monotone h)

/-- The grid whose value at `(i, j)` is the value of the `i`-th diagram of the family `g` at the
upper set of the parameters `z` at `(i, j)`. -/
noncomputable def evalGrid (z : GridParameters (Fin (n.len + 1)) m.len)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve (GridShape.{u} n))).obj C) :
    (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶ C :=
  lift (gridMap z.shapeGrid) (fst _ _) ≫ uncurry g

section Naturality

/-- Restriction of a family along a simplex operator. -/
lemma evalGrid_restrict (θ : k ⟶ m) (z : GridParameters (Fin (n.len + 1)) m.len)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve (GridShape.{u} n))).obj C) :
    evalGrid (z.restrict θ.toOrderHom) (SSet.stdSimplex.map θ ≫ g) =
      (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ evalGrid z g := by
  rw [evalGrid, evalGrid, uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc,
    tensorHom_fst]
  rfl

/-- Change of the indexing chain of the parameters. -/
lemma evalGrid_map (θ : n' ⟶ n) (z : GridParameters (Fin (n'.len + 1)) m.len)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve (GridShape.{u} n))).obj C) :
    evalGrid (z.map θ.toOrderHom) g = evalGrid z (g ≫ (pre (shapeMap θ)).app C) := by
  rw [evalGrid, evalGrid, uncurry_pre_app, lift_whiskerRight_assoc]
  congr 2
  refine hom_ext_of_preorder fun x ↦ congrArg ULift.up ?_
  exact Functor.congr_obj (z.grid_map θ.toOrderHom)
    (x.1.down.toOrderHom 0, x.2.down.toOrderHom 0)

/-- The grid of a constant family. -/
lemma evalGrid_const (z : GridParameters (Fin (n.len + 1)) m.len)
    (F : nerve (GridShape.{u} n) ⟶ C) :
    evalGrid z (const ((ihomObj₀Equiv _ C).symm F)) = gridMap z.shapeGrid ≫ F := by
  rw [evalGrid, const_ihomObj₀Equiv_symm, uncurry_curry, lift_fst_assoc]

/-- The grid of a constant family with value a projected grid. -/
lemma gridMap_shapeGrid_comp_projection (z : GridParameters (Fin (n.len + 1)) m.len) :
    gridMap z.shapeGrid ≫ shapeProjection.{u} n =
      SSet.stdSimplex.map (SimplexCategory.mkHom (OrderHom.fst.comp ((Shape.π _).comp z.x))) ⊗ₘ
        SSet.stdSimplex.map (SimplexCategory.mkHom (OrderHom.snd.comp ((Shape.π _).comp z.x))) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [tensorHom_fst]
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ ?_))))
    exact (congrArg Prod.fst (z.π_grid (x.1.down.toOrderHom i) (x.2.down.toOrderHom i)) :)
  · rw [tensorHom_snd]
    refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ ?_))))
    exact (congrArg Prod.snd (z.π_grid (x.1.down.toOrderHom i) (x.2.down.toOrderHom i)) :)

/-- At diagonal parameters a family of extensions of `τ` gives a restriction of `τ`. -/
lemma evalGrid_diag (θ : m ⟶ n)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve (GridShape.{u} n))).obj C)
    {τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C}
    (hg : g ≫ (pre (shapeInclusion n)).app C = const ((ihomObj₀Equiv _ C).symm τ)) :
    evalGrid (GridParameters.diag θ.toOrderHom) g =
      (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ τ := by
  have h : gridMap (GridParameters.diag θ.toOrderHom).shapeGrid =
      (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ shapeInclusion.{u} n :=
    hom_ext_of_preorder fun x ↦ congrArg ULift.up (GridParameters.interpolate_principal _ _)
  rw [evalGrid, h, ← lift_whiskerRight_assoc, ← uncurry_pre_app, hg, const_ihomObj₀Equiv_symm,
    uncurry_curry, lift_fst_assoc]

end Naturality

attribute [local instance high] Preorder.smallCategory

section Diagram

variable {Q : Type u} [PartialOrder Q]

/-- The nerve of a finite chain is a simplex. -/
def nerveToSimplex (m : SimplexCategory) :
    nerve (ULift.{u} (Fin (m.len + 1))) ⟶ SSet.stdSimplex.obj m where
  app _ := TypeCat.ofHom fun σ ↦ ⟨SimplexCategory.mkHom ⟨fun i ↦ (σ.obj i).down, σ.monotone⟩⟩
  naturality _ _ _ := rfl

/-- The vertices of a simplex. -/
abbrev vertex (m : SimplexCategory) (i : Fin (m.len + 1)) :
    (SSet.stdSimplex.obj m : SSet.{u}) _⦋0⦌ :=
  ⟨SimplexCategory.const _ _ i⟩

/-- A family of diagrams on `Q` indexed by a simplex, as a diagram on a product. -/
noncomputable def familyDiagram (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve Q)).obj C) :
    nerve (Q × ULift.{u} (Fin (m.len + 1))) ⟶ C :=
  lift (nerveMap (monotone_fst (α := Q) (β := ULift.{u} (Fin (m.len + 1)))).functor)
    (nerveMap (monotone_snd (α := Q) (β := ULift.{u} (Fin (m.len + 1)))).functor ≫
      nerveToSimplex m) ≫ uncurry g

variable (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve Q)).obj C)

omit g in
lemma monotone_prodMk (i : Fin (m.len + 1)) : Monotone fun U : Q ↦ (U, ULift.up.{u} i) :=
  fun _ _ h ↦ Prod.mk_le_mk.2 ⟨h, le_rfl⟩

/-- The members of a family are its restrictions. -/
lemma nerveMap_comp_familyDiagram (i : Fin (m.len + 1)) :
    nerveMap (monotone_prodMk i).functor ≫ familyDiagram g =
      ihomObj₀Equiv _ C (g.app _ (vertex m i)) :=
 by
  rw [familyDiagram, comp_lift_assoc]
  refine Eq.trans ?_ (ihomObj₀Equiv_app g _).symm
  refine congrArg₂ (fun a b ↦ lift a b ≫ uncurry g) rfl ?_
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ ?_))))
  rfl

/-- The maps between the members of a family are equivalences if the family lies in a Kan
complex. -/
lemma familyDiagram_app_mem_core {N : SSet.{u}} [KanComplex N] (r : SSet.stdSimplex.obj m ⟶ N)
    (f : N ⟶ (ihom (nerve Q)).obj C) (hg : r ≫ f = g) (U : Q) {i i' : Fin (m.len + 1)}
    (h : i ≤ i') : (familyDiagram g).app _ (leEdge (show (U, ULift.up.{u} i) ≤ (U, ULift.up i') from
      Prod.mk_le_mk.2 ⟨le_rfl, h⟩)).edge ∈ C.core.obj (op ⦋1⦌) := by
  subst hg
  let e := (leEdge (show ULift.up.{u} i ≤ ULift.up i' from h)).map (nerveToSimplex m)
  have h₁ := ((Edge.isEquivalence_of_kanComplex (e.map r)).map (f ≫ evalAt (vert U) C))
  refine Set.mem_of_eq_of_mem ?_ ((Edge.edge_mem_core_iff _).2 h₁)
  refine Eq.trans ?_ (uncurry_app_id_tensor (r ≫ f) (vert U) e)
  let e' := leEdge (show (U, ULift.up.{u} i) ≤ (U, ULift.up i') from Prod.mk_le_mk.2 ⟨le_rfl, h⟩)
  refine congrArg ((uncurry (r ≫ f)).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
  · exact edge_eq_of_eq (e'.map (nerveMap (monotone_fst (α := Q)).functor)) (Edge.id (vert U))
      rfl rfl
  · exact congrArg ((nerveToSimplex m).app _) (edge_eq_of_eq
      (e'.map (nerveMap (monotone_snd (α := Q)).functor)) (leEdge h) rfl rfl)

end Diagram

/-- Let `H` be a diagram on the product of a lattice and a chain whose maps in the direction of the
chain are equivalences at `u` and `w`. The comparison map of a square with initial vertices at `i`
and the others at `i` or `i'` is determined by the diagram at `i`. -/
private lemma hasComparisonIn_product [Quasicategory C] {Q : Type u} [Lattice Q]
    (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
    {E : Set (C _⦋1⦌)} (hE : IsBaseChangeStable E)
    (H : nerve (Q × ULift.{u} (Fin (m.len + 1))) ⟶ C) {i i' : Fin (m.len + 1)} (hi : i ≤ i')
    {s u v w : Q} (hsu : s ≤ u) (hsv : s ≤ v) (huw : u ≤ w) (hvw : v ≤ w)
    (h₁ : HasComparisonIn E (square hsu hsv le_sup_left le_sup_right ≫
      nerveMap (monotone_prodMk i).functor ≫ H))
    (h₂ : HasComparisonIn E (square (le_refl (u ⊔ v)) (le_refl _) (sup_le huw hvw)
      (sup_le huw hvw) ≫ nerveMap (monotone_prodMk i).functor ≫ H))
    (hu : H.app _ (leEdge (show (u, ULift.up.{u} i) ≤ (u, ULift.up i') from
      Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)).edge ∈ C.core.obj (op ⦋1⦌))
    (hw : H.app _ (leEdge (show (w, ULift.up.{u} i) ≤ (w, ULift.up i') from
      Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)).edge ∈ C.core.obj (op ⦋1⦌)) :
    HasComparisonIn E (square
      (show (s, ULift.up.{u} i) ≤ (u, ULift.up i') from Prod.mk_le_mk.2 ⟨hsu, hi⟩)
      (show (s, ULift.up.{u} i) ≤ (v, ULift.up i) from Prod.mk_le_mk.2 ⟨hsv, le_rfl⟩)
      (show (u, ULift.up.{u} i') ≤ (w, ULift.up i') from Prod.mk_le_mk.2 ⟨huw, le_rfl⟩)
      (show (v, ULift.up.{u} i) ≤ (w, ULift.up i') from Prod.mk_le_mk.2 ⟨hvw, hi⟩) ≫ H) := by
  have c₂ := HasComparisonIn.of_diagonal hC hE _ hsu hsv le_sup_left le_sup_right
    (sup_le huw hvw) h₁ h₂
  rw [← Category.assoc, square_comp_nerveMap] at c₂
  have hw' : (w, ULift.up.{u} i) ≤ (w, ULift.up i') := Prod.mk_le_mk.2 ⟨le_rfl, hi⟩
  have c₃ := HasComparisonIn.of_diagonal hC hE H _ _ _ _ hw' c₂
    (((app_leEdge_mem_truncatedEdges_succ_iff H hw').1 (truncatedEdges_subset_succ 0 hw)).mono
      hE.core_obj_subset)
  exact HasComparisonIn.of_le hC hE H (e := (s, ULift.up i)) (u := (u, ULift.up i)) le_rfl
    (Prod.mk_le_mk.2 ⟨hsu, le_rfl⟩) (Prod.mk_le_mk.2 ⟨hsv, le_rfl⟩) (Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)
    (Prod.mk_le_mk.2 ⟨huw, le_rfl⟩) (Prod.mk_le_mk.2 ⟨hvw, hi⟩)
    (hE.app_leEdge_mem_of_eq H _ rfl) (hE.core_obj_subset hu) c₃

/-- An edge of the product which first changes the first coordinate, by a map in `E`, and then the
second coordinate, by an equivalence, lies in `E`. -/
private lemma app_leEdge_product_mem {Q : Type u} [PartialOrder Q]
    {E : Set (C _⦋1⦌)} (hE : IsBaseChangeStable E)
    (H : nerve (Q × ULift.{u} (Fin (m.len + 1))) ⟶ C) {i i' : Fin (m.len + 1)} (hi : i ≤ i')
    {u w : Q} (h : u ≤ w)
    (h₁ : (nerveMap (monotone_prodMk i).functor ≫ H).app _ (leEdge h).edge ∈ E)
    (hw : H.app _ (leEdge (show (w, ULift.up.{u} i) ≤ (w, ULift.up i') from
      Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)).edge ∈ C.core.obj (op ⦋1⦌)) :
    H.app _ (leEdge (show (u, ULift.up.{u} i) ≤ (w, ULift.up i') from
      Prod.mk_le_mk.2 ⟨h, hi⟩)).edge ∈ E := by
  refine hE.app_leEdge_mem_of_le H (y := (w, ULift.up i)) (Prod.mk_le_mk.2 ⟨h, le_rfl⟩) _
    (Set.mem_of_eq_of_mem (congrArg (H.app _) ?_) h₁) (hE.core_obj_subset hw)
  exact edge_eq_of_eq _ ((leEdge h).map (nerveMap (monotone_prodMk i).functor)) rfl rfl

/-- The grid of a family is a restriction of the diagram on the product. -/
lemma gridMap_comp_familyDiagram (z : GridParameters (Fin (n.len + 1)) m.len)
    (g : SSet.stdSimplex.obj m ⟶ (ihom (nerve (GridShape.{u} n))).obj C) :
    gridMap ⟨fun a ↦ (z.shapeGrid a, ULift.up.{u} a.1),
      fun _ _ h ↦ Prod.mk_le_mk.2 ⟨z.shapeGrid.monotone h, h.1⟩⟩ ≫ familyDiagram g =
        evalGrid z g := by
  rw [familyDiagram, comp_lift_assoc]
  refine congrArg₂ (fun a b ↦ lift a b ≫ uncurry g) rfl ?_
  refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ ?_))))
  rfl

section Squares

variable [Quasicategory C] {E₁ E₂ E : Set (C _⦋1⦌)}
  (hC : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ σ, square.cospan σ = q ∧ IsPullbackSquare σ)
  (hE₁ : IsGeometricSetup C E₁) (hE₂ : IsGeometricSetup C E₂)
  {τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C}
  (g : SSet.stdSimplex.obj m ⟶ (cartesianizations τ : SSet))
  (z : GridParameters (Fin (n.len + 1)) m.len)
include hC hE₁ hE₂

omit g z in
/-- The squares of a diagram on the product whose members are cartesianizations of `τ` and whose
maps in the direction of the chain are equivalences. -/
private lemma square_mem_comparisonSquares (hE : IsBaseChangeStable E)
    (hR : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    (H : nerve (GridShape.{u} n × ULift.{u} (Fin (m.len + 1))) ⟶ C)
    (hH : ∀ i, IsExact (nerveMap (monotone_prodMk i).functor ≫ H))
    (hHτ : ∀ i, shapeInclusion n ≫ nerveMap (monotone_prodMk i).functor ≫ H = τ)
    {i i' : Fin (m.len + 1)} (hi : i ≤ i')
    (hc : ∀ U, H.app _ (leEdge (show (U, ULift.up.{u} i) ≤ (U, ULift.up i') from
      Prod.mk_le_mk.2 ⟨le_rfl, hi⟩)).edge ∈ C.core.obj (op ⦋1⦌))
    {s u v w : Shape (Fin (n.len + 1) × Fin (n.len + 1))}
    (hsu : s ≤ u) (hsv : s ≤ v) (huw : u ≤ w) (hvw : v ≤ w)
    (hsu' : (Shape.π _ s).2 = (Shape.π _ u).2) (hsv' : (Shape.π _ s).1 = (Shape.π _ v).1)
    (huw' : (Shape.π _ u).1 = (Shape.π _ w).1) (hvw' : (Shape.π _ v).2 = (Shape.π _ w).2)
    (h₁ : ∀ F : nerve (GridShape.{u} n) ⟶ C, IsExact F → shapeInclusion n ≫ F = τ →
      edgeRel F E s (u ⊓ v))
    (h₂ : ∀ F : nerve (GridShape.{u} n) ⟶ C, IsExact F → shapeInclusion n ≫ F = τ →
      ∀ h : (⟨u ⊔ v⟩ : GridShape.{u} n) ≤ ⟨w⟩,
        HasComparisonIn E (square (le_refl _) (le_refl _) h h ≫ F)) :
    square
      (show ((⟨s⟩ : GridShape.{u} n), ULift.up.{u} i) ≤ (⟨u⟩, ULift.up i') from
        Prod.mk_le_mk.2 ⟨hsu, hi⟩)
      (show ((⟨s⟩ : GridShape.{u} n), ULift.up.{u} i) ≤ (⟨v⟩, ULift.up i) from
        Prod.mk_le_mk.2 ⟨hsv, le_rfl⟩)
      (show ((⟨u⟩ : GridShape.{u} n), ULift.up.{u} i') ≤ (⟨w⟩, ULift.up i') from
        Prod.mk_le_mk.2 ⟨huw, le_rfl⟩)
      (show ((⟨v⟩ : GridShape.{u} n), ULift.up.{u} i) ≤ (⟨w⟩, ULift.up i') from
        Prod.mk_le_mk.2 ⟨hvw, hi⟩) ≫ H ∈ comparisonSquares E₁ E₂ E := by
  have hrow {B : Set (C _⦋1⦌)} (i : Fin (m.len + 1))
      {U V : Shape (Fin (n.len + 1) × Fin (n.len + 1))} (h : U ≤ V)
      (h' : edgeRel (nerveMap (monotone_prodMk i).functor ≫ H) B U V) :
      H.app _ (leEdge (show ((⟨U⟩ : GridShape.{u} n), ULift.up.{u} i) ≤ (⟨V⟩, ULift.up i) from
        Prod.mk_le_mk.2 ⟨h, le_rfl⟩)).edge ∈ B :=
    Set.mem_of_eq_of_mem (congrArg (H.app _) (edge_eq_of_eq _ ((leEdge (show
      (⟨U⟩ : GridShape.{u} n) ≤ ⟨V⟩ from h)).map (nerveMap (monotone_prodMk i).functor))
        rfl rfl)) (h' h)
  refine ⟨⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, ?_⟩
  · rw [square.edgeFst_comp_edge, edgeFst_square_zero]
    exact app_leEdge_product_mem hE₁.toIsBaseChangeStable H hi hsu
      (edgeRel_of_π_snd_eq (hHτ i) (hH i) hE₁ hR hsu hsu' hsu) (hc _)
  · rw [square.edgeFst_comp_edge, edgeFst_square_one]
    exact app_leEdge_product_mem hE₁.toIsBaseChangeStable H hi hvw
      (edgeRel_of_π_snd_eq (hHτ i) (hH i) hE₁ hR hvw hvw' hvw) (hc _)
  · rw [square.edgeSnd_comp_edge, edgeSnd_square_zero]
    exact hrow i hsv (edgeRel_of_π_fst_eq (hHτ i) (hH i) hE₁ hE₂ hR hsv hsv')
  · rw [square.edgeSnd_comp_edge, edgeSnd_square_one]
    exact hrow i' huw (edgeRel_of_π_fst_eq (hHτ i') (hH i') hE₁ hE₂ hR huw huw')
  · exact hasComparisonIn_product hC hE H hi hsu hsv huw hvw
      (((hH i).hasComparisonIn_square_iff hE hsu hsv le_sup_left le_sup_right rfl).2
        (h₁ _ (hH i) (hHτ i))) (h₂ _ (hH i) (hHτ i) _) (hc _) (hc _)

omit [Quasicategory C] hC hE₁ hE₂ z in
/-- The members of a family of cartesianizations are cartesianizations. -/
private lemma isExact_familyDiagram (i : Fin (m.len + 1)) :
    IsExact (nerveMap (monotone_prodMk i).functor ≫ familyDiagram (g ≫ Subcomplex.ι _)) ∧
      shapeInclusion n ≫ nerveMap (monotone_prodMk i).functor ≫
        familyDiagram (g ≫ Subcomplex.ι _) = τ := by
  obtain ⟨hg, hF⟩ := (range_le_cartesianizations_iff (g ≫ Subcomplex.ι _) τ).1
    (by rintro _ _ ⟨w, rfl⟩; exact (g.app _ w).property)
  rw [nerveMap_comp_familyDiagram]
  refine ⟨hF _, ?_⟩
  have := congrArg (fun f ↦ f.app _ (vertex m i)) hg
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, const_app_zero_apply,
    ← Equiv.symm_apply_apply (ihomObj₀Equiv _ C) ((g ≫ Subcomplex.ι _).app _ _),
    pre_app_app_ihomObj₀Equiv_symm] at this
  exact (ihomObj₀Equiv _ C).symm.injective this

/-- The squares of the grid of a family of cartesianizations, under conditions on the values of a
single cartesianization. -/
private lemma rect_comp_evalGrid_mem_aux (hE : IsBaseChangeStable E)
    (hR : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    (h₁ : ∀ F : nerve (GridShape.{u} n) ⟶ C, IsExact F → shapeInclusion n ≫ F = τ →
      ∀ {i i' j j' : Fin (m.len + 1)}, i ≤ i' → j ≤ j' → edgeRel F E (z.shapeGrid.{u} (i, j)).down
        ((z.shapeGrid.{u} (i', j)).down ⊓ (z.shapeGrid.{u} (i, j')).down))
    (h₂ : ∀ F : nerve (GridShape.{u} n) ⟶ C, IsExact F → shapeInclusion n ≫ F = τ →
      ∀ {i i' j j' : Fin (m.len + 1)} (_ : i ≤ i') (_ : j ≤ j')
        (h : (z.shapeGrid.{u} (i', j) ⊔ z.shapeGrid.{u} (i, j') : GridShape.{u} n) ≤
          z.shapeGrid.{u} (i', j')),
        HasComparisonIn E (square (le_refl _) (le_refl _) h h ≫ F))
    (a b : ⦋1⦌ ⟶ m) :
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ evalGrid z (g ≫ Subcomplex.ι _) ∈
      comparisonSquares E₁ E₂ E := by
  have := (kanComplex_and_isWeaklyContractible_cartesianizations hE₁ τ fun a b ↦ (hR a b).1 0).1
  obtain ⟨i, i', hi, rfl⟩ : ∃ i i', ∃ h : i ≤ i', a = SimplexCategory.mkOfLe i i' h :=
    ⟨_, _, a.toOrderHom.monotone (Fin.zero_le 1), SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))⟩
  obtain ⟨j, j', hj, rfl⟩ : ∃ j j', ∃ h : j ≤ j', b = SimplexCategory.mkOfLe j j' h :=
    ⟨_, _, b.toOrderHom.monotone (Fin.zero_le 1), SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))⟩
  rw [← gridMap_comp_familyDiagram, ← Category.assoc, rect_comp_gridMap]
  have key := square_mem_comparisonSquares hC hE₁ hE₂ hE hR
    (familyDiagram (g ≫ Subcomplex.ι _)) (fun i ↦ (isExact_familyDiagram g i).1)
    (fun i ↦ (isExact_familyDiagram g i).2) hi
    (fun U ↦ familyDiagram_app_mem_core _ g (Subcomplex.ι _) rfl U hi)
    (s := (z.shapeGrid.{u} (i, j)).down) (u := (z.shapeGrid.{u} (i', j)).down)
    (v := (z.shapeGrid.{u} (i, j')).down) (w := (z.shapeGrid.{u} (i', j')).down)
    (z.shapeGrid.{u}.monotone ⟨hi, le_rfl⟩) (z.shapeGrid.{u}.monotone ⟨le_rfl, hj⟩)
    (z.shapeGrid.{u}.monotone ⟨le_rfl, hj⟩) (z.shapeGrid.{u}.monotone ⟨hi, le_rfl⟩)
    (by rw [z.π_shapeGrid, z.π_shapeGrid]) (by rw [z.π_shapeGrid, z.π_shapeGrid])
    (by rw [z.π_shapeGrid, z.π_shapeGrid]) (by rw [z.π_shapeGrid, z.π_shapeGrid])
    (fun F hF hFτ ↦ h₁ F hF hFτ hi hj) (fun F hF hFτ ↦ h₂ F hF hFτ hi hj)
  refine Set.mem_of_eq_of_mem (congrArg (· ≫ familyDiagram _) ?_) key
  exact rfl

/-- **Squares of the grid of a family.** Let `τ` be a grid whose maps in the first and second
direction lie in `E₁` and `E₂` and whose comparison maps are truncated. Then the grid of every
family of cartesianizations of `τ` has the same properties. -/
theorem rect_comp_evalGrid_mem {l : ℕ} (hR : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈
        comparisonSquares E₁ E₂ (truncatedEdges C l)) (a b : ⦋1⦌ ⟶ m) :
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ evalGrid z (g ≫ Subcomplex.ι _) ∈
      comparisonSquares E₁ E₂ (truncatedEdges C l) := by
  have hE := isBaseChangeStable_truncatedEdges hC l
  refine rect_comp_evalGrid_mem_aux hC hE₁ hE₂ g z hE (fun a b ↦ (hR a b).1)
    (fun F hF hFτ i i' j j' hi hj ↦ ?_)
    (fun F hF hFτ i i' j j' hi hj h ↦ ?_) a b
  · refine edgeRel_of_π_eq hFτ hF hE (fun a b ↦ (hR a b).2)
      (le_inf (z.shapeGrid.{u}.monotone ⟨hi, le_rfl⟩) (z.shapeGrid.{u}.monotone ⟨le_rfl, hj⟩)) ?_
    rw [Shape.π_inf, z.π_shapeGrid, z.π_shapeGrid, z.π_shapeGrid]
    exact Prod.ext (inf_eq_right.2 (z.π_x_mono hi).1).symm (inf_eq_left.2 (z.π_x_mono hj).2).symm
  · refine (app_leEdge_mem_truncatedEdges_succ_iff F h).1 (truncatedEdges_subset_succ l ?_)
    refine edgeRel_of_π_eq hFτ hF hE (fun a b ↦ (hR a b).2) h ?_ h
    refine (Shape.π_sup _ _).trans ?_
    rw [z.π_shapeGrid, z.π_shapeGrid, z.π_shapeGrid]
    exact Prod.ext (sup_eq_left.2 (z.π_x_mono hi).1) (sup_eq_right.2 (z.π_x_mono hj).2)

/-- **Squares of the grid of a family over the boxes.** In the situation of
`TauCeti.rect_comp_evalGrid_mem`, if the parameters lie in the simultaneous boxes, the comparison
maps of the grid of the family are truncated one level further. -/
theorem rect_comp_evalGrid_mem_of_inBox {l : ℕ} (hR : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈
        comparisonSquares E₁ E₂ (truncatedEdges C (l + 1))) (hz : Shape.InBox z.p z.q z.x)
    (a b : ⦋1⦌ ⟶ m) :
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ evalGrid z (g ≫ Subcomplex.ι _) ∈
      comparisonSquares E₁ E₂ (truncatedEdges C l) := by
  have hE := isBaseChangeStable_truncatedEdges hC l
  refine rect_comp_evalGrid_mem_aux hC hE₁ hE₂ g z hE (fun a b ↦ (hR a b).1)
    (fun F _ _ i i' j j' hi hj ↦ ?_)
    (fun F hF hFτ i i' j j' hi hj h ↦ ?_) a b
  · have e := (hz.interpolate_inf hi hj).trans (inf_comm _ _)
    exact (congrArg (edgeRel F _ (z.shapeGrid.{u} (i, j)).down) e).mp (edgeRel_refl hE _)
  · refine (app_leEdge_mem_truncatedEdges_succ_iff F h).1 ?_
    refine edgeRel_of_π_eq hFτ hF (isBaseChangeStable_truncatedEdges hC (l + 1))
      (fun a b ↦ (hR a b).2) h ?_ h
    refine (Shape.π_sup _ _).trans ?_
    rw [z.π_shapeGrid, z.π_shapeGrid, z.π_shapeGrid]
    exact Prod.ext (sup_eq_left.2 (z.π_x_mono hi).1) (sup_eq_right.2 (z.π_x_mono hj).2)

omit hC hE₂ in
/-- **Vertices of the grid of a family.** Let `P` be a property of vertices which passes from the
target to the source of every edge in `E₁`. If the values of a grid `τ` with maps in `E₁` and `E₂`
satisfy `P`, so do the values of the grid of every family of cartesianizations of `τ`. -/
theorem rect_comp_evalGrid_mem_squaresOn {P : C _⦋0⦌ → Prop}
    (hP : ∀ ⦃x y : C _⦋0⦌⦄ (e : C.Edge x y), e.edge ∈ E₁ → P y → P x)
    (hR : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ commutingSquares E₁ E₂)
    (hτ : ∀ a b : ⦋1⦌ ⟶ n,
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ ∈ squaresOn P) (a b : ⦋1⦌ ⟶ m) :
    (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ evalGrid z (g ≫ Subcomplex.ι _) ∈
      squaresOn P := by
  -- The values of a single cartesianization.
  have key {F : nerve (GridShape.{u} n) ⟶ C} (hF : IsExact F) (hFτ : shapeInclusion n ≫ F = τ)
      (U : GridShape.{u} n) : P (F.app _ (vert U)) := by
    obtain ⟨⟨i, j⟩, hx, e⟩ := Shape.exists_mem_apply_π_eq (P := Fin (n.len + 1) × Fin (n.len + 1))
      Prod.snd (fun _ _ ↦ rfl) U.down
    have hU : U.down ≤ Shape.principal _ (i, j) := UpperSet.le_Ici.2 hx
    refine hP ((leEdge (show U ≤ ⟨Shape.principal _ (i, j)⟩ from hU)).map F)
      (edgeRel_of_π_snd_eq hFτ hF hE₁ hR hU (e.trans ?_) hU) ?_
    · rw [Shape.π_principal]
    · have := hτ (SimplexCategory.const _ _ i) (SimplexCategory.const _ _ j) 0 0
      rw [square.vertex_comp, ← hFτ, square.vertex_def] at this
      refine (congrArg P (congrArg (F.app _) (nerveEquiv.injective ?_))).mp this
      rfl
  intro c d
  rw [← gridMap_comp_familyDiagram, square.vertex_comp]
  generalize square.vertex _ c d = t
  let i := t.1.down.toOrderHom 0
  let U := z.shapeGrid.{u} (i, t.2.down.toOrderHom 0)
  refine (congrArg P ?_).mpr
    (key (isExact_familyDiagram g i).1 (isExact_familyDiagram g i).2 U)
  exact congrArg ((familyDiagram (g ≫ Subcomplex.ι _)).app _)
    (nerveEquiv.injective (a₂ := vert (U, ULift.up.{u} i)) rfl)

end Squares

end TauCeti
