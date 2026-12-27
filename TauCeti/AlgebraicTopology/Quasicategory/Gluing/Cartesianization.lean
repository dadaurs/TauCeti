/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.CommutingGrid
public import TauCeti.CategoryTheory.Cartesianization.Projection
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square

/-!
# Cartesianizations of a grid in a quasicategory

Let `τ : Δ[n] ⊗ Δ[n] ⟶ C` be a grid in a quasicategory. A cartesianization of `τ` is an exact
diagram on the lattice of nonempty upper sets of `{0, …, n} × {0, …, n}` whose values at the
principal upper sets form the grid `τ`. If the maps of `τ` in the first direction have pullbacks,
the cartesianizations of `τ` form a contractible Kan complex. They depend functorially on `n`.

## Main declarations

* `TauCeti.GridShape`: the lattice of upper sets of a square grid.
* `TauCeti.cartesianizations`: the simplicial set of cartesianizations of a grid.
* `TauCeti.kanComplex_and_isWeaklyContractible_cartesianizations`: it is a contractible Kan complex.
* `TauCeti.cartesianizations.functor`: its dependence on the grid.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite CategoryTheory.nerve MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed CategoryTheory.Cartesianization

namespace TauCeti

variable {C : SSet.{u}} {m n k : SimplexCategory}

section Grids

variable {Q : Type u} [Preorder Q]

/-- The grid in the nerve of a preorder given by a monotone map. -/
def gridMap (f : Fin (m.len + 1) × Fin (m.len + 1) →o Q) :
    (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶ nerve Q where
  app _ := TypeCat.ofHom fun z ↦ Monotone.functor
    (f := fun i ↦ f (z.1.down.toOrderHom i, z.2.down.toOrderHom i)) fun _ _ h ↦
      f.monotone ⟨z.1.down.toOrderHom.monotone h, z.2.down.toOrderHom.monotone h⟩
  naturality _ _ _ := rfl

lemma gridMap_comp_nerveMap (f : Fin (m.len + 1) × Fin (m.len + 1) →o Q) {Q' : Type u}
    [Preorder Q'] (g : Q →o Q') : gridMap f ≫ nerveMap g.monotone.functor = gridMap (g.comp f) :=
  rfl

lemma map_tensorHom_map_comp_gridMap (θ : m ⟶ n) (f : Fin (n.len + 1) × Fin (n.len + 1) →o Q) :
    (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ gridMap f =
      gridMap (f.comp (θ.toOrderHom.prodMap θ.toOrderHom)) := rfl

/-- The rectangle of a grid spanned by two inequalities. -/
lemma rect_comp_gridMap (f : Fin (n.len + 1) × Fin (n.len + 1) →o Q) {i i' j j' : Fin (n.len + 1)}
    (hi : i ≤ i') (hj : j ≤ j') :
    (SSet.stdSimplex.map (SimplexCategory.mkOfLe i i' hi) ⊗ₘ
      SSet.stdSimplex.map (SimplexCategory.mkOfLe j j' hj)) ≫ gridMap f =
      square (d := f (i, j)) (a := f (i', j)) (b := f (i, j')) (c := f (i', j'))
        (f.monotone ⟨hi, le_rfl⟩) (f.monotone ⟨le_rfl, hj⟩) (f.monotone ⟨le_rfl, hj⟩)
        (f.monotone ⟨hi, le_rfl⟩) := by
  refine eq_square _ _ _ _ ?_ ?_ ?_ ?_ <;> rw [square.vertex_def] <;> rfl

end Grids

/-- The lattice of nonempty upper sets of the square `{0, …, n} × {0, …, n}`, ordered by reverse
inclusion. -/
abbrev GridShape (n : SimplexCategory) : Type u :=
  ULift.{u} (Shape (Fin (n.len + 1) × Fin (n.len + 1)))

/-- The map of lattices of upper sets induced by a simplex operator. -/
def GridShape.map (θ : m ⟶ n) : GridShape.{u} m →o GridShape.{u} n where
  toFun U := ⟨Shape.map (θ.toOrderHom.prodMap θ.toOrderHom) U.down⟩
  monotone' _ _ h := (Shape.map _).monotone h

/-- The map of nerves of the lattices of upper sets induced by a simplex operator. -/
def shapeMap (θ : m ⟶ n) : nerve (GridShape.{u} m) ⟶ nerve (GridShape.{u} n) :=
  nerveMap (GridShape.map θ).monotone.functor

@[simp]
lemma shapeMap_id (n : SimplexCategory) : shapeMap.{u} (𝟙 n) = 𝟙 _ := by
  refine hom_ext_of_preorder fun x ↦ congrArg ULift.up ?_
  exact DFunLike.congr_fun Shape.map_id (nerveEquiv x).down

lemma shapeMap_comp (θ : m ⟶ n) (θ' : n ⟶ k) :
    shapeMap.{u} (θ ≫ θ') = shapeMap θ ≫ shapeMap θ' := by
  refine hom_ext_of_preorder fun x ↦ congrArg ULift.up ?_
  exact DFunLike.congr_fun (Shape.map_comp (θ'.toOrderHom.prodMap θ'.toOrderHom)
    (θ.toOrderHom.prodMap θ.toOrderHom)) (nerveEquiv x).down

/-- The grid of principal upper sets. -/
def shapeInclusion (n : SimplexCategory) :
    (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ nerve (GridShape.{u} n) :=
  gridMap ⟨fun x ↦ ⟨Shape.principal _ x⟩, fun _ _ h ↦ (Shape.principal _).monotone h⟩

@[reassoc]
lemma shapeInclusion_naturality (θ : m ⟶ n) :
    shapeInclusion.{u} m ≫ shapeMap θ =
      (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ shapeInclusion n :=
  hom_ext_of_preorder fun _ ↦ congrArg ULift.up (Shape.map_principal _ _)

/-- Every upper set lies over the greatest lower bound of its elements. -/
noncomputable def shapeProjection (n : SimplexCategory) :
    nerve (GridShape.{u} n) ⟶ SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n where
  app _ := TypeCat.ofHom fun σ ↦
    (⟨SimplexCategory.mkHom ⟨fun i ↦ (Shape.π _ (σ.obj i).down).1,
        fun _ _ h ↦ ((Shape.π _).monotone (σ.monotone h)).1⟩⟩,
      ⟨SimplexCategory.mkHom ⟨fun i ↦ (Shape.π _ (σ.obj i).down).2,
        fun _ _ h ↦ ((Shape.π _).monotone (σ.monotone h)).2⟩⟩)
  naturality _ _ _ := rfl

private lemma prod_ext_stdSimplex {k : SimplexCategoryᵒᵖ}
    {x y : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}).obj k}
    (h : ∀ i, (x.1.down.toOrderHom i, x.2.down.toOrderHom i) =
      (y.1.down.toOrderHom i, y.2.down.toOrderHom i)) : x = y :=
  Prod.ext (ULift.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i ↦ congrArg Prod.fst (h i)))))
    (ULift.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i ↦ congrArg Prod.snd (h i)))))

@[reassoc (attr := simp)]
lemma shapeInclusion_comp_projection (n : SimplexCategory) :
    shapeInclusion.{u} n ≫ shapeProjection n = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    prod_ext_stdSimplex fun _ ↦ Shape.π_principal _)

@[reassoc]
lemma shapeProjection_naturality (θ : m ⟶ n) :
    shapeProjection.{u} m ≫ (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) =
      shapeMap θ ≫ shapeProjection n :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    prod_ext_stdSimplex fun _ ↦ (Shape.π_map (θ.toOrderHom.prodMap θ.toOrderHom) (fun x y ↦
      Prod.ext (θ.toOrderHom.monotone.map_inf x.1 y.1) (θ.toOrderHom.monotone.map_inf x.2 y.2))
        _).symm)

/-- The grid of principal upper sets is the nerve of a subset of the lattice of upper sets. -/
noncomputable def principalsIso (n : SimplexCategory) :
    (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ≅
      nerve (principals.{u} (Fin (n.len + 1) × Fin (n.len + 1))) where
  hom := gridMap ⟨fun x ↦ ⟨⟨Shape.principal _ x⟩, x, rfl⟩,
    fun _ _ h ↦ (Shape.principal _).monotone h⟩
  inv := incl _ ≫ shapeProjection n
  hom_inv_id := shapeInclusion_comp_projection n
  inv_hom_id := hom_ext_of_preorder fun x ↦ Subtype.ext (by
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := nerveEquiv.symm.surjective x
    have h := congrArg (fun y ↦ (⟨Shape.principal _ y⟩ :
      ULift.{u} (Shape (Fin (n.len + 1) × Fin (n.len + 1))))) (Shape.π_principal x)
    exact h)

@[reassoc (attr := simp)]
lemma principalsIso_hom_incl (n : SimplexCategory) :
    (principalsIso.{u} n).hom ≫ incl _ = shapeInclusion n := rfl

/-- The restriction of an exact diagram to the upper sets of a smaller grid is exact. -/
lemma isExact_shapeMap_comp (θ : m ⟶ n) {F : nerve (GridShape.{u} n) ⟶ C}
    (hF : IsExact F) : IsExact (shapeMap θ ≫ F) :=
  hF.nerveMap_comp _ (fun _ _ ↦ congrArg ULift.up (Shape.map_inf _ _ _))
    fun _ _ ↦ congrArg ULift.up (Shape.map_sup _ (fun x y ↦ Prod.ext
      (θ.toOrderHom.monotone.map_sup x.1 y.1) (θ.toOrderHom.monotone.map_sup x.2 y.2)) _ _)

/-- The simplicial set of cartesianizations of a grid `τ`: the exact diagrams on the lattice of
upper sets whose values at the principal upper sets are given by `τ`. -/
noncomputable def cartesianizations
    (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C) :
    ((ihom (nerve (GridShape.{u} n))).obj C).Subcomplex :=
  fiber ((pre (shapeInclusion n)).app C) ((ihomObj₀Equiv _ C).symm τ) ⊓
    fullEnhancedSubcategory _ fun F ↦
      IsExact (ihomObj₀Equiv _ C F)

lemma range_le_cartesianizations_iff {Y : SSet.{u}}
    (g : Y ⟶ (ihom (nerve (GridShape.{u} n))).obj C)
    (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C) :
    Subcomplex.range g ≤ cartesianizations τ ↔
      g ≫ (pre (shapeInclusion n)).app C = const ((ihomObj₀Equiv _ C).symm τ) ∧
      ∀ y : Y _⦋0⦌, IsExact
        (ihomObj₀Equiv _ C (g.app _ y)) := by
  rw [cartesianizations, le_inf_iff, range_le_fiber_iff, range_le_fullEnhancedSubcategory_iff]

/-- The cartesianizations of a grid are the extensions by limits from the principal upper sets. -/
lemma cartesianizations_eq_extensionsOf [Quasicategory C]
    (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C) :
    cartesianizations τ = extensionsOf ((principalsIso n).inv ≫ τ) := by
  have h {Y : SSet.{u}} (g : Y ⟶ (ihom (nerve (GridShape.{u} n))).obj C) :
      g ≫ (pre (shapeInclusion n)).app C = const ((ihomObj₀Equiv _ C).symm τ) ↔
        g ≫ (pre (incl (principals (Fin (n.len + 1) × Fin (n.len + 1))))).app C =
          const ((ihomObj₀Equiv _ C).symm ((principalsIso n).inv ≫ τ)) := by
    have : IsIso ((pre (principalsIso.{u} n).hom).app C) :=
      inferInstanceAs (IsIso ((internalHom.map (principalsIso n).hom.op).app C))
    rw [← cancel_mono ((pre (principalsIso n).hom).app C), Category.assoc, ← NatTrans.comp_app,
      ← pre_map, principalsIso_hom_incl, const_comp, pre_app_app_ihomObj₀Equiv_symm,
      Iso.hom_inv_id_assoc]
  refine le_antisymm ?_ ?_
  · have := (range_le_cartesianizations_iff (cartesianizations τ).ι τ).1 (by simp)
    exact (Subfunctor.range_ι _).ge.trans ((range_le_extensionsOf_iff (cartesianizations τ).ι _).2
      ⟨(h _).1 this.1, fun y ↦ (isExact_iff_forall_isExtendedAt _).1 (this.2 y)⟩)
  · have := (range_le_extensionsOf_iff (extensionsOf ((principalsIso n).inv ≫ τ)).ι
      ((principalsIso n).inv ≫ τ)).1 (by simp)
    exact (Subfunctor.range_ι _).ge.trans ((range_le_cartesianizations_iff
      (extensionsOf ((principalsIso n).inv ≫ τ)).ι τ).2
      ⟨(h _).2 this.1, fun y ↦ (isExact_iff_forall_isExtendedAt _).2 (this.2 y)⟩)

/-- **Cartesianizations are unique up to a contractible choice.** Let `(C, E)` be a geometric setup
on a quasicategory. The cartesianizations of a grid whose maps in the first direction lie in `E`
form a contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_cartesianizations [Quasicategory C]
    {E : Set (C _⦋1⦌)} (hE : IsGeometricSetup C E)
    (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C)
    (hτ : ∀ a b : ⦋1⦌ ⟶ n, (square.edgeFst
      ((SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ) 0).edge ∈ E) :
    KanComplex (cartesianizations τ : SSet) ∧
      IsWeaklyContractible (cartesianizations τ : SSet) := by
  rw [cartesianizations_eq_extensionsOf]
  refine kanComplex_and_isWeaklyContractible_extensionsOf _ fun U hU ↦
    exists_isLimit_restrictIci_of_exists_isPullbackSquare _ (fun x y h e q hq ↦ ?_) U hU
  refine hE.exists_isPullbackSquare q (hq ▸ Set.mem_of_eq_of_mem ?_
    (hτ (SimplexCategory.mkOfLe x.1 y.1 h.1) (SimplexCategory.mkOfLe x.2 x.2 le_rfl)))
  rw [square.edgeFst_comp_edge, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine congrArg (τ.app _) ?_
  let r := SSet.stdSimplex.map (SimplexCategory.mkOfLe x.1 y.1 h.1) ⊗ₘ
    SSet.stdSimplex.map (SimplexCategory.mkOfLe x.2 x.2 le_rfl)
  have h₁ := congrArg (fun t ↦ (square.edgeFst t 0).edge) (rect_comp_gridMap
    (⟨fun x ↦ ⟨⟨Shape.principal _ x⟩, x, rfl⟩, fun _ _ h ↦ (Shape.principal _).monotone h⟩ :
      Fin (n.len + 1) × Fin (n.len + 1) →o principals.{u} (Fin (n.len + 1) × Fin (n.len + 1)))
    h.1 (le_refl x.2))
  rw [square.edgeFst_comp_edge, edgeFst_square_zero] at h₁
  have h₂ (e) : (principalsIso.{u} n).inv.app (op ⦋1⦌) ((principalsIso n).hom.app _ e) = e := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]
    rfl
  refine Eq.trans (congrArg ((principalsIso n).inv.app _) ?_) (h₂ (square.edgeFst r 0).edge)
  refine Eq.trans ?_ h₁.symm
  exact edge_eq_of_eq _ _ rfl (congrArg vert (Subtype.ext (congrArg (fun z ↦
    (⟨Shape.principal _ z⟩ : GridShape.{u} n)) (Prod.ext rfl e.symm))))

/-- If all rectangles of a grid are pullback squares, its composite with the projection is an exact
diagram on the lattice of upper sets. -/
theorem isExact_shapeProjection_comp [Quasicategory C]
    (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C)
    (hτ : ∀ a b : ⦋1⦌ ⟶ n, IsPullbackSquare
      ((SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ)) :
    IsExact (L := GridShape.{u} n) (shapeProjection n ≫ τ) := by
  let F : nerve (GridShape.{u} n) ⟶ C := shapeProjection n ≫ τ
  let pr : Fin (n.len + 1) × Fin (n.len + 1) →o GridShape.{u} n :=
    ⟨fun x ↦ ⟨Shape.principal _ x⟩, fun _ _ h ↦ (Shape.principal _).monotone h⟩
  let ρ : GridShape.{u} n →o GridShape.{u} n := ⟨fun U ↦ pr (Shape.π _ U.down),
    fun _ _ h ↦ pr.monotone ((Shape.π _).monotone h)⟩
  have hρ : nerveMap ρ.monotone.functor ≫ F = F := by
    have : nerveMap ρ.monotone.functor = shapeProjection n ≫ shapeInclusion n := rfl
    rw [this, Category.assoc, shapeInclusion_comp_projection_assoc]
  -- The squares spanned by two principal upper sets.
  have h₁ {x y : Fin (n.len + 1) × Fin (n.len + 1)} (h : x ≤ y) : ∀ {d c} (_ : d = x) (_ : c = y)
      (hda : pr d ≤ pr x) (hdb : pr d ≤ pr y) (hac : pr x ≤ pr c) (hbc : pr y ≤ pr c),
      IsPullbackSquare (square hda hdb hac hbc ≫ F) := by
    rintro _ _ rfl rfl _ _ _ _
    exact isPullbackSquare_square_self F (pr.monotone h)
  have h₂ {i i' j j' : Fin (n.len + 1)} (hi : i ≤ i') (hj : j ≤ j') :
      ∀ {d c} (_ : d = (i, j)) (_ : c = (i', j')) (hda : pr d ≤ pr (i', j))
        (hdb : pr d ≤ pr (i, j')) (hac : pr (i', j) ≤ pr c) (hbc : pr (i, j') ≤ pr c),
      IsPullbackSquare (square hda hdb hac hbc ≫ F) := by
    rintro _ _ rfl rfl _ _ _ _
    have := hτ (SimplexCategory.mkOfLe i i' hi) (SimplexCategory.mkOfLe j j' hj)
    rwa [← Category.id_comp τ, ← shapeInclusion_comp_projection, Category.assoc,
      ← Category.assoc, shapeInclusion, rect_comp_gridMap] at this
  have key (x y : Fin (n.len + 1) × Fin (n.len + 1)) {d c} (hd : d = x ⊓ y) (hc : c = x ⊔ y)
      (hda : pr d ≤ pr x) (hdb : pr d ≤ pr y) (hac : pr x ≤ pr c) (hbc : pr y ≤ pr c) :
      IsPullbackSquare (square hda hdb hac hbc ≫ F) := by
    rcases le_total x.1 y.1 with h | h <;> rcases le_total x.2 y.2 with h' | h'
    · have hxy : x ≤ y := ⟨h, h'⟩
      exact h₁ hxy (hd.trans (inf_eq_left.2 hxy)) (hc.trans (sup_eq_right.2 hxy)) _ _ _ _
    · refine (isPullbackSquare_square_comm _ _ _ _ F).2 (h₂ h h' ?_ ?_ _ _ _ _)
      · exact hd.trans (Prod.ext (inf_eq_left.2 h) (inf_eq_right.2 h'))
      · exact hc.trans (Prod.ext (sup_eq_right.2 h) (sup_eq_left.2 h'))
    · refine h₂ h h' ?_ ?_ _ _ _ _
      · exact hd.trans (Prod.ext (inf_eq_right.2 h) (inf_eq_left.2 h'))
      · exact hc.trans (Prod.ext (sup_eq_left.2 h) (sup_eq_right.2 h'))
    · have hxy : y ≤ x := ⟨h, h'⟩
      exact (isPullbackSquare_square_comm _ _ _ _ F).2
        (h₁ hxy (hd.trans (inf_eq_right.2 hxy)) (hc.trans (sup_eq_left.2 hxy)) _ _ _ _)
  intro U V
  change IsPullbackSquare (_ ≫ F)
  rw [← hρ, ← Category.assoc, square_comp_nerveMap]
  exact key _ _ (Shape.π_inf _ _) (Shape.π_sup _ _) _ _ _ _

namespace cartesianizations

/-- Restriction of cartesianizations along a simplex operator. -/
noncomputable def map (θ : m ⟶ n)
    {τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C}
    {τ' : (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶ C}
    (h : (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ τ = τ') :
    (cartesianizations τ : SSet) ⟶ cartesianizations τ' :=
  Subcomplex.lift ((cartesianizations τ).ι ≫ (pre (shapeMap θ)).app C) (by
    obtain ⟨h₁, h₂⟩ := (range_le_cartesianizations_iff (cartesianizations τ).ι τ).1 (by simp)
    refine (range_le_cartesianizations_iff _ _).2 ⟨?_, fun y ↦ ?_⟩
    · have e {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
          (pre g).app C ≫ (pre f).app C = (pre (f ≫ g)).app C := by rw [pre_map]; rfl
      rw [Category.assoc, e, shapeInclusion_naturality, ← e, reassoc_of% h₁, const_comp,
        pre_app_app_ihomObj₀Equiv_symm, h]
    · obtain ⟨F, hF⟩ := (ihomObj₀Equiv _ C).symm.surjective ((cartesianizations τ).ι.app _ y)
      have := h₂ y
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [← hF, Equiv.apply_symm_apply] at this
      rw [← hF, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
      exact isExact_shapeMap_comp θ this)

@[reassoc (attr := simp)]
lemma map_ι (θ : m ⟶ n) {τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C}
    {τ' : (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶ C}
    (h : (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ τ = τ') :
    map θ h ≫ (cartesianizations τ').ι = (cartesianizations τ).ι ≫ (pre (shapeMap θ)).app C :=
  Subcomplex.lift_ι _ _

lemma map_id (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C)
    (h : (SSet.stdSimplex.map (𝟙 n) ⊗ₘ SSet.stdSimplex.map (𝟙 n)) ≫ τ = τ) :
    map (𝟙 n) h = 𝟙 _ := by
  rw [← cancel_mono (Subcomplex.ι _), map_ι]
  simp

lemma map_comp (θ : k ⟶ m) (θ' : m ⟶ n)
    {τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C}
    {τ' : (SSet.stdSimplex.obj m ⊗ SSet.stdSimplex.obj m : SSet.{u}) ⟶ C}
    {τ'' : (SSet.stdSimplex.obj k ⊗ SSet.stdSimplex.obj k : SSet.{u}) ⟶ C}
    (h : (SSet.stdSimplex.map θ' ⊗ₘ SSet.stdSimplex.map θ') ≫ τ = τ')
    (h' : (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ τ' = τ'')
    (h'' : (SSet.stdSimplex.map (θ ≫ θ') ⊗ₘ SSet.stdSimplex.map (θ ≫ θ')) ≫ τ = τ'') :
    map (θ ≫ θ') h'' = map θ' h ≫ map θ h' := by
  rw [← cancel_mono (Subcomplex.ι _), map_ι, Category.assoc, map_ι, map_ι_assoc]
  simp [shapeMap_comp, pre_map]

variable (R : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))

/-- The simplicial sets of cartesianizations of the grids with squares in `R`. -/
noncomputable def functor : (squareNerve R).Elements ⥤ SSet.{u} where
  obj x := cartesianizations x.val.val
  map g := map g.hom.unop (congrArg Subtype.val g.map_val)
  map_id x := map_id x.val.val _
  map_comp g h := map_comp h.hom.unop g.hom.unop (congrArg Subtype.val g.map_val)
    (congrArg Subtype.val h.map_val) _

/-- A grid whose rectangles are pullback squares has a canonical cartesianization, whose value at
an upper set is the value of the grid at the greatest lower bound of the upper set. -/
noncomputable def canonical [Quasicategory C]
    (τ : (SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n : SSet.{u}) ⟶ C)
    (hτ : ∀ a b : ⦋1⦌ ⟶ n, IsPullbackSquare
      ((SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ τ)) :
    (cartesianizations τ : SSet) _⦋0⦌ :=
  ⟨(ihomObj₀Equiv _ C).symm (shapeProjection n ≫ τ), by
    refine ⟨mem_fiber_of_app_eq_map _ _ _ (𝟙 _) ?_,
      (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 ?_⟩
    · rw [pre_app_app_ihomObj₀Equiv_symm, shapeInclusion_comp_projection_assoc]
      simp
    · rw [Equiv.apply_symm_apply]
      exact isExact_shapeProjection_comp τ hτ⟩

end cartesianizations

end TauCeti
