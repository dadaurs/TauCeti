/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Gluing
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CartesianizationPresheaf
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridDiagonal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridExtension
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition

/-!
# Cartesian grids and commuting grids have the same diagrams

Let `C` be a category with pullbacks and let `E₁`, `E₂` be classes of morphisms that contain the
identities, are stable under base change and satisfy the usual cancellation property.
We prove that restriction from marked commuting grids in `C` to cartesian ones induces
equivalences of homotopy categories of diagrams in every quasicategory.

The grids are interpolated through their cartesianizations. On the simultaneous boxes the
interpolation of an arbitrary marked grid is monic and that of a monic grid is cartesian, so
the comparison is made in two steps through the monic grids.

## Main declarations

* `TauCeti.cartesianNerveToCommutingGridNerve_isEquivalence_hoFunctor`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

public section

open CategoryTheory Cartesianization Cartesianization.Shape MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Simplicial Opposite SSet Limits

universe u v w

namespace TauCeti

noncomputable section

namespace GridParameters

/-- The parameter spaces over the simplex category. -/
@[expose]
def spaceFunctor : SimplexCategory ⥤ SSet.{w} where
  obj n := space (Fin (n.len + 1))
  map d := spaceMap d.toOrderHom
  map_id _ := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    apply ConcreteCategory.hom_ext
    intro z
    refine congrArg ULift.up ?_
    change GridParameters.mk _ _ ((Shape.map OrderHom.id).comp _) = _
    rw [Shape.map_id]
    rfl
  map_comp f g := by
    refine NatTrans.ext (funext fun _ ↦ ?_)
    apply ConcreteCategory.hom_ext
    intro z
    refine congrArg ULift.up ?_
    change GridParameters.mk _ _ ((Shape.map ((g.toOrderHom.prodMap g.toOrderHom).comp
      (f.toOrderHom.prodMap f.toOrderHom))).comp _) = _
    rw [Shape.map_comp]
    rfl

/-- The simultaneous boxes over the simplex category. -/
@[expose]
def boxFunctor : SimplexCategory ⥤ SSet.{w} where
  obj n := (box (Fin (n.len + 1)) : SSet)
  map d := boxMap d.toOrderHom
  map_id n := (cancel_mono (box (Fin (n.len + 1))).ι).mp
    ((congrArg ((box _).ι ≫ ·) (spaceFunctor.map_id n)).trans rfl)
  map_comp {_ _ n} f g := (cancel_mono (box (Fin (n.len + 1))).ι).mp
    ((congrArg ((box _).ι ≫ ·) (spaceFunctor.map_comp f g)).trans rfl)

/-- Inclusion of the boxes. -/
@[expose]
def boxInclusion : boxFunctor.{w} ⟶ spaceFunctor where
  app n := (box (Fin (n.len + 1))).ι
  naturality _ _ _ := rfl

variable {P : Type} [LinearOrder P] [OrderTop P] {n : ℕ}

lemma marked_spaceMap {R : Type} [LinearOrder R] [OrderTop R] (d : P →o R)
    (z : (space.{w} P) _⦋1⦌) (hz : z ∈ marked P) : (spaceMap d).app _ z ∈ marked R :=
  congrArg (Shape.map (d.prodMap d)) hz

variable [OrderBot P] [Finite P]

/-- When the diagonal is constant, so is the interpolated grid, whatever the cutoffs. -/
lemma grid_eq_of_marked {y z : GridParameters P 1} (hy : y.x 0 = y.x 1) (hz : z.x 0 = z.x 1)
    (h : y.x 0 = z.x 0) : y.grid = z.grid := by
  have hy (i : Fin 2) : y.x i = z.x 0 := by
    fin_cases i
    · exact h
    · exact hy.symm.trans h
  have hz (i : Fin 2) : z.x i = z.x 0 := by
    fin_cases i
    · rfl
    · exact hz.symm
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  change interpolate _ _ (y.x a.1) (y.x a.2) = interpolate _ _ (z.x a.1) (z.x a.2)
  rw [hy a.1, hy a.2, hz a.1, hz a.2, interpolate_self, interpolate_self]

/-- When the diagonal is constant, so are the projected coordinates. -/
lemma axes_eq_of_marked {y z : GridParameters P 1} (hy : y.x 0 = y.x 1) (hz : z.x 0 = z.x 1)
    (h : y.x 0 = z.x 0) : y.axes = z.axes := by
  rw [← grid_projection, ← grid_projection, grid_eq_of_marked hy hz h]

omit [OrderTop P] [OrderBot P] [Finite P] in
private lemma axes_ext {F G : Fin (n + 1) × Fin (n + 1) ⥤ P × P} (h : ∀ a, F.obj a = G.obj a) :
    F = G :=
  CategoryTheory.Functor.ext h
    (fun _ _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

omit [OrderBot P] in
/-- The projected coordinates commute with a change of the indexing chain. -/
lemma axes_map {R : Type} [LinearOrder R] [OrderTop R] [OrderBot R] [Finite R] (d : P →o R)
    (z : GridParameters P n) :
    (z.map d).axes = z.axes ⋙ d.monotone.functor.prod d.monotone.functor := by
  have h (x : Shape (P × P)) : π _ (Shape.map (d.prodMap d) x) = d.prodMap d (π _ x) :=
    π_map (d.prodMap d)
      (fun a b ↦ Prod.ext (d.monotone.map_inf a.1 b.1) (d.monotone.map_inf a.2 b.2)) x
  refine axes_ext fun a ↦ ?_
  change ((π _ (Shape.map (d.prodMap d) (z.x a.1))).1,
    (π _ (Shape.map (d.prodMap d) (z.x a.2))).2) = _
  rw [h, h]
  rfl

omit [OrderBot P] in
/-- On the diagonal the projected coordinates are the given ones. -/
lemma axes_diag (d : Fin (n + 1) →o P) :
    (diag d).axes = d.monotone.functor.prod d.monotone.functor := by
  refine axes_ext fun a ↦ ?_
  change ((π _ (principal _ (d a.1, d a.1))).1, (π _ (principal _ (d a.2, d a.2))).2) = _
  rw [π_principal, π_principal]
  rfl

end GridParameters

open GridParameters

/-- An edge of a product with a Kan complex goes to an equivalence if the first coordinate can be
replaced by a degenerate edge. -/
private lemma isEquivalence_app_of_kanComplex {N S T : SSet.{u}} [KanComplex N] (h : S ⊗ N ⟶ T)
    (w : S _⦋1⦌) (x : S _⦋0⦌) (r : N _⦋1⦌) (e : h.app _ (S.σ 0 x, r) = h.app _ (w, r)) :
    (Edge.mk' (h.app _ (w, r))).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
    ((Edge.isEquivalence_of_kanComplex (Edge.mk' r)).map (lift (const x) (𝟙 N) ≫ h))
  rw [Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, NatTrans.comp_app_apply,
    lift_const_id_app_one, Edge.id_edge]
  exact e

/-- Exchange the choices and the parameters in a dinaturality square. -/
private lemma braiding_exchange {N N' S S' T : SSet.{u}} (b : S' ⟶ S) (a : N ⟶ N')
    {i : N ⊗ S ⟶ T} {i' : N' ⊗ S' ⟶ T} (e : a ▷ S' ≫ i' = N ◁ b ≫ i) :
    b ▷ N ≫ (β_ S N).hom ≫ i = S' ◁ a ≫ (β_ S' N').hom ≫ i' := by
  rw [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc, e]

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
    [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
    (h₁ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z : C⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))

/-- Interpolation of marked commuting grids, monic over the boxes. -/
def commutingGridInterpolation : Interpolation (monicGridNerveToCommutingGridNerve C E₁ E₂) where
  M := commutingGridNerve.kart E₁ E₂
  S := (Functor.Elements.π _).leftOp ⋙ spaceFunctor
  X := (Functor.Elements.π _).leftOp ⋙ boxFunctor
  ι := Functor.whiskerLeft _ boxInclusion
  W _ := marked _
  map_mem _ _ g := marked_spaceMap _
  φ x := (β_ _ _).hom ≫ x.val.property.interpolateBox h₁ h₂
  φ_naturality x y g := braiding_exchange _ _
    (interpolateBox_naturality g.hom.unop.toOrderHom (congrArg Subtype.val g.map_val)
      h₁ h₂ x.val.property y.val.property)
  φ_mem x w hw r := isEquivalence_app_of_kanComplex _ w ((box _ : SSet).δ 1 w) r
    (Subtype.ext (congrArg (familyGrid r) (grid_eq_of_marked rfl hw rfl)))
  ψ x := (β_ _ _).hom ≫ x.val.property.interpolate h₁ h₂
  ψ_naturality x y g := braiding_exchange _ _
    (interpolate_naturality g.hom.unop.toOrderHom (congrArg Subtype.val g.map_val)
      h₁ h₂ x.val.property y.val.property)
  ψ_mem x w hw r := isEquivalence_app_of_kanComplex _ w ((space _).δ 1 w) r
    (Subtype.ext (congrArg (familyGrid r) (grid_eq_of_marked rfl hw rfl)))
  φ_comp x := rfl
  d x := diagonal _
  d_naturality x y g := diagonal_naturality _
  d_mem x y := rfl
  d_ψ x := by
    refine (BraidedCategory.braiding_naturality_left_assoc _ _ _).trans ?_
    refine (congrArg ((β_ _ _).hom ≫ ·) (interpolate_diagonal h₁ h₂ x.val)).trans ?_
    exact braiding_hom_snd_assoc _ _ _

private instance (x : (monicGridNerve C E₁ E₂).Elements) :
    KanComplex (((monicGridNerveToCommutingGridNerve C E₁ E₂).mapElements ⋙
      commutingGridNerve.kart E₁ E₂).obj x) :=
  inferInstanceAs (KanComplex ((commutingGridNerve.kart E₁ E₂).obj _))

/-- Interpolation of monic grids, cartesian over the boxes. -/
def monicGridInterpolation : Interpolation (cartesianNerveToMonicGridNerve C E₁ E₂) where
  M := (monicGridNerveToCommutingGridNerve C E₁ E₂).mapElements ⋙ commutingGridNerve.kart E₁ E₂
  S := (Functor.Elements.π _).leftOp ⋙ spaceFunctor
  X := (Functor.Elements.π _).leftOp ⋙ boxFunctor
  ι := Functor.whiskerLeft _ boxInclusion
  W _ := marked _
  map_mem _ _ g := marked_spaceMap _
  φ x := (β_ _ _).hom ≫ x.val.property.interpolateBox h₁ h₂
  φ_naturality x y g := braiding_exchange _ _
    (monic_interpolateBox_naturality g.hom.unop.toOrderHom (congrArg Subtype.val g.map_val)
      h₁ h₂ x.val.property y.val.property)
  φ_mem x w hw r := isEquivalence_app_of_kanComplex _ w ((box _ : SSet).δ 1 w) r
    (Subtype.ext (congrArg (familyGrid r) (grid_eq_of_marked rfl hw rfl)))
  ψ x := (β_ _ _).hom ≫ x.val.property.interpolate h₁ h₂
  ψ_naturality x y g := braiding_exchange _ _
    (monic_interpolate_naturality g.hom.unop.toOrderHom (congrArg Subtype.val g.map_val)
      h₁ h₂ x.val.property y.val.property)
  ψ_mem x w hw r := isEquivalence_app_of_kanComplex _ w ((space _).δ 1 w) r
    (Subtype.ext (congrArg (familyGrid r) (grid_eq_of_marked rfl hw rfl)))
  φ_comp x := rfl
  d x := diagonal _
  d_naturality x y g := diagonal_naturality _
  d_mem x y := rfl
  d_ψ x := by
    refine (cancel_mono (monicGridNerveToCommutingGridNerve C E₁ E₂)).mp ?_
    refine ((commutingGridInterpolation h₁ h₂).d_ψ
      ((monicGridNerveToCommutingGridNerve C E₁ E₂).mapElements.obj x)).trans ?_
    exact congrArg (fst _ _ ≫ ·) (yonedaEquiv_symm_comp _ _).symm

lemma commutingGridInterpolation_hasExtensions :
    (commutingGridInterpolation (C := C) h₁ h₂).HasExtensions :=
  fun _ Q _ ↦ rlp_monomorphisms_pre_box _ Q

lemma monicGridInterpolation_hasExtensions :
    (monicGridInterpolation (C := C) h₁ h₂).HasExtensions :=
  fun _ Q _ ↦ rlp_monomorphisms_pre_box _ Q

section Projection

omit [E₁.ContainsIdentities] [E₂.ContainsIdentities]
  [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]

private lemma projectedGrid_naturality {y z : (cartesianNerve C E₁ E₂).Elements} (g : y ⟶ z) :
    spaceMap g.hom.unop.toOrderHom ≫ projectedGrid y.val.property =
      projectedGrid z.val.property := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro a
  refine Subtype.ext ?_
  change (a.down.map g.hom.unop.toOrderHom).axes ⋙ y.val.val = a.down.axes ⋙ z.val.val
  rw [axes_map]
  exact congrArg (a.down.axes ⋙ ·) (congrArg Subtype.val g.map_val)

private lemma isEquivalence_projectedGrid {P : Type} [LinearOrder P] [OrderTop P] [OrderBot P]
    [Finite P] {F : P × P ⥤ C} (hF : IsCartesianGrid E₁ E₂ F) (w : (space P) _⦋1⦌)
    (hw : w ∈ marked P) : (Edge.mk' ((projectedGrid hF).app _ w)).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp
    (Edge.isEquivalence_id ((projectedGrid hF).app _ ((space P).δ 1 w)))
  rw [Edge.id_edge, Edge.mk'_edge]
  refine Subtype.ext ?_
  change ((space P).σ 0 ((space P).δ 1 w)).down.axes ⋙ F = w.down.axes ⋙ F
  rw [axes_eq_of_marked (y := ((space P).σ 0 ((space P).δ 1 w)).down) rfl hw rfl]

private lemma diagonal_projectedGrid (y : (cartesianNerve C E₁ E₂).Elements) :
    diagonal y.obj.unop.len ≫ projectedGrid y.val.property = yonedaEquiv.symm y.val := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  apply ConcreteCategory.hom_ext
  intro a
  exact Subtype.ext (congrArg (· ⋙ y.val.val) (axes_diag a.down.toOrderHom))

end Projection

include h₁ h₂

/-- Restriction from monic grids to cartesian grids induces equivalences of homotopy
categories of diagrams. -/
theorem cartesianNerveToMonicGridNerve_isEquivalence_hoFunctor [HasPullbacks C]
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (hoFunctor.map ((MonoidalClosed.pre
      (cartesianNerveToMonicGridNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  refine isEquivalence_hoFunctor_map_pre_of_exists_extension _ (fun T _ v ↦ ?_) Q
  have := (monicGridInterpolation (C := C) h₁ h₂).exists_extension
    (monicGridInterpolation_hasExtensions h₁ h₂)
    (fun _ ↦ commutingGridNerve.isWeaklyContractible_kart_obj E₁ E₂ _)
    (𝟙 (cartesianNerve C E₁ E₂)) (commutingGridNerve.kartSection E₁ E₂)
    (fun y ↦ projectedGrid y.val.property) (fun _ _ g ↦ projectedGrid_naturality g)
    (fun y w hw ↦ isEquivalence_projectedGrid _ w hw) (fun y ↦ by
      refine NatTrans.ext (funext fun _ ↦ ?_)
      apply ConcreteCategory.hom_ext
      intro a
      exact Subtype.ext (familyGrid_canonical ((isExact_gridProjection_iff _).mpr
        fun _ _ _ _ hi hj ↦ y.val.property.isPullback hi hj) a.1.val.down))
    (fun y ↦ (diagonal_projectedGrid y).trans (Category.comp_id _).symm) T v
  simpa only [Category.id_comp] using this

/-- Restriction from commuting grids to cartesian grids induces equivalences of homotopy
categories of diagrams. -/
theorem cartesianNerveToCommutingGridNerve_isEquivalence_hoFunctor [HasPullbacks C]
    (Q : SSet.{max u v}) [Q.Quasicategory] :
    (hoFunctor.map ((MonoidalClosed.pre
      (cartesianNerveToCommutingGridNerve C E₁ E₂)).app Q)).toFunctor.IsEquivalence := by
  rw [← cartesianNerveToMonicGridNerve_comp_monicGridNerveToCommutingGridNerve]
  refine (isEquivalence_hoFunctor_map_pre_comp_iff _ _ Q
    (cartesianNerveToMonicGridNerve_isEquivalence_hoFunctor h₁ h₂ Q)).mpr ?_
  refine isEquivalence_hoFunctor_map_pre_of_exists_extension _ (fun T _ v ↦ ?_) Q
  obtain ⟨l, ⟨i⟩, hl⟩ := (commutingGridInterpolation (C := C) h₁ h₂).exists_extension
    (commutingGridInterpolation_hasExtensions h₁ h₂)
    (commutingGridNerve.isWeaklyContractible_kart_obj E₁ E₂)
    (cartesianNerveToMonicGridNerve C E₁ E₂) (commutingGridNerve.kartSection E₁ E₂)
    (fun y ↦ projectedGrid y.val.property ≫ cartesianNerveToMonicGridNerve C E₁ E₂)
    (fun _ _ g ↦ (Category.assoc _ _ _).symm.trans (projectedGrid_naturality g =≫ _))
    (fun y w hw ↦ (isEquivalence_projectedGrid.{u, v} y.val.property w hw).mk'_app
      (cartesianNerveToMonicGridNerve C E₁ E₂)) (fun y ↦ by
      refine NatTrans.ext (funext fun _ ↦ ?_)
      apply ConcreteCategory.hom_ext
      intro a
      exact Subtype.ext (familyGrid_canonical ((isExact_gridProjection_iff _).mpr
        fun _ _ _ _ hi hj ↦ y.val.property.isPullback hi hj) a.1.val.down))
    (fun y ↦ (Category.assoc _ _ _).symm.trans (diagonal_projectedGrid y =≫ _)) T v
  refine ⟨l, ?_, hl⟩
  -- equivalences of diagrams on the monic grids are detected on the cartesian grids
  have := cartesianNerveToMonicGridNerve_isEquivalence_hoFunctor (C := C) h₁ h₂ T
  refine ⟨(hoFunctor.map ((MonoidalClosed.pre
    (cartesianNerveToMonicGridNerve C E₁ E₂)).app T)).toFunctor.preimageIso ?_⟩
  exact eqToIso (congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm _ _)) ≪≫ i ≪≫
    (eqToIso (congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm _ _))).symm

end

end TauCeti
