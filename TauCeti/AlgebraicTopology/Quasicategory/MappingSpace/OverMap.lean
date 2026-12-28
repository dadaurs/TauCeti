/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverEdge
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Product
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardComposition
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Maps between fibrations on mapping spaces

Let `F i : X ⟶ Y i` be a family of maps over `S` between inner fibrations, and `h : x ⟶ x'` a
coCartesian edge of `X` which each `F i` sends to a coCartesian edge. Precomposition with `h`
identifies the maps from `x'` to `y` with the maps from `x` to `y` over the corresponding edges of
`S`, and it is compatible with `F i`. Hence the maps
`Hom_X(x, y) ⟶ Hom_{Y i}(F i x, F i y)` are jointly a weak homotopy equivalence as soon as this
holds for `x'` in place of `x`
(`SSet.mappingSpaceOver.isWeakHomotopyEquivalence_piLift_map_of_isCoCartesian`).

If `S` is a standard simplex, then there is at most one edge between two vertices of `S`, and the
result holds for the mapping spaces of the quasicategories `X` and `Y i`
(`SSet.isWeakHomotopyEquivalence_piLift_mappingSpace_map_of_isCoCartesian`).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.4.2 and 2.4.4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite
  Simplicial MorphismProperty

universe v u

namespace SSet

variable {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- The map `Hom_X(x, y)_σ ⟶ Hom_Y(F x, F y)_σ` induced by a map `F` over `S`. -/
noncomputable def mappingSpaceOver.map (F : X ⟶ Y) (hF : F ≫ q = p) (σ : Δ[1] ⟶ S)
    (x y : X _⦋0⦌) : (mappingSpaceOver p σ x y : SSet.{u}) ⟶
      (mappingSpaceOver q σ (F.app _ x) (F.app _ y) : SSet.{u}) :=
  mappingSpaceOver.lift (mappingSpaceOver.family (𝟙 _) ≫ F)
    (by rw [reassoc_of% (mappingSpaceOver.family_spec (𝟙 _)).1.1, const_comp])
    (by rw [reassoc_of% (mappingSpaceOver.family_spec (𝟙 _)).1.2, const_comp])
    (by rw [Category.assoc, hF, (mappingSpaceOver.family_spec _).2])

lemma mappingSpaceOver.family_comp_map (F : X ⟶ Y) (hF : F ≫ q = p) {σ : Δ[1] ⟶ S}
    {x y : X _⦋0⦌} {Z : SSet.{u}} (φ : Z ⟶ (mappingSpaceOver p σ x y : SSet.{u})) :
    mappingSpaceOver.family (φ ≫ mappingSpaceOver.map F hF σ x y) =
      mappingSpaceOver.family φ ≫ F := by
  rw [mappingSpaceOver.family_comp, map, mappingSpaceOver.family_lift, ← Category.assoc,
    ← mappingSpaceOver.family_comp, Category.comp_id]

/-- The map `Tri(h, y)_τ ⟶ Tri(F h, F y)_τ` induced by a map `F` over `S`. -/
noncomputable def triangleSpaceOver.map (F : X ⟶ Y) (hF : F ≫ q = p) (τ : Δ[2] ⟶ S)
    (h : Δ[1] ⟶ X) (y : X _⦋0⦌) : (triangleSpaceOver p τ h y : SSet.{u}) ⟶
      (triangleSpaceOver q τ (h ≫ F) (F.app _ y) : SSet.{u}) :=
  triangleSpaceOver.lift (triangleSpaceOver.family (𝟙 _) ≫ F)
    (by rw [reassoc_of% (triangleSpaceOver.family_spec (𝟙 _)).1.1])
    (by rw [reassoc_of% (triangleSpaceOver.family_spec (𝟙 _)).1.2, const_comp])
    (by rw [Category.assoc, hF, (triangleSpaceOver.family_spec _).2])

lemma triangleSpaceOver.family_comp_map (F : X ⟶ Y) (hF : F ≫ q = p) {τ : Δ[2] ⟶ S}
    {h : Δ[1] ⟶ X} {y : X _⦋0⦌} {Z : SSet.{u}}
    (φ : Z ⟶ (triangleSpaceOver p τ h y : SSet.{u})) :
    triangleSpaceOver.family (φ ≫ triangleSpaceOver.map F hF τ h y) =
      triangleSpaceOver.family φ ≫ F := by
  rw [triangleSpaceOver.family_comp, map, triangleSpaceOver.family_lift, ← Category.assoc,
    ← triangleSpaceOver.family_comp, Category.comp_id]

/-- **Precomposition with a coCartesian edge and maps between fibrations.** Let `F i : X ⟶ Y i` be
maps over `S`, and `h : x ⟶ x'` a coCartesian edge which each `F i` preserves. If the maps
`Hom_X(x', y) ⟶ Hom_{Y i}(F i x', F i y)` over an edge of `S` are jointly a weak homotopy
equivalence, then so are the maps `Hom_X(x, y) ⟶ Hom_{Y i}(F i x, F i y)` over the composite. -/
theorem mappingSpaceOver.isWeakHomotopyEquivalence_piLift_map_of_isCoCartesian [InnerFibration p]
    {ι : Type v} [Finite ι] {Y : ι → SSet.{u}} {q : ∀ i, Y i ⟶ S} [∀ i, InnerFibration (q i)]
    (F : ∀ i, X ⟶ Y i) (hF : ∀ i, F i ≫ q i = p) {x x' y : X _⦋0⦌} {h : Δ[1] ⟶ X}
    (hx : stdSimplex.δ 1 ≫ h = const x) (hx' : stdSimplex.δ 0 ≫ h = const x')
    (hc : (Edge.mk' (yonedaEquiv h)).IsCoCartesian p)
    (hc' : ∀ i, (Edge.mk' (yonedaEquiv (h ≫ F i))).IsCoCartesian (q i)) (τ : Δ[2] ⟶ S)
    (hτ : h ≫ p = stdSimplex.δ 2 ≫ τ)
    (H : IsWeakHomotopyEquivalence
      (Pi.lift fun i ↦ mappingSpaceOver.map (F i) (hF i) (stdSimplex.δ 0 ≫ τ) x' y)) :
    IsWeakHomotopyEquivalence
      (Pi.lift fun i ↦ mappingSpaceOver.map (F i) (hF i) (stdSimplex.δ 1 ≫ τ) x y) := by
  have hτ' (i : ι) : (h ≫ F i) ≫ q i = stdSimplex.δ 2 ≫ τ := by
    rw [Category.assoc, hF, hτ]
  have hy (i : ι) : stdSimplex.δ 1 ≫ h ≫ F i = const ((F i).app _ x) := by
    rw [reassoc_of% hx, const_comp]
  have hy' (i : ι) : stdSimplex.δ 0 ≫ h ≫ F i = const ((F i).app _ x') := by
    rw [reassoc_of% hx', const_comp]
  let e := triangleSpaceOver.edge₁₂ p τ h y rfl hx'
  let e' (i : ι) := triangleSpaceOver.edge₁₂ (q i) τ (h ≫ F i) ((F i).app _ y) rfl (hy' i)
  let d := triangleSpaceOver.edge₀₂ p τ h y rfl hx
  let d' (i : ι) := triangleSpaceOver.edge₀₂ (q i) τ (h ≫ F i) ((F i).app _ y) rfl (hy i)
  have : IsWeakHomotopyEquivalence e :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (triangleSpaceOver.rlp_edge₁₂ rfl hx' hτ)
  have : IsWeakHomotopyEquivalence d :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (triangleSpaceOver.rlp_edge₀₂ rfl hx hτ hc)
  have he (i : ι) : triangleSpaceOver.map (F i) (hF i) τ h y ≫ e' i =
      e ≫ mappingSpaceOver.map (F i) (hF i) (stdSimplex.δ 0 ≫ τ) x' y := by
    refine mappingSpaceOver.hom_ext ?_
    rw [mappingSpaceOver.family_comp_map, triangleSpaceOver.family_comp_edge₁₂,
      ← Category.id_comp (triangleSpaceOver.map _ _ _ _ _), triangleSpaceOver.family_comp_map,
      ← Category.id_comp e, triangleSpaceOver.family_comp_edge₁₂, Category.assoc]
  have hd (i : ι) : triangleSpaceOver.map (F i) (hF i) τ h y ≫ d' i =
      d ≫ mappingSpaceOver.map (F i) (hF i) (stdSimplex.δ 1 ≫ τ) x y := by
    refine mappingSpaceOver.hom_ext ?_
    rw [mappingSpaceOver.family_comp_map, triangleSpaceOver.family_comp_edge₀₂,
      ← Category.id_comp (triangleSpaceOver.map _ _ _ _ _), triangleSpaceOver.family_comp_map,
      ← Category.id_comp d, triangleSpaceOver.family_comp_edge₀₂, Category.assoc]
  rw [← isWeakHomotopyEquivalence_piLift_precomp_iff d]
  simp_rw [← hd]
  rw [isWeakHomotopyEquivalence_piLift_comp_iff
    (isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms fun i ↦
      triangleSpaceOver.rlp_edge₀₂ rfl (hy i) (hτ' i) (hc' i)),
    ← isWeakHomotopyEquivalence_piLift_comp_iff
      (isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms fun i ↦
        triangleSpaceOver.rlp_edge₁₂ rfl (hy' i) (hτ' i))]
  simp_rw [e'] at he
  simp_rw [he]
  exact (isWeakHomotopyEquivalence_piLift_precomp_iff e _).2 H

section stdSimplex

variable {n : ℕ} {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]}

/-- Over a standard simplex, every map lies over the only edge between the images of its source and
target. -/
lemma mappingSpaceOver_eq_mappingSpace {x y : X _⦋0⦌} {σ : Δ[1] ⟶ Δ[n]}
    (hσ₀ : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = p.app _ x)
    (hσ₁ : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = p.app _ y) :
    mappingSpaceOver p σ x y = X.mappingSpace x y := by
  refine le_antisymm (mappingSpaceOver_le _ _ _ _) ?_
  refine (Subfunctor.range_ι (X.mappingSpace x y)).ge.trans
    ((range_le_mappingSpaceOver_iff _).2 ⟨⟨by simp, by simp⟩,
      stdSimplex.hom_ext_of_app_zero fun ⟨a, z⟩ ↦ ?_⟩)
  let w : (Δ[0] ⊗ (X.mappingSpace x y : SSet.{u}) : SSet.{u}) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, z)
  have hδ (i : Fin 2) : (stdSimplex.δ i ▷ (X.mappingSpace x y : SSet.{u})).app _ w =
      (stdSimplex.obj₀Equiv.symm (i.succAbove 0), z) := by
    refine Prod.ext ?_ rfl
    fin_cases i <;> rfl
  have h₁ : (uncurry (X.mappingSpace x y).ι).app _ (stdSimplex.obj₀Equiv.symm 0, z) = x := by
    rw [← show _ = (stdSimplex.obj₀Equiv.symm 0, z) from hδ 1]
    refine (congrArg (fun f ↦ f.app _ w)
      (mappingSpace.whiskerRight_δ_one_uncurry_ι x y)).trans ?_
    simp
  have h₀ : (uncurry (X.mappingSpace x y).ι).app _ (stdSimplex.obj₀Equiv.symm 1, z) = y := by
    rw [← show _ = (stdSimplex.obj₀Equiv.symm 1, z) from hδ 0]
    refine (congrArg (fun f ↦ f.app _ w)
      (mappingSpace.whiskerRight_δ_zero_uncurry_ι x y)).trans ?_
    simp
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases a
  · exact (congrArg (p.app _) h₁).trans hσ₀.symm
  · exact (congrArg (p.app _) h₀).trans hσ₁.symm

/-- Over a standard simplex, the inclusion `κ : A ⟶ X` of a fibre is an isomorphism on mapping
spaces. Here the fibre is given by its universal property. -/
lemma mappingSpace.isIso_map_of_forall_exists_comp_eq {A : SSet.{u}} (κ : A ⟶ X) [Mono κ]
    {j : (Δ[n] : SSet.{u}) _⦋0⦌} (hκ : κ ≫ p = const j)
    (h : ∀ {W : SSet.{u}} (g : W ⟶ X), g ≫ p = const j → ∃ g' : W ⟶ A, g' ≫ κ = g)
    (a b : A _⦋0⦌) : IsIso (mappingSpace.map a b κ) := by
  have hj (a : A _⦋0⦌) : (const j : Δ[1] ⟶ Δ[n]).app _ (stdSimplex.obj₀Equiv.symm 0) =
      p.app _ (κ.app _ a) := by
    rw [← NatTrans.comp_app_apply, hκ, const_app, const_app]
    simp [SimplexCategory.const_eq_id]
  have hj' (a : A _⦋0⦌) : (const j : Δ[1] ⟶ Δ[n]).app _ (stdSimplex.obj₀Equiv.symm 1) =
      p.app _ (κ.app _ a) := by
    rw [← NatTrans.comp_app_apply, hκ, const_app, const_app]
    simp [SimplexCategory.const_eq_id]
  have he := mappingSpaceOver_eq_mappingSpace (p := p) (hj a) (hj' b)
  have hι : uncurry (X.mappingSpace (κ.app _ a) (κ.app _ b)).ι ≫ p = const j := by
    have := ((range_le_mappingSpaceOver_iff (p := p) _).1
      ((Subfunctor.range_ι (X.mappingSpace (κ.app _ a) (κ.app _ b))).le.trans he.ge)).2
    rw [this, comp_const]
  obtain ⟨g, hg⟩ := h _ hι
  let r : (X.mappingSpace (κ.app _ a) (κ.app _ b) : SSet.{u}) ⟶ (A.mappingSpace a b : SSet.{u}) :=
    Subcomplex.lift (curry g) ((range_le_mappingSpace_iff _).2 (by
      rw [uncurry_curry, ← cancel_mono κ, ← cancel_mono κ, Category.assoc, Category.assoc, hg,
        const_comp, const_comp]
      exact ⟨whiskerRight_δ_one_uncurry_ι _ _, whiskerRight_δ_zero_uncurry_ι _ _⟩))
  have hr : r ≫ mappingSpace.map a b κ = 𝟙 _ := by
    rw [← cancel_mono (X.mappingSpace _ _).ι]
    refine uncurry_injective ?_
    rw [uncurry_comp_map_ι, Subcomplex.lift_ι, uncurry_curry, hg, Category.id_comp]
  refine ⟨r, ?_, hr⟩
  rw [← cancel_mono (A.mappingSpace a b).ι]
  refine uncurry_injective ?_
  rw [← cancel_mono κ, ← uncurry_comp_map_ι, ← uncurry_comp_map_ι]
  simp only [Category.assoc, reassoc_of% hr, Category.id_comp]

/-- Over a standard simplex, a family of maps is jointly a weak homotopy equivalence on the mapping
spaces over the edge between two vertices if and only if it is so on the mapping spaces. -/
private lemma isWeakHomotopyEquivalence_piLift_map_iff {ι : Type v} {Y : ι → SSet.{u}}
    {q : ∀ i, Y i ⟶ Δ[n]} [HasProductsOfShape ι SSet.{u}] (F : ∀ i, X ⟶ Y i)
    (hF : ∀ i, F i ≫ q i = p) {x y : X _⦋0⦌} {σ : Δ[1] ⟶ Δ[n]}
    (hσ₀ : σ.app _ (stdSimplex.obj₀Equiv.symm 0) = p.app _ x)
    (hσ₁ : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = p.app _ y) :
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpaceOver.map (F i) (hF i) σ x y) ↔
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x y (F i)) := by
  have h := mappingSpaceOver_eq_mappingSpace hσ₀ hσ₁
  have h' (i : ι) : mappingSpaceOver (q i) σ ((F i).app _ x) ((F i).app _ y) =
      (Y i).mappingSpace _ _ :=
    mappingSpaceOver_eq_mappingSpace
      (hσ₀.trans (by rw [← NatTrans.comp_app_apply, hF])) (hσ₁.trans (by
        rw [← NatTrans.comp_app_apply, hF]))
  have hc (i : ι) : mappingSpaceOver.map (F i) (hF i) σ x y ≫ (Subcomplex.eqToIso (h' i)).hom =
      (Subcomplex.eqToIso h).hom ≫ mappingSpace.map x y (F i) := by
    rw [← cancel_mono ((Y i).mappingSpace _ _).ι]
    simp only [Category.assoc, mappingSpace.map_ι, Subcomplex.eqToIso_hom,
      Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι_assoc]
    refine uncurry_injective ?_
    rw [uncurry_natural_right]
    simpa only [mappingSpaceOver.family_eq, Category.id_comp] using
      mappingSpaceOver.family_comp_map (F i) (hF i) (σ := σ) (x := x) (y := y) (𝟙 _)
  rw [← isWeakHomotopyEquivalence_piLift_comp_iff
    (f := fun i ↦ (Subcomplex.eqToIso (h' i)).hom) inferInstance]
  simp_rw [hc]
  exact isWeakHomotopyEquivalence_piLift_precomp_iff _ _

/-- **Joint full faithfulness and coCartesian edges.** Let `F i : X ⟶ Y i` be maps over a standard
simplex, and `c : x ⟶ x'` a coCartesian edge which each `F i` preserves. If there is an edge from
`p x'` to `p y` and the maps `Hom_X(x', y) ⟶ Hom_{Y i}(F i x', F i y)` are jointly a weak homotopy
equivalence, then so are the maps `Hom_X(x, y) ⟶ Hom_{Y i}(F i x, F i y)`. -/
theorem isWeakHomotopyEquivalence_piLift_mappingSpace_map_of_isCoCartesian [InnerFibration p]
    {ι : Type v} [Finite ι] {Y : ι → SSet.{u}} {q : ∀ i, Y i ⟶ Δ[n]} [∀ i, InnerFibration (q i)]
    (F : ∀ i, X ⟶ Y i) (hF : ∀ i, F i ≫ q i = p) {x x' y : X _⦋0⦌} (c : Edge x x')
    (hc : c.IsCoCartesian p) (hc' : ∀ i, (c.map (F i)).IsCoCartesian (q i))
    (e : Edge (p.app _ x') (p.app _ y))
    (H : IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x' y (F i))) :
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x y (F i)) := by
  obtain ⟨e', ⟨t⟩⟩ := (c.map p).exists_compStruct e
  have h₀ : stdSimplex.δ 0 ≫ yonedaEquiv.symm t.simplex = yonedaEquiv.symm e.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
  have h₁ : stdSimplex.δ 1 ≫ yonedaEquiv.symm t.simplex = yonedaEquiv.symm e'.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have h₂ : stdSimplex.δ 2 ≫ yonedaEquiv.symm t.simplex = yonedaEquiv.symm (c.map p).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
  rw [← isWeakHomotopyEquivalence_piLift_map_iff F hF
    (σ := stdSimplex.δ 0 ≫ yonedaEquiv.symm t.simplex)
    (h₀ ▸ e.yonedaEquiv_symm_edge_app_zero) (h₀ ▸ e.yonedaEquiv_symm_edge_app_one)] at H
  rw [← isWeakHomotopyEquivalence_piLift_map_iff F hF
    (σ := stdSimplex.δ 1 ≫ yonedaEquiv.symm t.simplex)
    (h₁ ▸ e'.yonedaEquiv_symm_edge_app_zero) (h₁ ▸ e'.yonedaEquiv_symm_edge_app_one)]
  refine mappingSpaceOver.isWeakHomotopyEquivalence_piLift_map_of_isCoCartesian F hF
    (h := yonedaEquiv.symm c.edge) (x' := x') (by simp) (by simp) ?_ (fun i ↦ ?_) _ ?_ H
  · exact hc.of_edge_eq (by simp)
  · exact (hc' i).of_edge_eq (by simp [yonedaEquiv_comp])
  · rw [h₂, Edge.map_edge, yonedaEquiv_symm_comp]

end stdSimplex

/-- For quasicategories, joint full faithfulness can be tested on right mapping spaces. -/
lemma isWeakHomotopyEquivalence_piLift_rightMappingSpace_map_iff [X.Quasicategory] {ι : Type v}
    [HasProductsOfShape ι SSet.{u}] {Y : ι → SSet.{u}} [∀ i, (Y i).Quasicategory]
    (F : ∀ i, X ⟶ Y i) (x y : X _⦋0⦌) :
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ rightMappingSpace.map x y (F i)) ↔
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x y (F i)) := by
  rw [← isWeakHomotopyEquivalence_piLift_precomp_iff (rightMappingSpace.toMappingSpace x y)]
  simp_rw [rightMappingSpace.toMappingSpace_comp_map]
  exact (isWeakHomotopyEquivalence_piLift_comp_iff
    (isWeakHomotopyEquivalence_piMap fun _ ↦ inferInstance) _).symm

/-- If maps `F i : X ⟶ Y i` of quasicategories are jointly fully faithful at `x` and `y`, then every
family of edges `F i x ⟶ F i y` comes, up to homotopy, from an edge `x ⟶ y`. -/
lemma exists_edge_of_isWeakHomotopyEquivalence_piLift [X.Quasicategory] {ι : Type v}
    [HasProductsOfShape ι SSet.{u}] {Y : ι → SSet.{u}} [∀ i, (Y i).Quasicategory]
    (F : ∀ i, X ⟶ Y i) {x y : X _⦋0⦌}
    (H : IsWeakHomotopyEquivalence (Pi.lift fun i ↦ rightMappingSpace.map x y (F i)))
    (h : ∀ i, Edge ((F i).app _ x) ((F i).app _ y)) :
    ∃ f : Edge x y, ∀ i, Nonempty (Edge.CompStruct (.id _) (f.map (F i)) (h i)) := by
  let A (i : ι) : SSet.{u} := (Y i).rightMappingSpace ((F i).app _ x) ((F i).app _ y)
  let P : Δ[0] ⟶ ∏ᶜ A := Pi.lift fun i ↦ yonedaEquiv.symm (rightMappingSpace.obj₀Equiv.symm (h i))
  have hP (i : ι) : (Pi.π A i).app _ (yonedaEquiv P) = rightMappingSpace.obj₀Equiv.symm (h i) := by
    rw [← yonedaEquiv_comp, show P ≫ Pi.π A i =
        yonedaEquiv.symm (rightMappingSpace.obj₀Equiv.symm (h i)) from by simp only [P,
      limit.lift_π, Fan.mk_pt, Fan.mk_π_app], Equiv.apply_symm_apply]
  obtain ⟨c, hc⟩ := H.bijective_mapπ₀.2 (π₀.mk (yonedaEquiv P))
  induction c with | mk v => ?_
  refine ⟨rightMappingSpace.obj₀Equiv v, fun i ↦ ?_⟩
  have hi : mapπ₀ (rightMappingSpace.map x y (F i)) (π₀.mk v) =
      π₀.mk (rightMappingSpace.obj₀Equiv.symm (h i)) := by
    have := congrArg (mapπ₀ (Pi.π A i)) hc
    rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, hP, ← NatTrans.comp_app_apply] at this
    rw [mapπ₀_mk, ← this]
    simp [A]
  have := congrArg (rightMappingSpace.π₀Equiv _ _) hi
  rw [mapπ₀_mk, rightMappingSpace.π₀Equiv_mk, rightMappingSpace.π₀Equiv_mk,
    rightMappingSpace.obj₀Equiv_map_app, Equiv.apply_symm_apply] at this
  refine (HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 ?_
  rw [HomotopyCategory.homMk_id, Category.id_comp, this]

/-- **Joint full faithfulness and fibres.** Let `F i : X ⟶ Y i` be maps over a standard simplex which
preserve coCartesian edges, where `X` is a coCartesian fibration. If the `F i` are jointly fully
faithful at `w` on the fibre containing `w`, then they are so for all maps with target `w`. -/
theorem isWeakHomotopyEquivalence_piLift_rightMappingSpace_map_of_fiber {n : ℕ} {p : X ⟶ Δ[n]}
    [CoCartesianFibration p] {ι : Type v} [Finite ι] {Y : ι → SSet.{u}} {q : ∀ i, Y i ⟶ Δ[n]}
    [∀ i, InnerFibration (q i)] (F : ∀ i, X ⟶ Y i) (hF : ∀ i, F i ≫ q i = p)
    (hFc : ∀ i ⦃a b : X _⦋0⦌⦄ (c : Edge a b), c.IsCoCartesian p → (c.map (F i)).IsCoCartesian (q i))
    {w : X _⦋0⦌} (hw : ∀ x : X _⦋0⦌, p.app _ x = p.app _ w →
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x w (F i))) {x : X _⦋0⦌}
    (e : Edge (p.app _ x) (p.app _ w)) :
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ rightMappingSpace.map x w (F i)) := by
  have := quasicategory_of_innerFibration p
  have (i : ι) := quasicategory_of_innerFibration (q i)
  rw [isWeakHomotopyEquivalence_piLift_rightMappingSpace_map_iff]
  obtain ⟨x', c, hc, hce⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e
  have hx' : p.app _ x' = p.app _ w := by rw [← (c.map p).tgt_eq, hce, e.tgt_eq]
  exact isWeakHomotopyEquivalence_piLift_mappingSpace_map_of_isCoCartesian F hF c hc
    (fun i ↦ hFc i c hc) ((Edge.id _).ofEq rfl hx') (hw x' hx')

end SSet
