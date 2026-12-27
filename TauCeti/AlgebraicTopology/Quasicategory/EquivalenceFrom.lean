/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso
import TauCeti.AlgebraicTopology.Quasicategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Edges which are equivalences as seen from a vertex

Let `e : y ⟶ z` be an edge of a quasicategory `C` and `x` a vertex. We say that `e` is an
equivalence as seen from `x` (`SSet.Edge.IsEquivalenceFrom`) if postcomposition with `e` is a weak
homotopy equivalence `Hom_C(x, y) ⟶ Hom_C(x, z)`. This is expressed in terms of the left fibration
over `Δ[1]` with fibres `Hom_C(x, y)` and `Hom_C(x, z)`, that is, the simplicial set
`Δ[1] ×_C C_{x/}`: its first fibre has the same weak homotopy type as the total space. In this form
the notion is compatible with adjunctions and colimits without any choice of composites.

## Main results

* `SSet.Edge.IsEquivalence.isEquivalenceFrom`: equivalences are equivalences as seen from every
  vertex.
* `SSet.Edge.isEquivalenceFrom_iff_of_adjunction`: for a left adjoint `F ⊣ G`, the edge `e` is an
  equivalence as seen from `F x` exactly when `G e` is an equivalence as seen from `x`.
* `SSet.Edge.IsEquivalenceFrom.of_isColimit`: the vertices from which `e` is seen as an equivalence
  are closed under small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.4.3.
-/

public section

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra

universe w u

namespace SSet

open modelCategoryQuillen

variable {C D : SSet.{u}}

/-- A restriction map of comma simplicial sets only depends on the diagram up to equality. -/
lemma comma.isWeakHomotopyEquivalence_map_of_eq {A B : SSet.{u}} {a : A ⟶ B} {i j : B ⟶ C}
    {i' j' : A ⟶ C} {x : C _⦋0⦌} (hi : a ≫ i = i') (hj : a ≫ j = j') (h : i = j)
    (hw : IsWeakHomotopyEquivalence (comma.map (b := x) a hi)) :
    IsWeakHomotopyEquivalence (comma.map (b := x) a hj) := by
  subst hi hj h
  exact hw

/-- Restriction along a right anodyne map is a weak homotopy equivalence of comma simplicial
sets. -/
lemma comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions [Quasicategory C]
    {A B : SSet.{u}} {a : A ⟶ B} (ha : rightAnodyneExtensions a) {i : B ⟶ C} {i' : A ⟶ C}
    (h : a ≫ i = i') (x : C _⦋0⦌) : IsWeakHomotopyEquivalence (comma.map (b := x) a h) :=
  (rightAnodyneExtensions_le_anodyneExtensions _
    (comma.rightAnodyneExtensions_map x ha h)).isWeakHomotopyEquivalence

namespace Edge

variable {x x' y z : C _⦋0⦌}

/-- An edge `e : y ⟶ z` *is an equivalence as seen from* a vertex `x` if postcomposition with `e`
is a weak homotopy equivalence from the maps `x ⟶ y` to the maps `x ⟶ z`: the inclusion of the
fibre over `0` into the simplicial set `Δ[1] ×_C C_{x/}` is a weak homotopy equivalence. -/
@[expose] def IsEquivalenceFrom (e : Edge y z) (x : C _⦋0⦌) : Prop :=
  IsWeakHomotopyEquivalence
    (comma.map (b := x) (i := yonedaEquiv.symm e.edge) (stdSimplex.δ (1 : Fin 2)) rfl)

lemma isEquivalenceFrom_iff (e : Edge y z) (x : C _⦋0⦌) {i : Δ[1] ⟶ C} {i' : Δ[0] ⟶ C}
    (hi : i = yonedaEquiv.symm e.edge) (h : stdSimplex.δ (1 : Fin 2) ≫ i = i') :
    e.IsEquivalenceFrom x ↔
      IsWeakHomotopyEquivalence (comma.map (b := x) (stdSimplex.δ (1 : Fin 2)) h) :=
  ⟨comma.isWeakHomotopyEquivalence_map_of_eq _ _ hi.symm,
    comma.isWeakHomotopyEquivalence_map_of_eq _ _ hi⟩

/-- The notion only depends on the underlying simplex of the edge. -/
lemma isEquivalenceFrom_iff_of_edge_eq {y' z' : C _⦋0⦌} {e : Edge y z} {e' : Edge y' z'}
    (h : e.edge = e'.edge) (x : C _⦋0⦌) : e.IsEquivalenceFrom x ↔ e'.IsEquivalenceFrom x :=
  isEquivalenceFrom_iff _ _ (congrArg yonedaEquiv.symm h.symm) _

/-- An equivalence is an equivalence as seen from every vertex. -/
theorem IsEquivalence.isEquivalenceFrom [Quasicategory C] {e : Edge y z} (he : e.IsEquivalence)
    (x : C _⦋0⦌) : e.IsEquivalenceFrom x := by
  -- Extend `e` to the coherent isomorphism, all of whose vertices are terminal.
  obtain ⟨g, hg⟩ := (exists_extension_coherentIso_iff (yonedaEquiv.symm e.edge)).2
    ((Edge.isEquivalence_iff_of_edge_eq (by simp)).2 he)
  have hv (v : coherentIso.{u} _⦋0⦌) : rightAnodyneExtensions (const v : Δ[0] ⟶ coherentIso.{u}) :=
    ((isTerminalVertex_iff_of_rlp_monomorphisms
      (coherentIso.rlp_monomorphisms_of_isTerminal
        (stdSimplex.isTerminalObj₀.from _) stdSimplex.isTerminalObj₀) v).1
      (isTerminalVertex_of_isTerminal stdSimplex.isTerminalObj₀ _)).rightAnodyneExtensions_const
  have h (k : Fin 2) (i : Δ[0] ⟶ C) (hi : stdSimplex.δ k ≫ yonedaEquiv.symm e.edge = i) :
      IsWeakHomotopyEquivalence (comma.map (b := x) (stdSimplex.δ k) hi ≫
        comma.map coherentIso.edgeInclusion hg) := by
    rw [comma.map_comp]
    refine comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions ?_ _ x
    rw [eq_const_yonedaEquiv (stdSimplex.δ k ≫ coherentIso.edgeInclusion)]
    exact hv _
  have h₀ := comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
    rightAnodyneExtensions.δ_one_zero (i := yonedaEquiv.symm e.edge) rfl x
  have := h 0 _ rfl
  have h₁ : IsWeakHomotopyEquivalence (comma.map (b := x) coherentIso.edgeInclusion hg) :=
    .of_precomp (comma.map (b := x) (stdSimplex.δ (0 : Fin 2)) rfl) _
  have := h 1 _ rfl
  exact .of_postcomp _ (comma.map (b := x) coherentIso.edgeInclusion hg)

/-- Vertices which are isomorphic in the homotopy category see the same equivalences. -/
theorem isEquivalenceFrom_iff_of_iso [Quasicategory C] (e : Edge y z)
    (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x') :
    e.IsEquivalenceFrom x ↔ e.IsEquivalenceFrom x' := by
  obtain ⟨f, hf⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i⟩
  exact comma.isWeakHomotopyEquivalence_map_iff_of_isEquivalence hf _ _

/-- For a left adjoint `F ⊣ G`, an edge `e` is an equivalence as seen from `F x` exactly when `G e`
is an equivalence as seen from `x`. -/
theorem isEquivalenceFrom_iff_of_adjunction {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Bicategory.Adjunction F G) {y z : D.obj _⦋0⦌} (e : Edge y z) (x : C.obj _⦋0⦌) :
    e.IsEquivalenceFrom (F.hom.app _ x) ↔ (e.map G.hom).IsEquivalenceFrom x := by
  obtain ⟨u, hu, he⟩ := adj.exists_isInitialVertex_comma x
  rw [← he]
  exact (comma.isWeakHomotopyEquivalence_map_iff_of_isInitialVertex G.hom hu _ _).trans
    (isEquivalenceFrom_iff _ _ (by rw [Edge.map_edge, yonedaEquiv_symm_comp]) _).symm

/-- **The vertices from which an edge is seen as an equivalence are closed under small colimits.**
-/
theorem IsEquivalenceFrom.of_isColimit [Quasicategory C] {e : Edge y z} {K : SSet.{u}}
    {d : K ⟶ C} (hd : ∀ k, e.IsEquivalenceFrom (d.app _ k)) {b : (coslice d) _⦋0⦌}
    (hb : coslice.IsColimit d b) : e.IsEquivalenceFrom ((coslice.π d).app _ b) := by
  -- Write the edge as a cocone under a point, which is a filtered simplicial set.
  let ε := join.stdSimplexIso.{u} 0 0
  have hε : join.inl Δ[0] Δ[0] ≫ ε.hom = stdSimplex.δ (1 : Fin 2) := by
    rw [CosimplicialObject.δ, SimplexCategory.δ_one_eq_const]
    exact join.inl_comp_stdSimplexIso_hom 0
  have key (x : C _⦋0⦌) : e.IsEquivalenceFrom x ↔ IsWeakHomotopyEquivalence
      (comma.map (i := ε.hom ≫ yonedaEquiv.symm e.edge) (b := x) (join.inl Δ[0] Δ[0]) rfl) := by
    have hi : IsWeakHomotopyEquivalence
        (comma.map (i := yonedaEquiv.symm e.edge) (b := x) ε.hom rfl) :=
      comma.isWeakHomotopyEquivalence_map_of_rightAnodyneExtensions
        (MorphismProperty.of_isIso rightAnodyneExtensions ε.hom) rfl x
    have h : comma.map (i := ε.hom ≫ yonedaEquiv.symm e.edge) (b := x) (join.inl Δ[0] Δ[0]) rfl ≫
        comma.map (i := yonedaEquiv.symm e.edge) (b := x) ε.hom rfl =
        comma.map (stdSimplex.δ (1 : Fin 2)) (by rw [← hε, Category.assoc]) := by
      rw [comma.map_comp]
      simp only [hε]
    rw [isEquivalenceFrom_iff e x rfl (by rw [← hε, Category.assoc]), ← h]
    exact ⟨fun _ ↦ .of_postcomp _ (comma.map (i := yonedaEquiv.symm e.edge) (b := x) ε.hom rfl),
      fun _ ↦ inferInstance⟩
  let κ : Cardinal.{u} := Order.succ (Cardinal.mk K.N ⊔ Cardinal.aleph0)
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ le_sup_right⟩
  refine (key _).2 (isWeakHomotopyEquivalence_comma_map_of_isColimit (κ := κ) rfl ?_
    (fun k ↦ (key _).1 (hd k)) hb)
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  exact Order.lt_succ_of_le le_sup_left

end Edge

end SSet
