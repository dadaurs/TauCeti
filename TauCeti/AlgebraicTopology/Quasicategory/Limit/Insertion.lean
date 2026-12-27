/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Leg
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Insertion
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Limit.FiniteOver
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract

/-!
# Extending a poset-shaped diagram by one vertex

Let `S` be a subset of a partially ordered set `P`, let `y ∈ P` lie outside `S`, and let
`F : nerve S ⟶ C` be a diagram in a quasicategory. Suppose that the elements of `S` below `y` have
a greatest element `u`, and that the restriction of `F` to the elements of `S` above `y` has a
limit `M`. The diagram determines an edge `m : F u ⟶ M`, and every factorization of `m` through an
object `x` is realized by an extension of `F` to `S ∪ {y}` with value `x` at `y`
(`SSet.slice.IsLimit.exists_extension_insert`).

## References

* J. Lurie, *Higher Topos Theory*, Section 4.3.2.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial Opposite

namespace SSet

variable {C K : SSet.{u}}

/-- A map to a slice can be extended to a cone point along an edge out of the image of a vertex
whose inclusion is right anodyne. -/
lemma exists_extension_join_point {X : SSet.{u}} [Quasicategory X] {B : SSet.{u}} (a : B ⟶ X)
    (u : B _⦋0⦌) (hu : rightAnodyneExtensions (const u : Δ[0] ⟶ B)) {x : X _⦋0⦌}
    (q : X.Edge (a.app _ u) x) :
    ∃ b : join B Δ[0] ⟶ X, join.inl _ _ ≫ b = a ∧ join.inr _ _ ≫ b = const x ∧
      ∀ k, b.app _ (join.edgeMk u k).edge = q.edge := by
  let c₀ : (coslice (const u ≫ a)) _⦋0⦌ := coslice.objEquiv.symm
    ⟨(join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm q.edge, by
      have := ((join.coneEdgeEquiv x (a.app _ u)).symm q).property.1
      rw [join.coneEdgeEquiv_symm_apply_coe] at this
      rw [this, const_comp]⟩
  obtain ⟨d, hd⟩ := exists_app_eq_of_rlp (coslice.rlp_map_of_rightAnodyneExtensions a hu) c₀
  have h : join.map (const u) (𝟙 _) ≫ (coslice.objEquiv d).val =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm q.edge := by
    have := congrArg (fun z ↦ (coslice.objEquiv z).val) hd
    rw [coslice.objEquiv_map_app_coe, Category.comp_id] at this
    exact this.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  refine ⟨(coslice.objEquiv d).val, (coslice.objEquiv d).property, ?_, fun k ↦ ?_⟩
  · have := ((join.coneEdgeEquiv x (a.app _ u)).symm q).property.2
    rw [join.coneEdgeEquiv_symm_apply_coe, ← h, join.inr_map_assoc, Category.id_comp] at this
    exact this
  · rw [← join.yonedaEquiv_stdSimplexIso_inv_comp_map, ← yonedaEquiv_comp, Category.assoc,
      yonedaEquiv_symm_zero, yonedaEquiv_symm_zero,
      stdSimplex.isTerminalObj₀.hom_ext (const k) (𝟙 Δ[0]), h, Iso.inv_hom_id_assoc,
      Equiv.apply_symm_apply]

/-- In a right fibration `f : X ⟶ Y`, a factorization of the image of an edge `m : a ⟶ c` lifts to a
factorization of `m`. -/
lemma RightFibration.exists_compStruct {X Y : SSet.{u}} (f : X ⟶ Y) [RightFibration f]
    {a c : X _⦋0⦌} (m : X.Edge a c) {x : Y _⦋0⦌} (q : Y.Edge (f.app _ a) x)
    (p : Y.Edge x (f.app _ c)) (h : Edge.CompStruct q p (m.map f)) :
    ∃ (x' : X _⦋0⦌) (q' : X.Edge a x') (p' : X.Edge x' c), Nonempty (Edge.CompStruct q' p' m) ∧
      f.app _ q'.edge = q.edge ∧ f.app _ p'.edge = p.edge := by
  have : HasLiftingProperty Λ[2, 2].ι f :=
    (rightFibration_iff_hasLiftingProperty _).1 inferInstance (2 : Fin 3) (by decide)
  have : HasLiftingProperty Λ[1, 1].ι f :=
    (rightFibration_iff_hasLiftingProperty _).1 inferInstance (1 : Fin 2) (by decide)
  obtain ⟨t, htc, ht⟩ := Edge.exists_edge_of_hasLiftingProperty_horn₁₁ f c p.edge p.tgt_eq
  let p' : X.Edge (X.δ 1 t) c := Edge.mk t rfl htc
  obtain ⟨q', hq', hq⟩ := Edge.exists_compStruct_of_hasLiftingProperty_horn₂₂ f p' m h.simplex
    (h.d₀.trans ht.symm) (h.d₁.trans (Edge.map_edge _ _))
  exact ⟨_, q', p', hq', hq.trans h.d₂, ht⟩

open CategoryTheory.nerve slice

variable {P : Type u} [PartialOrder P] {S : Set P} {y : P}

/-- **Extending a diagram by one vertex.** Let `F : nerve S ⟶ C` be a diagram in a quasicategory
and let `y ∉ S`. Let `u` be the greatest element of `S` below `y`, and let `c` be a limit cone over
the restriction of `F` to the elements of `S` above `y`. There is an edge `m` from `F u` to the
limit such that every factorization `m = q ≫ p` through a vertex `x` is realized by an extension of
`F` to `S ∪ {y}`: it sends `u ≤ y` to `q`, and `y ≤ w` to a composite of `p` with the projection
to `F w`. -/
theorem slice.IsLimit.exists_extension_insert [Quasicategory C] (hy : y ∉ S) (F : nerve S ⟶ C)
    {u : P} (hu : IsGreatest (below S y) u)
    {c : (slice (setMap (above_subset S y) ≫ F)) _⦋0⦌} (hc : IsLimit _ c) :
    ∃ m : C.Edge (F.app _ (vert ⟨u, hu.1.1⟩)) ((slice.π _).app _ c),
      ∀ {x : C _⦋0⦌} (q : C.Edge (F.app _ (vert ⟨u, hu.1.1⟩)) x)
        (p : C.Edge x ((slice.π _).app _ c)), Edge.CompStruct q p m →
        ∃ G : nerve (insert y S : Set P) ⟶ C, setMap (Set.subset_insert y S) ≫ G = F ∧
          G.app _ (leEdge (x := (⟨u, Set.mem_insert_of_mem y hu.1.1⟩ : (insert y S : Set P)))
            (y := ⟨y, Set.mem_insert y S⟩) hu.1.2.le).edge = q.edge ∧
          ∀ (w : P) (hw : w ∈ above S y),
            ∃ e : C.Edge x (F.app _ (vert ⟨w, hw.1⟩)),
              Nonempty (Edge.CompStruct p (slice.leg c (vert ⟨w, hw⟩)) e) ∧
              G.app _ (leEdge (x := (⟨y, Set.mem_insert y S⟩ : (insert y S : Set P)))
                (y := ⟨w, Set.mem_insert_of_mem y hw.1⟩) hw.2.le).edge = e.edge := by
  let r := setMap (above_subset S y) ≫ F
  let a : nerve (below S y) ⟶ slice r := homEquiv.symm ⟨linkMap S y ≫ F, by
    rw [← Category.assoc]
    exact congrArg (· ≫ F) (inr_joinDesc ..)⟩
  let u₀ : (nerve (below S y)) _⦋0⦌ := vert ⟨u, hu.1⟩
  have hu₀ : rightAnodyneExtensions (const u₀ : Δ[0] ⟶ nerve (below S y)) := by
    have : Mono (const u₀ : Δ[0] ⟶ nerve (below S y)) := stdSimplex.isTerminalObj₀.mono_from _
    refine (isFinal_iff_rightAnodyneExtensions _).1 (IsTerminalVertex.isFinal_const ?_)
    refine (nerve.isTerminalVertex_iff _).2 ⟨Limits.IsTerminal.ofUniqueHom
      (fun z : below S y ↦ homOfLE (hu.2 z.property)) fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨m'⟩ : Nonempty ((slice r).Edge (a.app _ u₀) c) := hc.nonempty_edge _
  have ha' : (homEquiv a).val = linkMap S y ≫ F :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have ha : a ≫ π r = setMap (below_subset S y) ≫ F := by
    rw [comp_π, ha', ← Category.assoc]
    exact congrArg (· ≫ F) (inl_joinDesc ..)
  have hau : (π r).app _ (a.app _ u₀) = F.app _ (vert ⟨u, hu.1.1⟩) :=
    congrArg (fun g ↦ g.app _ u₀) ha
  refine ⟨(m'.map (π r)).ofEq hau rfl, fun {x} q p h ↦ ?_⟩
  obtain ⟨x', q', p', ⟨h'⟩, hq, hp⟩ := RightFibration.exists_compStruct (π r) m'
    (q.ofEq hau.symm rfl) p (h.ofEq rfl rfl rfl)
  obtain ⟨b, hb₁, hb₂, hb₃⟩ := exists_extension_join_point a u₀ hu₀ q'
  let g := (homEquiv b).val
  have hg : linkMap S y ≫ F = join.map (join.inl _ _) (𝟙 _) ≫ g := by
    rw [← homEquiv_comp_coe, hb₁]
    exact ha'.symm
  have sq := isPushout_insert S y hy
  let G := sq.desc F g hg
  have hG₁ : setMap (Set.subset_insert y S) ≫ G = F := sq.inl_desc _ _ _
  have hG₂ : starMap S y ≫ G = g := sq.inr_desc _ _ _
  let k : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : (π r).app _ x' = x := by
    rw [← q'.tgt_eq, ← q.tgt_eq, δ_naturality_apply, hq]
    rfl
  refine ⟨G, hG₁, ?_, fun w hw ↦ ⟨(leg x' (vert ⟨w, hw⟩)).ofEq hx rfl, ?_, ?_⟩⟩
  · have h₁ : (leEdge (x := (⟨u, Set.mem_insert_of_mem y hu.1.1⟩ : (insert y S : Set P)))
        (y := ⟨y, Set.mem_insert y S⟩) hu.1.2.le).edge =
        (((join.edgeMk u₀ k).map (join.inl _ _)).map (starMap S y)).edge := by
      refine edge_eq_of_eq _ _ ?_ ?_
      · exact (starMap_app_inl_inl S y u₀).symm
      · exact (starMap_app_inl_inr S y k).symm
    rw [h₁, Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hG₂,
      Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← comp_π]
    exact (congrArg _ (hb₃ k)).trans hq
  · exact ⟨(legCompStruct p' (vert ⟨w, hw⟩)).ofEq hp rfl rfl⟩
  · have h₁ : (leEdge (x := (⟨y, Set.mem_insert y S⟩ : (insert y S : Set P)))
        (y := ⟨w, Set.mem_insert_of_mem y hw.1⟩) hw.2.le).edge =
        ((join.edgeMk ((join.inr _ _).app _ k) (vert ⟨w, hw⟩)).map (starMap S y)).edge := by
      refine edge_eq_of_eq _ _ ?_ ?_
      · exact (starMap_app_inl_inr S y k).symm
      · exact (starMap_app_inr S y (vert ⟨w, hw⟩)).symm
    rw [h₁, Edge.map_edge, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hG₂,
      ← Edge.map_edge, ← leg_app_edge]
    have hbk : b.app _ ((join.inr _ _).app _ k) = x' :=
      (congrArg (fun f ↦ f.app _ k) hb₂).trans (const_app_zero_apply x' k)
    rw [hbk]
    rfl

end SSet
