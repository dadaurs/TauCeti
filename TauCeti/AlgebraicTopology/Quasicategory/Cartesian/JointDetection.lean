/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverMap
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Joint detection of Cartesian edges over a simplex

Over a standard simplex the mapping spaces of the base are empty or contractible. So an edge
`f : y ⟶ z` of `X` is Cartesian along `p : X ⟶ Δ[n]` as soon as postcomposition with `f` is a weak
homotopy equivalence `Hom_X(x, y) ⟶ Hom_X(x, z)` for all `x` such that `p x ≤ p y`
(`SSet.Edge.isCartesian_of_forall_isWeakHomotopyEquivalence_tgt`).

Let `p : X ⟶ Δ[n]` be a coCartesian fibration, and let `F i : X ⟶ Y i` be a finite family of maps
over `Δ[n]` which preserve coCartesian edges. If the `F i` are jointly fully faithful on the fibres
of `p` containing `y` and `z`, then `f` is Cartesian if each `F i f` is
(`SSet.Edge.isCartesian_of_forall_isCartesian_map`).

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.4.2 and 2.4.4.3.
-/

public section

open CategoryTheory Limits Opposite Simplicial MorphismProperty

universe v u

namespace SSet

/-- The right mapping spaces of a standard simplex are terminal if they are nonempty. -/
lemma rightMappingSpace.nonempty_isTerminal_stdSimplex {n : ℕ} {a b : (Δ[n] : SSet.{u}) _⦋0⦌}
    (e : Edge a b) :
    Nonempty (IsTerminal ((Δ[n] : SSet.{u}).rightMappingSpace a b : SSet.{u})) := by
  refine ⟨IsTerminal.ofUniqueHom (fun Z ↦ const (obj₀Equiv.symm e)) fun Z m ↦ ?_⟩
  rw [← cancel_mono (constEdgeIso a b).inv]
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  exact Subsingleton.elim (α := Edge a b) _ _

namespace Edge

open rightMappingSpace rightMappingSpace.postcompSpace

variable {X : SSet.{u}} {n : ℕ} {p : X ⟶ Δ[n]} {y z : X _⦋0⦌}

/-- Over a standard simplex, the relative comparison is the target restriction up to a weak homotopy
equivalence, for the maps from `x` with an edge from `p x` to `p y`. -/
private lemma isWeakHomotopyEquivalence_relativeTarget_fst [InnerFibration p] (f : Edge y z)
    {x : X _⦋0⦌} (e : Edge (p.app _ x) (p.app _ y)) : IsWeakHomotopyEquivalence
      (pullback.fst (rightMappingSpace.map x z p) (tgt (p.app _ x) (f.map p))) := by
  obtain ⟨e', -⟩ := e.exists_compStruct (f.map p)
  obtain ⟨h₁⟩ := nonempty_isTerminal_stdSimplex e
  obtain ⟨h₂⟩ := nonempty_isTerminal_stdSimplex e'
  have ht : IsWeakHomotopyEquivalence (tgt (p.app _ x) (f.map p)) := by
    have : IsWeakHomotopyEquivalence (src (p.app _ x) (f.map p)) :=
      isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_src _ _)
    have : IsIso (h₂.from (((Δ[n] : SSet.{u}).rightMappingSpace (p.app _ x) (p.app _ y)) :
      SSet.{u})) := isIso_of_isTerminal h₁ h₂ _
    rw [h₂.hom_ext (tgt (p.app _ x) (f.map p)) (src (p.app _ x) (f.map p) ≫ h₂.from _)]
    infer_instance
  exact isWeakHomotopyEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback _ _).flip
    ((rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 ht))

/-- An edge `f : y ⟶ z` over a standard simplex is Cartesian if postcomposition with `f` is a weak
homotopy equivalence on the maps from every vertex `x` with an edge from `p x` to `p y`. -/
theorem isCartesian_of_forall_isWeakHomotopyEquivalence_tgt [InnerFibration p] (f : Edge y z)
    (h : ∀ x : X _⦋0⦌, Edge (p.app _ x) (p.app _ y) → IsWeakHomotopyEquivalence (tgt x f)) :
    f.IsCartesian p := by
  have := quasicategory_of_innerFibration p
  rw [isCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison]
  intro x
  rcases isEmpty_or_nonempty (Edge (p.app _ x) (p.app _ y)) with he | ⟨⟨e⟩⟩
  · -- There are no triangles in the base, so the comparison is a map to the empty space.
    have h₀ (k : SimplexCategoryᵒᵖ) : IsEmpty ((relativeTarget x f p).obj k) :=
      ⟨fun t ↦ he.elim ((constEdgeIso _ _).inv.app k
        ((pullback.snd _ _ ≫ src (p.app _ x) (f.map p)).app k t))⟩
    have (k : SimplexCategoryᵒᵖ) : IsIso ((relativeComparison x f p).app k) := by
      rw [isIso_iff_bijective]
      exact ⟨fun a ↦ ((h₀ k).false ((relativeComparison x f p).app k a)).elim,
        fun b ↦ ((h₀ k).false b).elim⟩
    have := NatIso.isIso_of_isIso_app (relativeComparison x f p)
    infer_instance
  · have := h x e
    have := isWeakHomotopyEquivalence_relativeTarget_fst f e
    have : IsWeakHomotopyEquivalence (relativeComparison x f p ≫ pullback.fst _ _) := by
      rwa [relativeComparison_fst]
    exact .of_postcomp _ (pullback.fst (rightMappingSpace.map x z p)
      (tgt (p.app _ x) (f.map p)))

/-- Conversely, postcomposition with a Cartesian edge `f : y ⟶ z` over a standard simplex is a weak
homotopy equivalence on the maps from every vertex `x` with an edge from `p x` to `p y`. -/
theorem IsCartesian.isWeakHomotopyEquivalence_tgt [InnerFibration p] {f : Edge y z}
    (hf : f.IsCartesian p) {x : X _⦋0⦌} (e : Edge (p.app _ x) (p.app _ y)) :
    IsWeakHomotopyEquivalence (tgt x f) := by
  have := isWeakHomotopyEquivalence_relativeTarget_fst f e
  have := (isCartesian_iff_forall_isWeakHomotopyEquivalence_relativeComparison f p).1 hf x
  rw [← relativeComparison_fst x f p]
  infer_instance

/-- **Joint detection of Cartesian edges.** Let `F i : X ⟶ Y i` be a finite family of maps over a
standard simplex which preserve coCartesian edges. If they are jointly fully faithful on the fibres
containing the source and target of `f`, then `f` is Cartesian if its images are. -/
theorem isCartesian_of_forall_isCartesian_map [CoCartesianFibration p] {ι : Type v} [Finite ι]
    {Y : ι → SSet.{u}} {q : ∀ i, Y i ⟶ Δ[n]} [∀ i, InnerFibration (q i)] (F : ∀ i, X ⟶ Y i)
    (hF : ∀ i, F i ≫ q i = p)
    (hFc : ∀ i ⦃a b : X _⦋0⦌⦄ (c : Edge a b), c.IsCoCartesian p → (c.map (F i)).IsCoCartesian (q i))
    (f : Edge y z)
    (hy : ∀ x : X _⦋0⦌, p.app _ x = p.app _ y →
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x y (F i)))
    (hz : ∀ x : X _⦋0⦌, p.app _ x = p.app _ z →
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x z (F i)))
    (hf : ∀ i, (f.map (F i)).IsCartesian (q i)) : f.IsCartesian p := by
  have := quasicategory_of_innerFibration p
  have (i : ι) := quasicategory_of_innerFibration (q i)
  -- Joint full faithfulness for all maps whose target is `y` or `z`.
  have key {w : X _⦋0⦌} (hw : ∀ x : X _⦋0⦌, p.app _ x = p.app _ w →
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ mappingSpace.map x w (F i))) {x : X _⦋0⦌}
      (e : Edge (p.app _ x) (p.app _ w)) :
      IsWeakHomotopyEquivalence (Pi.lift fun i ↦ rightMappingSpace.map x w (F i)) := by
    rw [isWeakHomotopyEquivalence_piLift_rightMappingSpace_map_iff]
    obtain ⟨x', c, hc, hce⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e
    have hx' : p.app _ x' = p.app _ w := by rw [← (c.map p).tgt_eq, hce, e.tgt_eq]
    exact isWeakHomotopyEquivalence_piLift_mappingSpace_map_of_isCoCartesian F hF c hc
      (fun i ↦ hFc i c hc) ((Edge.id _).ofEq rfl hx') (hw x' hx')
  refine isCartesian_of_forall_isWeakHomotopyEquivalence_tgt f fun x e ↦ ?_
  obtain ⟨e', -⟩ := e.exists_compStruct (f.map p)
  have h₁ := key hy e
  have h₂ := key hz e'
  have hs : IsWeakHomotopyEquivalence (src x f) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_src _ _)
  have hsi (i : ι) : IsWeakHomotopyEquivalence (src ((F i).app _ x) (f.map (F i))) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (rlp_src _ _)
  have hti (i : ι) : IsWeakHomotopyEquivalence (tgt ((F i).app _ x) (f.map (F i))) :=
    (hf i).isWeakHomotopyEquivalence_tgt (e.ofEq (by rw [← NatTrans.comp_app_apply, hF])
      (by rw [← NatTrans.comp_app_apply, hF]))
  -- The composition triangles map to those of the `Y i`, jointly by a weak homotopy equivalence.
  rw [← isWeakHomotopyEquivalence_piLift_precomp_iff (src x f)] at h₁
  simp_rw [← map_src] at h₁
  rw [isWeakHomotopyEquivalence_piLift_comp_iff
    (isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms fun i ↦ rlp_src _ _),
    ← isWeakHomotopyEquivalence_piLift_comp_iff
      (isWeakHomotopyEquivalence_piMap_of_rlp_monomorphisms fun i ↦
        (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 (hti i))] at h₁
  simp_rw [map_tgt] at h₁
  have h : (Pi.lift fun i ↦ tgt x f ≫ rightMappingSpace.map x z (F i)) =
      tgt x f ≫ Pi.lift fun i ↦ rightMappingSpace.map x z (F i) :=
    Pi.hom_ext _ _ fun i ↦ by simp
  rw [h] at h₁
  exact .of_postcomp _ (Pi.lift fun i ↦ rightMappingSpace.map x z (F i))

end Edge

end SSet
