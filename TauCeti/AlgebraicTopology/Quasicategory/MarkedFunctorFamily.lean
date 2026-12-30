/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.FunctorFamily
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation

/-!
# Families of functors sending marked edges to coCartesian edges

Let `q : X ⟶ B` be a coCartesian fibration, `f : K × Z ⟶ B` a family of maps `K ⟶ B` with parameters
in `Z`, and `M` a set of edges of `K`. The functors `G : K ⟶ X` over a map `f(-, z)` which send the
edges in `M` to coCartesian edges form a full subcategory `SSet.markedFamily q f M` of the family of
all functors `SSet.ihomFamily q f`. If `K` is the category of finite pointed sets and `M` consists
of the inert maps, then these are algebras; other shapes give modules.

The condition is invariant under homotopies whose components are coCartesian. Hence the free
extension of functors along a coreflection `i : L ⟶ P` with right adjoint `T` sends functors which
preserve the marked edges to functors which preserve the marked edges, if `T` does.

## Main definitions

* `SSet.ihomFamily.PreservesMarked`: the condition on a functor.
* `SSet.markedFamily`: the full subcategory of the functors which satisfy the condition.
* `SSet.markedFamily.restr`: restriction along a map of shapes.

## Main results

* `SSet.Homotopy.isCoCartesian_map_right`: a functor sends an edge to a coCartesian edge if it is
  the end of a homotopy with coCartesian components whose start does.
* `SSet.Coreflection.preservesMarked_freeFunctor`: the statement on free extensions.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3 (functors of marked simplicial sets).
* J. Lurie, *Higher Algebra*, §§2.1.3 and 3.3.3 (algebras and modules as functors which preserve
  inert morphisms).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {X B K K' K'' L P Z : SSet.{u}}

/-- If a homotopy of functors has coCartesian components, and its start sends an edge to a
coCartesian edge, then so does its end. -/
theorem Homotopy.isCoCartesian_map_right {q : X ⟶ B} [B.Quasicategory] [CoCartesianFibration q]
    {g g' : K ⟶ X} (H : Homotopy g g') {k k' : K _⦋0⦌} (e : Edge k k')
    (hk : (H.component k).IsCoCartesian q) (hk' : (H.component k').IsCoCartesian q)
    (he : (e.map g).IsCoCartesian q) : (e.map g').IsCoCartesian q := by
  let t : Edge (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (by ext j; fin_cases j; rfl) (by ext j; fin_cases j; rfl)
  have hc {x : K _⦋0⦌} (hx : (H.component x).IsCoCartesian q) :
      (((Edge.id x).tensor t).map H.h).IsCoCartesian q := by
    refine hx.of_edge_eq ?_
    rw [component_edge, yonedaEquiv_comp]
    exact congrArg (H.h.app _) (lift_const_id_app_one x _)
  have h₀ : (ι₀ : K ⟶ _).app _ e.edge = (e.edge, (Edge.id (X := Δ[1]) _).edge) :=
    lift_id_const_app_one _ _
  have h₁ : (ι₁ : K ⟶ _).app _ e.edge = (e.edge, (Edge.id (X := Δ[1]) _).edge) :=
    lift_id_const_app_one _ _
  have hg : ((e.tensor (Edge.id (stdSimplex.obj₀Equiv.symm 0))).map H.h).IsCoCartesian q :=
    he.of_edge_eq ((ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ _) e.edge).symm.trans
      (congrArg (H.h.app _) h₀))
  refine ((hc hk).right_of_compStruct (hg.of_compStruct (hc hk')
    (((Edge.CompStruct.compId e).tensor (Edge.CompStruct.idComp t)).map H.h))
    (((Edge.CompStruct.idComp e).tensor (Edge.CompStruct.compId t)).map H.h)).of_edge_eq ?_
  exact ((ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ _) e.edge).symm.trans
    (congrArg (H.h.app _) h₁)).symm

namespace ihomFamily

variable {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {f' : K' ⊗ Z ⟶ B}

/-- The functor `G : K ⟶ X`, given as a vertex of a family of functor categories, sends the edges
in `M` to coCartesian edges. -/
def PreservesMarked (M : Set (K _⦋1⦌)) (G : (ihomFamily q f) _⦋0⦌) : Prop :=
  ∀ ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
    ((e.tensor (Edge.id G)).map (ev q f)).IsCoCartesian q

lemma preservesMarked_iff {M : Set (K _⦋1⦌)} {G : (ihomFamily q f) _⦋0⦌} : PreservesMarked M G ↔
    ∀ ⦃k k' : K _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
      ((e.tensor (Edge.id G)).map (ev q f)).IsCoCartesian q :=
  Iff.rfl

/-- The values of the restriction of a functor on edges. -/
lemma ev_restr_app_one (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (G : (ihomFamily q f) _⦋0⦌)
    (e : K' _⦋1⦌) : (ev q f').app _ (e, (Edge.id ((restr q j h).app _ G)).edge) =
      (ev q f).app _ (j.app _ e, (Edge.id G).edge) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (whiskerLeft_restr_ev (q := q) j h) _) ((e, (Edge.id G).edge) : (K' ⊗ ihomFamily q f) _⦋1⦌))
  exact congrArg (fun a ↦ (ev q f').app _ (e, a))
    (congrArg Edge.edge (Edge.map_id G (restr q j h))).symm

/-- A restriction preserves marked edges if and only if the functor preserves their images. -/
lemma preservesMarked_restr_iff (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) {M : Set (K' _⦋1⦌)}
    {G : (ihomFamily q f) _⦋0⦌} : PreservesMarked M ((restr q j h).app _ G) ↔
      ∀ ⦃k k' : K' _⦋0⦌⦄ (e : Edge k k'), e.edge ∈ M →
        (((e.map j).tensor (Edge.id G)).map (ev q f)).IsCoCartesian q :=
  forall₄_congr fun _ _ e _ ↦ ⟨fun H ↦ H.of_edge_eq (ev_restr_app_one j h G e.edge),
    fun H ↦ H.of_edge_eq (ev_restr_app_one j h G e.edge).symm⟩

lemma PreservesMarked.restr {j : K' ⟶ K} (h : f' = j ▷ Z ≫ f) {M : Set (K _⦋1⦌)}
    {M' : Set (K' _⦋1⦌)} (hj : ∀ e ∈ M', j.app _ e ∈ M) {G : (ihomFamily q f) _⦋0⦌}
    (hG : PreservesMarked M G) : PreservesMarked M' ((ihomFamily.restr q j h).app _ G) :=
  (preservesMarked_restr_iff j h).2 fun _ _ e he ↦ hG (e.map j) (hj _ he)

/-- The condition is preserved along edges of the family whose components are coCartesian. -/
theorem PreservesMarked.of_edge [B.Quasicategory] [CoCartesianFibration q] {M : Set (K _⦋1⦌)}
    {G G' : (ihomFamily q f) _⦋0⦌} (φ : Edge G G')
    (hφ : ∀ k, (φ.map (evalAt q f k)).IsCoCartesian q) (hG : PreservesMarked M G) :
    PreservesMarked M G' := by
  have h₀ (k : K _⦋0⦌) : (((Edge.id k).tensor φ).map (ev q f)).IsCoCartesian q := by
    refine (hφ k).of_edge_eq ?_
    rw [Edge.map_edge, evalAt_eq]
    exact congrArg ((ev q f).app _) (lift_const_id_app_one k _)
  intro k k' e he
  exact (h₀ k).right_of_compStruct ((hG e he).of_compStruct (h₀ k')
    (((Edge.CompStruct.compId e).tensor (Edge.CompStruct.idComp φ)).map (ev q f)))
    (((Edge.CompStruct.idComp e).tensor (Edge.CompStruct.compId φ)).map (ev q f))

lemma isClosedUnderEquivalences_preservesMarked [B.Quasicategory] [Z.Quasicategory]
    [CoCartesianFibration q] (M : Set (K _⦋1⦌)) :
    IsClosedUnderEquivalences (PreservesMarked (q := q) (f := f) M) := by
  have := quasicategory_of_innerFibration q
  exact isClosedUnderEquivalences_iff.2 fun _ _ φ hφ hG ↦
    hG.of_edge φ fun k ↦ (hφ.map _).isCoCartesian q

end ihomFamily

open ihomFamily

variable (q : X ⟶ B) (f : K ⊗ Z ⟶ B) {f' : K' ⊗ Z ⟶ B}

/-- The full subcategory of the functors `K ⟶ X` which send the edges in `M` to coCartesian
edges, in a family of functor categories over `Z`. -/
noncomputable abbrev markedFamily (M : Set (K _⦋1⦌)) : SSet.{u} :=
  (ihomFamily q f).fullEnhancedSubcategory (PreservesMarked M)

namespace markedFamily

/-- The inclusion in the family of all functors. -/
noncomputable abbrev ι (M : Set (K _⦋1⦌)) : markedFamily q f M ⟶ ihomFamily q f :=
  ((ihomFamily q f).fullEnhancedSubcategory (PreservesMarked M)).ι

variable {f} in
/-- Restriction along a map of shapes which preserves the marked edges. -/
noncomputable abbrev restr (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) {M : Set (K _⦋1⦌)}
    {M' : Set (K' _⦋1⦌)} (hj : ∀ e ∈ M', j.app _ e ∈ M) :
    markedFamily q f M ⟶ markedFamily q f' M' :=
  fullEnhancedSubcategory.map (ihomFamily.restr q j h) fun _ hG ↦ hG.restr h hj

end markedFamily

variable {q}

/-- The free extension along a coreflection `i : L ⟶ P` of a functor which preserves marked edges
preserves the edges which the right adjoint of `i` sends to marked edges. -/
theorem Coreflection.preservesMarked_freeFunctor [B.Quasicategory] [CoCartesianFibration q]
    {i : L ⟶ P} (R : Coreflection i) (c : UnitalCleavage q) (β : P ⊗ Z ⟶ B) {M : Set (L _⦋1⦌)}
    {M' : Set (P _⦋1⦌)} (hR : ∀ e ∈ M', R.right.app _ e ∈ M)
    {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌} (hG : PreservesMarked M G) :
    PreservesMarked M' ((R.freeFunctor c β).app _ G) := by
  intro x y e he
  refine ((R.freeHomotopy c β).isCoCartesian_map_right (e.tensor (Edge.id G))
    (R.isCoCartesian_freeHomotopy_component c β _) (R.isCoCartesian_freeHomotopy_component c β _)
    ((hG (e.map R.right) (hR _ he)).of_edge_eq rfl)).of_edge_eq ?_
  exact congrArg (fun a ↦ (ev q β).app _ (e.edge, a))
    (congrArg Edge.edge (Edge.map_id G (R.freeFunctor c β)))

end SSet
