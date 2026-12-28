/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Transport
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Functors
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Span
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.TransportComposition
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Quasicategory
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory

/-!
# Functors out of correspondences: pullback and pushforward

Let `(C, E)` be a geometric setup and let `p : X ⟶ Corr(C, E)` be a coCartesian fibration, that is,
a functor `D` from the correspondences to `∞`-categories. A map `f : x ⟶ y` of `C` gives the
correspondence `y ⟵ x ⟶ x` and hence a pullback functor `f^* : D(y) ⟶ D(x)`. If `f` is in `E`, the
correspondence `x ⟵ x ⟶ y` gives the pushforward functor `f_! : D(x) ⟶ D(y)`. We prove that both are
functorial, that a span `x ⟵ a ⟶ y` with legs `f` and `g` acts by `g_! f^*`, and base change.

## Main definitions

* `SSet.corr.spanEdge`: the edge of the correspondences given by a span between objects of `C`.
* `SSet.corr.fiberObj`, `SSet.corr.action`: the quasicategories `D(x)` and the functors associated
  to   spans.
* `SSet.corr.pullbackFunctor`, `SSet.corr.pushforwardFunctor`: the functors `f^*` and `f_!`.

## Main results

* `SSet.corr.nonempty_pullbackFunctor_comp_iso`, `SSet.corr.nonempty_pushforwardFunctor_comp_iso`:
  functoriality of `f^*` and of `f_!`.
* `SSet.corr.nonempty_action_iso`: a span with legs `f` and `g` acts by `g_! f^*`.
* `SSet.corr.nonempty_baseChange_iso`: base change `g^* f_! ≃ f'_! g'^*` for pullback squares.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Section 3.1.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

namespace corr

variable (hE : IsGeometricSetup C E) {x y z : C _⦋0⦌}

/-- An object of `C` as an object of the correspondences. -/
def vertex (x : C _⦋0⦌) : (corr C E) _⦋0⦌ := (objEquiv hE).symm x

@[simp]
lemma obj_vertex : obj (vertex hE x) = x := (objEquiv hE).apply_symm_apply x

/-- The edge of the correspondences given by a span between two objects of `C`. -/
noncomputable def spanEdge (s : Span E x y) : (corr C E).Edge (vertex hE x) (vertex hE y) :=
  (spanEquiv hE _ _).symm
    { s with
      fst_eq := s.fst_eq.trans (obj_vertex hE).symm
      snd_eq := s.snd_eq.trans (obj_vertex hE).symm }

@[simp]
lemma fstLeg_spanEdge (s : Span E x y) : fstLeg (spanEdge hE s).edge = s.fst :=
  congrArg Span.fst ((spanEquiv hE (vertex hE x) (vertex hE y)).apply_symm_apply _)

@[simp]
lemma sndLeg_spanEdge (s : Span E x y) : sndLeg (spanEdge hE s).edge = s.snd :=
  congrArg Span.snd ((spanEquiv hE (vertex hE x) (vertex hE y)).apply_symm_apply _)

/-- The span `x ⟵ a ⟶ y` given by two edges, the second one in `E`. -/
@[simps]
def Span.ofEdges {a : C _⦋0⦌} (f : C.Edge a x) (g : C.Edge a y) (hg : g.edge ∈ E) :
    Span E x y where
  fst := f.edge
  snd := g.edge
  apex_eq := f.src_eq.trans g.src_eq.symm
  fst_eq := f.tgt_eq
  snd_eq := g.tgt_eq
  mem := hg

/-- The span `y ⟵ x ⟶ x` given by a map `x ⟶ y`. -/
def Span.backward (f : C.Edge x y) : Span E y x :=
  .ofEdges f (Edge.id x) (hE.mem_of_isEquivalence _ (Edge.isEquivalence_id x))

/-- The span `x ⟵ x ⟶ y` given by a map `x ⟶ y` in `E`. -/
def Span.forward (f : C.Edge x y) (hf : f.edge ∈ E) : Span E x y :=
  .ofEdges (Edge.id x) f hf

lemma spanEdge_backward_edge (f : C.Edge x y) :
    (spanEdge hE (.backward hE f)).edge = (contravariant hE).app _ (opObjEquiv.symm f.edge) := by
  refine edge_ext ?_ ?_
  · rw [fstLeg_spanEdge, fstLeg_contravariant, Equiv.apply_symm_apply]
    rfl
  · rw [sndLeg_spanEdge, sndLeg_contravariant, Equiv.apply_symm_apply, f.src_eq]
    rfl

lemma spanEdge_forward_edge (f : C.Edge x y) (hf : f.edge ∈ E) :
    (spanEdge hE (.forward f hf)).edge =
      (covariant E).app _ ⟨f.edge, (hE.mem_wideSubcategory_one_iff _).mpr hf⟩ := by
  refine edge_ext ?_ ?_
  · rw [fstLeg_spanEdge, fstLeg_covariant, f.src_eq]
    rfl
  · rw [sndLeg_spanEdge, sndLeg_covariant]
    rfl

/-- Reversed maps compose in the correspondences. -/
theorem nonempty_compStruct_backward {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) :
    Nonempty (Edge.CompStruct (spanEdge hE (.backward hE g)) (spanEdge hE (.backward hE f))
      (spanEdge hE (.backward hE h))) := by
  let c' := (Edge.CompStruct.opEquiv c).map (contravariant hE)
  have hk {a b : C _⦋0⦌} (k : C.Edge a b) : ((Edge.opEquiv k).map (contravariant hE)).edge =
      (contravariant hE).app _ (opObjEquiv.symm k.edge) := by
    rw [Edge.map_edge, Edge.opEquiv_edge]
  exact ⟨.mk c'.simplex (c'.d₂.trans <| (hk _).trans (spanEdge_backward_edge hE g).symm)
    (c'.d₀.trans <| (hk _).trans (spanEdge_backward_edge hE f).symm)
    (c'.d₁.trans <| (hk _).trans (spanEdge_backward_edge hE h).symm)⟩

/-- Admissible maps compose in the correspondences. -/
theorem nonempty_compStruct_forward {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) (hf : f.edge ∈ E) (hg : g.edge ∈ E) (hh : h.edge ∈ E) :
    Nonempty (Edge.CompStruct (spanEdge hE (.forward f hf)) (spanEdge hE (.forward g hg))
      (spanEdge hE (.forward h hh))) := by
  let c' : (wideSubcategory C E : SSet) _⦋2⦌ := ⟨c.simplex, (hE.mem_wideSubcategory_two_iff _).2
    ⟨by rwa [c.d₂], by rwa [c.d₀]⟩⟩
  refine ⟨.mk ((covariant E).app _ c') ?_ ?_ ?_⟩ <;>
    rw [spanEdge_forward_edge, ← δ_naturality_apply]
  · exact congrArg _ (Subtype.ext c.d₂)
  · exact congrArg _ (Subtype.ext c.d₀)
  · exact congrArg _ (Subtype.ext c.d₁)

/-- A span is a reversed map followed by an admissible map. -/
theorem nonempty_compStruct_span {a : C _⦋0⦌} (f : C.Edge a x) (g : C.Edge a y)
    (hg : g.edge ∈ E) :
    Nonempty (Edge.CompStruct (spanEdge hE (.backward hE f)) (spanEdge hE (.forward g hg))
      (spanEdge hE (.ofEdges f g hg))) := by
  obtain ⟨t, h₂, h₀, h₁, -⟩ := exists_factorization hE (spanEdge hE
    (.ofEdges f g hg)).edge
  refine ⟨.mk t (h₂.trans (.trans ?_ (spanEdge_backward_edge hE f).symm))
    (h₀.trans (.trans ?_ (spanEdge_forward_edge hE g hg).symm)) h₁⟩
  · rw [fstLeg_spanEdge, Span.ofEdges_fst]
  · exact congrArg _ (Subtype.ext (sndLeg_spanEdge hE _))

/-- **Base change in the correspondences**: an admissible map followed by a reversed map is the span
given by a pullback square. -/
theorem nonempty_compStruct_baseChange {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (hf : (square.edgeFst σ 1).edge ∈ E) (hf' : (square.edgeFst σ 0).edge ∈ E) :
    Nonempty (Edge.CompStruct (spanEdge hE (.forward (square.edgeFst σ 1) hf))
      (spanEdge hE (.backward hE (square.edgeSnd σ 1)))
      (spanEdge hE (.ofEdges (square.edgeSnd σ 0) (square.edgeFst σ 0) hf'))) := by
  obtain ⟨t, h₂, h₀, h₁, h₁', -⟩ := exists_baseChange hE hσ hf
  exact ⟨.mk t (h₂.trans (spanEdge_forward_edge hE _ hf).symm)
    (h₀.trans (spanEdge_backward_edge hE _).symm)
    (edge_ext (h₁.trans (fstLeg_spanEdge hE (.ofEdges _ _ hf')).symm)
      (h₁'.trans (sndLeg_spanEdge hE (.ofEdges _ _ hf')).symm))⟩

/-! ### The functors associated to spans -/

section action

variable (hE : IsGeometricSetup C E) {X : SSet.{u}} (p : X ⟶ corr C E) [CoCartesianFibration p]
  {x y z : C _⦋0⦌}

/-- The fibre over an object of `C` of a coCartesian fibration over the correspondences. -/
def fiberObj (x : C _⦋0⦌) : QCat.{u} := ⟨fiber p (vertex hE x), inferInstance⟩

/-- A chosen coCartesian transport along a span. -/
noncomputable def transport (s : Span E x y) : CoCartesianTransport p (spanEdge hE s) :=
  Classical.choice (CoCartesianFibration.nonempty_coCartesianTransport p _)

/-- A chosen functor `D(x) ⟶ D(y)` associated to a span from `x` to `y`. -/
noncomputable def action (s : Span E x y) : fiberObj hE p x ⟶ fiberObj hE p y :=
  ObjectProperty.homMk (transport hE p s).functor

/-- Every coCartesian transport computes the action. -/
theorem nonempty_action_iso_of_transport {s : Span E x y}
    (T : CoCartesianTransport p (spanEdge hE s)) :
    Nonempty (action hE p s ≅ ObjectProperty.homMk T.functor) := by
  obtain ⟨_, hα⟩ := (transport hE p s).exists_isEquivalence T
  exact QCat.nonempty_iso_of_isEquivalence hα

/-- The action is compatible with composition. -/
theorem nonempty_action_comp_iso {s : Span E x y} {t : Span E y z} {r : Span E x z}
    (h : Edge.CompStruct (spanEdge hE s) (spanEdge hE t) (spanEdge hE r)) :
    Nonempty (action hE p s ≫ action hE p t ≅ action hE p r) := by
  have := corr.quasicategory hE
  obtain ⟨_, hα⟩ :=
    CoCartesianTransport.exists_isEquivalence_comp h (transport hE p s) (transport hE p t)
      (transport hE p r)
  exact QCat.nonempty_iso_of_isEquivalence hα

/-- The functor `f^* : D(y) ⟶ D(x)` associated to a map `f : x ⟶ y`. -/
noncomputable def pullbackFunctor (f : C.Edge x y) : fiberObj hE p y ⟶ fiberObj hE p x :=
  action hE p (.backward hE f)

/-- The functor `f_! : D(x) ⟶ D(y)` associated to a map `f : x ⟶ y` in `E`. -/
noncomputable def pushforwardFunctor (f : C.Edge x y) (hf : f.edge ∈ E) :
    fiberObj hE p x ⟶ fiberObj hE p y :=
  action hE p (.forward f hf)

/-- Pullback along the identity is the identity. -/
theorem nonempty_pullbackFunctor_id_iso (x : C _⦋0⦌) :
    Nonempty (pullbackFunctor hE p (Edge.id x) ≅ 𝟙 _) := by
  have := corr.quasicategory hE
  have h : Edge.id (vertex hE x) = spanEdge hE (.backward hE (Edge.id x)) := by
    refine Edge.ext (edge_ext ?_ ?_)
    · rw [fstLeg_spanEdge, fstLeg_id, obj_vertex]
      rfl
    · rw [sndLeg_spanEdge, sndLeg_id, obj_vertex]
      rfl
  obtain ⟨α⟩ := nonempty_action_iso_of_transport hE p
    ((CoCartesianTransport.id (p := p) (vertex hE x)).ofEdgeEq h)
  refine ⟨α ≪≫ eqToIso ?_⟩
  rw [CoCartesianTransport.ofEdgeEq_functor, CoCartesianTransport.id_functor]
  rfl

/-- Pushforward along the identity is the identity. -/
theorem nonempty_pushforwardFunctor_id_iso (x : C _⦋0⦌) (h : (Edge.id x).edge ∈ E) :
    Nonempty (pushforwardFunctor hE p (Edge.id x) h ≅ 𝟙 _) :=
  nonempty_pullbackFunctor_id_iso hE p x

/-- **Functoriality of pullback**: `(g ∘ f)^* ≃ f^* ∘ g^*`. -/
theorem nonempty_pullbackFunctor_comp_iso {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) :
    Nonempty (pullbackFunctor hE p g ≫ pullbackFunctor hE p f ≅ pullbackFunctor hE p h) := by
  obtain ⟨c'⟩ := nonempty_compStruct_backward hE c
  exact nonempty_action_comp_iso hE p c'

/-- **Functoriality of pushforward**: `(g ∘ f)_! ≃ g_! ∘ f_!`. -/
theorem nonempty_pushforwardFunctor_comp_iso {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) (hf : f.edge ∈ E) (hg : g.edge ∈ E) (hh : h.edge ∈ E) :
    Nonempty (pushforwardFunctor hE p f hf ≫ pushforwardFunctor hE p g hg ≅
      pushforwardFunctor hE p h hh) := by
  obtain ⟨c'⟩ := nonempty_compStruct_forward hE c hf hg hh
  exact nonempty_action_comp_iso hE p c'

/-- The functor associated to a span `x ⟵ a ⟶ y` with legs `f` and `g` is `g_! f^*`. -/
theorem nonempty_action_iso {a : C _⦋0⦌} (f : C.Edge a x) (g : C.Edge a y) (hg : g.edge ∈ E) :
    Nonempty (pullbackFunctor hE p f ≫ pushforwardFunctor hE p g hg ≅
      action hE p (.ofEdges f g hg)) := by
  obtain ⟨c⟩ := nonempty_compStruct_span hE f g hg
  exact nonempty_action_comp_iso hE p c

/-- **Base change** for a pullback square, given as a map `σ`, with edges `f : x ⟶ y` in `E`,
`g : y' ⟶ y`, `f' : x' ⟶ y'` and `g' : x' ⟶ x`: one has `g^* f_! ≃ f'_! g'^*`. -/
theorem nonempty_baseChange_iso {x' y' : C _⦋0⦌} {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    {f : C.Edge x y} {g : C.Edge y' y} {f' : C.Edge x' y'} {g' : C.Edge x' x}
    (h₁ : (square.edgeFst σ 1).edge = f.edge) (h₂ : (square.edgeSnd σ 1).edge = g.edge)
    (h₃ : (square.edgeFst σ 0).edge = f'.edge) (h₄ : (square.edgeSnd σ 0).edge = g'.edge)
    (hf : f.edge ∈ E) (hf' : f'.edge ∈ E) :
    Nonempty (pushforwardFunctor hE p f hf ≫ pullbackFunctor hE p g ≅
      pullbackFunctor hE p g' ≫ pushforwardFunctor hE p f' hf') := by
  obtain rfl : square.vertex σ 0 1 = x := by
    rw [← (square.edgeFst σ 1).src_eq, h₁, f.src_eq]
  obtain rfl : square.vertex σ 1 1 = y := by
    rw [← (square.edgeFst σ 1).tgt_eq, h₁, f.tgt_eq]
  obtain rfl : square.vertex σ 1 0 = y' := by
    rw [← (square.edgeSnd σ 1).src_eq, h₂, g.src_eq]
  obtain rfl : square.vertex σ 0 0 = x' := by
    rw [← (square.edgeFst σ 0).src_eq, h₃, f'.src_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₄
  obtain ⟨c⟩ := nonempty_compStruct_baseChange hE hσ hf hf'
  obtain ⟨α⟩ := nonempty_action_comp_iso hE p c
  obtain ⟨β⟩ := nonempty_action_iso hE p (square.edgeSnd σ 0) (square.edgeFst σ 0) hf'
  exact ⟨α ≪≫ β.symm⟩

end action

end corr

end SSet
