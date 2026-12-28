/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Transport
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.CoCartesianFibration
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.CommAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.InfinityOperad
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.TransportComposition
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Factorization
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory

/-!
# Three-functor formalisms

Let `(C, E)` be a geometric setup. A *three-functor formalism* on `(C, E)` is a lax symmetric
monoidal functor from the correspondences `Corr(C, E)` to the `∞`-category of `∞`-categories with
its products. Equivalently, it is a functor from `Corr(C, E)^⊗` to `Cat∞` which satisfies the Segal
condition, or a coCartesian fibration of `∞`-operads over `Corr(C, E)^⊗`. The last form does not
mention `Cat∞`, and it is our definition (`SSet.ThreeFunctorFormalism`).

The fibre `D(x)` over an object `x` of `C` is the `∞`-category of sheaves on `x`. A map `f : x ⟶ y`
of `C` gives the correspondence `y ⟵ x ⟶ x` and the pullback functor `f^* : D(y) ⟶ D(x)`. If `f` is
in `E`, the correspondence `x ⟵ x ⟶ y` gives the exceptional pushforward `f_! : D(x) ⟶ D(y)`. The
object `x` is a commutative algebra in `Corr(C, E)^⊗`, so `D(x)` is a symmetric monoidal
quasicategory.

## Main definitions

* `SSet.ThreeFunctorFormalism hE`: three-functor formalisms on `(C, E)`.
* `SSet.ThreeFunctorFormalism.obj`: the quasicategory `D(x)`.
* `SSet.ThreeFunctorFormalism.pullback`, `SSet.ThreeFunctorFormalism.exceptionalPushforward`: the
  functors `f^*` and `f_!`.
* `SSet.ThreeFunctorFormalism.monoidal`: the symmetric monoidal structure of `D(x)`.

## Main results

* `SSet.ThreeFunctorFormalism.nonempty_pullback_comp_iso`,
  `SSet.ThreeFunctorFormalism.nonempty_exceptionalPushforward_comp_iso`: the functors `f^*` and `f_!`
  are functorial in `f`.
* `SSet.ThreeFunctorFormalism.nonempty_baseChange_iso`: base change `g^* f_! ≃ f'_! g'^*`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Section 3.1.
* J. Lurie, *Higher Algebra*, Propositions 2.1.2.12 and 2.4.2.5.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TauCeti

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

/-- A **three-functor formalism** on the geometric setup `(C, E)`: a coCartesian fibration of
`∞`-operads over `Corr(C, E)^⊗`. It is the unstraightening of a lax symmetric monoidal functor from
`Corr(C, E)` to `∞`-categories. -/
structure ThreeFunctorFormalism (hE : IsGeometricSetup C E) where
  /-- The total simplicial set. -/
  total : SSet.{u}
  /-- The projection to the correspondences of tuples. -/
  proj : total ⟶ corrOperad C E
  /-- The projection is a coCartesian fibration which satisfies the Segal condition. -/
  operadicCoCartesianFibration :
    haveI := corrOperad.infinityOperad hE
    OperadicCoCartesianFibration (corrOperad.proj C E) proj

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

end corr

/-- The correspondences in `C` as correspondences of tuples of length one. -/
def corrOperad.ofCorr (E : Set (C _⦋1⦌)) : corr C E ⟶ corrOperad C E :=
  corr.map (tuple.isGeometricSetupHom_diagonalAt E (ComposableArrows.mk₀ (op (FinPointed.mk 1))))

namespace ThreeFunctorFormalism

variable {hE : IsGeometricSetup C E} (D : ThreeFunctorFormalism hE)

instance : CoCartesianFibration D.proj :=
  haveI := corrOperad.infinityOperad hE
  D.operadicCoCartesianFibration.toCoCartesianFibration

/-! ### The functor to quasicategories -/

/-- The fibre of a three-functor formalism over a tuple of objects. -/
noncomputable def fiberObj (a : (corrOperad C E) _⦋0⦌) : QCat.{u} := ⟨fiber D.proj a, inferInstance⟩

/-- A chosen coCartesian transport along a correspondence of tuples. -/
noncomputable def transport {a b : (corrOperad C E) _⦋0⦌} (e : (corrOperad C E).Edge a b) :
    CoCartesianTransport D.proj e :=
  Classical.choice (CoCartesianFibration.nonempty_coCartesianTransport D.proj e)

/-- A chosen functor between the fibres of a three-functor formalism associated to a correspondence
of tuples. -/
noncomputable def action {a b : (corrOperad C E) _⦋0⦌} (e : (corrOperad C E).Edge a b) :
    D.fiberObj a ⟶ D.fiberObj b :=
  ObjectProperty.homMk (D.transport e).functor

section

variable {a b c : (corrOperad C E) _⦋0⦌}

/-- Every coCartesian transport computes the action. -/
theorem nonempty_action_iso {e : (corrOperad C E).Edge a b} (T : CoCartesianTransport D.proj e) :
    Nonempty (D.action e ≅ ObjectProperty.homMk T.functor) := by
  obtain ⟨_, hα⟩ := (D.transport e).exists_isEquivalence T
  exact QCat.nonempty_iso_of_isEquivalence hα

/-- The action of a degenerate edge is the identity. -/
theorem nonempty_action_id_iso : Nonempty (D.action (Edge.id a) ≅ 𝟙 _) :=
  haveI := corrOperad.quasicategory hE
  D.nonempty_action_iso (.id D.proj a)

/-- The action is compatible with composition. -/
theorem nonempty_action_comp_iso {e : (corrOperad C E).Edge a b} {e' : (corrOperad C E).Edge b c}
    {e'' : (corrOperad C E).Edge a c} (h : Edge.CompStruct e e' e'') :
    Nonempty (D.action e ≫ D.action e' ≅ D.action e'') := by
  have := corrOperad.quasicategory hE
  obtain ⟨_, hα⟩ := (D.transport e).exists_isEquivalence_comp (D.transport e') (D.transport e'') h
  exact QCat.nonempty_iso_of_isEquivalence hα

end

variable {x y z : C _⦋0⦌}

/-- The quasicategory `D(x)` of sheaves on an object `x`. -/
noncomputable def obj (x : C _⦋0⦌) : QCat.{u} :=
  D.fiberObj ((corrOperad.ofCorr E).app _ (corr.vertex hE x))

/-- The functor `D(x) ⟶ D(y)` associated to a span from `x` to `y`. -/
noncomputable def map (s : corr.Span E x y) : D.obj x ⟶ D.obj y :=
  D.action ((corr.spanEdge hE s).map (corrOperad.ofCorr E))

/-- The **pullback** functor `f^* : D(y) ⟶ D(x)` along a map `f : x ⟶ y`. -/
noncomputable def pullback (f : C.Edge x y) : D.obj y ⟶ D.obj x := D.map (.backward hE f)

/-- The **exceptional pushforward** functor `f_! : D(x) ⟶ D(y)` along a map `f : x ⟶ y` in `E`. -/
noncomputable def exceptionalPushforward (f : C.Edge x y) (hf : f.edge ∈ E) : D.obj x ⟶ D.obj y :=
  D.map (.forward f hf)

/-- **Functoriality of pullback**: `(g ∘ f)^* ≃ f^* ∘ g^*`. -/
theorem nonempty_pullback_comp_iso {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) :
    Nonempty (D.pullback g ≫ D.pullback f ≅ D.pullback h) := by
  obtain ⟨c'⟩ := corr.nonempty_compStruct_backward hE c
  exact D.nonempty_action_comp_iso (c'.map _)

/-- **Functoriality of exceptional pushforward**: `(g ∘ f)_! ≃ g_! ∘ f_!`. -/
theorem nonempty_exceptionalPushforward_comp_iso {f : C.Edge x y} {g : C.Edge y z} {h : C.Edge x z}
    (c : Edge.CompStruct f g h) (hf : f.edge ∈ E) (hg : g.edge ∈ E) (hh : h.edge ∈ E) :
    Nonempty (D.exceptionalPushforward f hf ≫ D.exceptionalPushforward g hg ≅
      D.exceptionalPushforward h hh) := by
  obtain ⟨c'⟩ := corr.nonempty_compStruct_forward hE c hf hg hh
  exact D.nonempty_action_comp_iso (c'.map _)

/-- The functor associated to a span `x ⟵ a ⟶ y` is `g_! f^*`. -/
theorem nonempty_map_iso {a : C _⦋0⦌} (f : C.Edge a x) (g : C.Edge a y) (hg : g.edge ∈ E) :
    Nonempty (D.pullback f ≫ D.exceptionalPushforward g hg ≅
      D.map (.ofEdges f g hg)) := by
  obtain ⟨c⟩ := corr.nonempty_compStruct_span hE f g hg
  exact D.nonempty_action_comp_iso (c.map _)

/-- **Proper base change**: for a pullback square with edges `f : x ⟶ y` in `E`, `g : y' ⟶ y`,
`f' : x' ⟶ y'` and `g' : x' ⟶ x`, one has `g^* f_! ≃ f'_! g'^*`. -/
theorem nonempty_baseChange_iso {σ : Δ[1] ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    (hf : (square.edgeFst σ 1).edge ∈ E) (hf' : (square.edgeFst σ 0).edge ∈ E) :
    Nonempty (D.exceptionalPushforward (square.edgeFst σ 1) hf ≫
        D.pullback (square.edgeSnd σ 1) ≅
      D.pullback (square.edgeSnd σ 0) ≫ D.exceptionalPushforward (square.edgeFst σ 0) hf') := by
  obtain ⟨c⟩ := corr.nonempty_compStruct_baseChange hE hσ hf hf'
  obtain ⟨α⟩ := D.nonempty_action_comp_iso (c.map (corrOperad.ofCorr E))
  obtain ⟨β⟩ := D.nonempty_map_iso (square.edgeSnd σ 0) (square.edgeFst σ 0) hf'
  exact ⟨α ≪≫ β.symm⟩

end ThreeFunctorFormalism

end SSet
