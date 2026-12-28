/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardFamily
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforwardAction
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MultinerveAxis
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.PushforwardHypotheses
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyInvariance
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.ExceptionalPushforward
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MultigridUnfurling
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingAction

/-!
# Construction of functors on correspondences from pullback functors

Let `C` be a quasicategory with pullbacks and `E` a geometric setup on `C`. Let `I` and `P` be
geometric setups contained in `E` such that every edge in `E` is an edge in `I` followed by an edge
in `P`, and every edge in `P ∩ I` is truncated.

Let `p : X ⟶ C` be a Cartesian fibration, with fibres `D(c)` and pullback functors `f^*`. Suppose
that `f^*` has a left adjoint `f_!` for `f` in `I`, that it has a right adjoint `f_*` for `f` in
`P`, and that these satisfy base change and commute with each other. We construct a coCartesian
fibration over `corr C E` with fibres `D(c)`, on which a reversed edge `f` acts by `f^*`, an edge in
`I` by `f_!` and an edge in `P` by `f_*`.

The construction has two steps. The unfurling of `p` over `corr C I` takes care of the left
adjoints. Its extension from `corr C I` to `corr C E` combines the passage to right adjoints on the
cartesian multinerve with the gluing theorem of Liu and Zheng. A single family of equivalences
between the fibres is compatible with all three kinds of functors.

## Main results

* `SSet.HasProperPushforward.exists_extension`: the extension from `corr C I` to `corr C E`.
* `SSet.HasExceptionalPushforward.exists_coCartesianFibration_corr`: the construction for `p`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Theorem 5.4.
* L. Mann, *A p-Adic 6-Functor Formalism in Rigid-Analytic Geometry*, arXiv:2206.02022,
  Proposition A.5.10.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory TauCeti Opposite

namespace SSet

open corr

variable {C : SSet.{u}} [Quasicategory C] {P I E : Set (C _⦋1⦌)}

/-- **Extension of functors on correspondences.** Let `q` be a coCartesian fibration over `corr C I`
whose pullback functors along the edges in `P` have right adjoints, which satisfy base change and
commute with the functors for `I`. Then there is a coCartesian fibration `π` over `corr C E` and a
family of equivalences `e` between the fibres of `q` and `π` which is compatible with the functors
for edges in `I` and with the functors for reversed edges, and under which an edge in `P` acts on
the fibres of `π` by the right adjoint of the pullback functor. The families of objects `u` and `v`
lie over the source and the target of the edge. -/
theorem HasProperPushforward.exists_extension {U : SSet.{u}} (hC : IsGeometricSetup C Set.univ)
    (hE : IsGeometricSetup C E) (hP : IsGeometricSetup C P) (hI : IsGeometricSetup C I)
    (hPE : P ⊆ E) (hIE : I ⊆ E) (htr : ∀ e ∈ P ∩ I, ∃ l, e ∈ truncatedEdges C l)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ I ∧ p.edge ∈ P)
    {q : U ⟶ corr C I} [CoCartesianFibration q] (H : HasProperPushforward hI q P) :
    ∃ (Y : SSet.{u}) (π : Y ⟶ corr C E) (_ : CoCartesianFibration π)
      (e : ∀ c : C _⦋0⦌, (fiber q ((objEquiv hI).symm c) : SSet) ⟶
        (fiber π ((objEquiv hE).symm c) : SSet)),
      (∀ c, QCat.IsCategoricalEquivalence
        (X := ⟨(fiber q ((objEquiv hI).symm c) : SSet), inferInstance⟩)
        (Y := ⟨(fiber π ((objEquiv hE).symm c) : SSet), inferInstance⟩)
        (ObjectProperty.homMk (e c))) ∧
      (∀ {A : SSet.{u}} (f : C _⦋1⦌) (hf : f ∈ I)
        (u : A ⟶ (fiber q ((objEquiv hI).symm (C.δ 1 f)) : SSet))
        (v : A ⟶ (fiber q ((objEquiv hI).symm (C.δ 0 f)) : SSet)),
        IsPushforward q (covariantEdge hI hf) (u ≫ (fiber q _).ι) (v ≫ (fiber q _).ι) →
        IsPushforward π (covariantEdge hE (hIE hf)) (u ≫ e _ ≫ (fiber π _).ι)
          (v ≫ e _ ≫ (fiber π _).ι)) ∧
      (∀ {A : SSet.{u}} (f : C _⦋1⦌)
        (u : A ⟶ (fiber q ((objEquiv hI).symm (C.δ 1 f)) : SSet))
        (v : A ⟶ (fiber q ((objEquiv hI).symm (C.δ 0 f)) : SSet)),
        IsPushforward q (contravariantEdge hI f) (v ≫ (fiber q _).ι) (u ≫ (fiber q _).ι) →
        IsPushforward π (contravariantEdge hE f) (v ≫ e _ ≫ (fiber π _).ι)
          (u ≫ e _ ≫ (fiber π _).ι)) ∧
      (∀ {A : SSet.{u}} (f : C _⦋1⦌) (hf : f ∈ P)
        (u : A ⟶ (fiber q ((objEquiv hI).symm (C.δ 1 f)) : SSet))
        (v : A ⟶ (fiber q ((objEquiv hI).symm (C.δ 0 f)) : SSet)),
        IsPullbackFamily q (contravariantEdge hI f) (v ≫ (fiber q _).ι) (u ≫ (fiber q _).ι) →
        IsPushforward π (covariantEdge hE (hPE hf)) (u ≫ e _ ≫ (fiber π _).ι)
          (v ≫ e _ ≫ (fiber π _).ι)) := by
  have := corr.quasicategory hI
  have := corr.quasicategory hE
  have h (i : Option (Option PUnit.{u + 1})) :
      IsBaseChangeStable (i.elim P fun j ↦ j.elim I fun _ ↦ (Set.univ : Set (C _⦋1⦌))) := by
    rcases i with _ | _ | _
    exacts [hP.toIsBaseChangeStable, hI.toIsBaseChangeStable, hC.toIsBaseChangeStable]
  let g := multigridTwistedArrow P I fun _ : PUnit.{u + 1} ↦ (Set.univ : Set (C _⦋1⦌))
  have hg : IsUnfurlable q g := H.isUnfurlable
  have : CoCartesianFibration (unfurling.proj q g) := H.coCartesianFibration_proj
  let j := multinerveToCorr hC hE hPE hIE
  obtain ⟨Y, π, hπ, hY⟩ := CoCartesianFibration.exists_of_weakCategoricalEquivalences
    (j := j) (weakCategoricalEquivalences_multinerveToCorr hC hE hPE hIE hP hI htr hfac)
    (unfurling.proj q g)
  have sq := IsPullback.of_hasPullback π j
  have := CoCartesianFibration.of_isPullback sq
  obtain ⟨F, hF⟩ := hY sq
  let x (c : C _⦋0⦌) : (factorizationMultinerve C P I) _⦋0⦌ := cartesianMultinerve.vertex h none c
  have hx (c) : base g (x c) = (objEquiv hI).symm c := base_multigridTwistedArrow_vertex h hI _ c
  let e₁ (c) := unfurling.fiberMapOfEq q g (hx c)
  let e₂ (c) := fiber.map F hF.comp (x c)
  let e₃ (c) : (fiber (pullback.snd π j) (x c) : SSet) ≅ (fiber π ((objEquiv hE).symm c) : SSet) :=
    fiber.isoOfIsPullbackOfEq sq (multinerveToCorr_vertex h hC hE hPE hIE none c)
  let e (c) := e₁ c ≫ e₂ c ≫ (e₃ c).hom
  have he (c) : e c ≫ (fiber π _).ι =
      (e₁ c ≫ (fiber (unfurling.proj q g) _).ι) ≫ F ≫ pullback.fst π j := by
    simp only [e, e₂, e₃, Category.assoc, fiber.isoOfIsPullbackOfEq_hom_ι, fiber.map_ι_assoc]
  -- The actions of the unfurling are those of `π`.
  have key {A : SSet.{u}} {t : (factorizationMultinerve C P I) _⦋1⦌} {f : (corr C E) _⦋1⦌}
      (hf : j.app _ t = f) {c d : C _⦋0⦌} {u : A ⟶ (fiber q ((objEquiv hI).symm c) : SSet)}
      {v : A ⟶ (fiber q ((objEquiv hI).symm d) : SSet)}
      (huv : IsPushforward (unfurling.proj q g) t (u ≫ e₁ c ≫ (fiber (unfurling.proj q g) _).ι)
        (v ≫ e₁ d ≫ (fiber (unfurling.proj q g) _).ι)) :
      IsPushforward π f (u ≫ e c ≫ (fiber π _).ι) (v ≫ e d ≫ (fiber π _).ι) := by
    subst hf
    have := huv.map (p' := π) (F := F ≫ pullback.fst π j) (b := j)
      (by rw [Category.assoc, sq.w, reassoc_of% hF.comp]) fun {x y} f hf ↦
        ((Edge.isCoCartesian_map_iff_of_isPullback sq _).2
          (hF.isCoCartesian_map f hf)).of_edge_eq rfl
    simpa only [he, Category.assoc] using this
  refine ⟨Y, π, hπ, e, fun c ↦ ?_, fun f hf u v huv ↦ ?_, fun f u v huv ↦ ?_,
    fun f hf u v huv ↦ ?_⟩
  · let e₃' : (⟨(fiber (pullback.snd π j) (x c) : SSet), inferInstance⟩ : QCat) ≅
        ⟨(fiber π ((objEquiv hE).symm c) : SSet), inferInstance⟩ := ObjectProperty.isoMk _ (e₃ c)
    exact (unfurling.isCategoricalEquivalence_fiberMapOfEq (hx c)).comp
      ((hF.isCategoricalEquivalence_fiberMap (x c)).comp (.of_isIso e₃'.hom))
  · refine key (multinerveToCorr_axisEdge_some_none h hC hE hPE hIE hf) ?_
    exact unfurling.isPushforward_of_eq hg (cartesianMultinerve.δ_axisEdge ..)
      (cartesianMultinerve.δ_axisEdge ..) (hx _) (hx _) (left_diagram_axisEdge_some_none h hI hf)
      (right_diagram_axisEdge_some_none h hI hf) (.refl _ (by simp [fiber.ι_comp])) huv
  · refine key (multinerveToCorr_reversedAxisEdge h hC hE hPE hIE f) ?_
    exact unfurling.isPushforward_of_eq hg (cartesianMultinerve.δ_reversedAxisEdge ..)
      (cartesianMultinerve.δ_reversedAxisEdge ..) (hx _) (hx _)
      (left_diagram_reversedAxisEdge h hI ⟨⟩ (Set.mem_univ f))
      (right_diagram_reversedAxisEdge h hI ⟨⟩ (Set.mem_univ f))
      (.refl _ (by simp [fiber.ι_comp])) huv
  · refine key (multinerveToCorr_axisEdge_none h hC hE hPE hIE hf) ?_
    exact unfurling.isPushforward_of_eq hg (cartesianMultinerve.δ_axisEdge ..)
      (cartesianMultinerve.δ_axisEdge ..) (hx _) (hx _) (left_diagram_axisEdge_none h hI hf)
      (right_diagram_axisEdge_none h hI hf) huv (.refl _ (by simp [fiber.ι_comp]))

/-- **The construction theorem.** Let `p : X ⟶ C` be a Cartesian fibration whose pullback functors
have left adjoints along `I` and right adjoints along `P`, which satisfy base change and commute
with each other. Then there is a coCartesian fibration `π` over `corr C E` and a family of
equivalences `e` between the fibres of `p` and `π` with the following properties, where the families
of objects `u` and `v` lie over the source and the target of an edge `f` of `C`.

* If `u` is the pullback of `v` along `f`, the reversed edge `f` sends `v` to `u`.
* If `f` lies in `I` and `v` is the pushforward `f_! u`, the edge `f` sends `u` to `v`.
* If `f` lies in `P` and `v` is the value `f_* u` of the right adjoint, the edge `f` sends `u` to
  `v`. That `v` is this value is expressed by a Cartesian edge of the unfurling of `p` over the
  reversed edge `f`. -/
theorem HasExceptionalPushforward.exists_coCartesianFibration_corr {X : SSet.{u}}
    (hC : IsGeometricSetup C Set.univ) (hE : IsGeometricSetup C E) (hP : IsGeometricSetup C P)
    (hI : IsGeometricSetup C I) (hPE : P ⊆ E) (hIE : I ⊆ E)
    (htr : ∀ e ∈ P ∩ I, ∃ l, e ∈ truncatedEdges C l)
    (hfac : ∀ ⦃x z : C _⦋0⦌⦄ (m : C.Edge x z), m.edge ∈ E → ∃ (y : C _⦋0⦌) (q : C.Edge x y)
      (p : C.Edge y z), Nonempty (Edge.CompStruct q p m) ∧ q.edge ∈ I ∧ p.edge ∈ P)
    {p : X ⟶ C} [CartesianFibration p] (H : HasExceptionalPushforward p I)
    (H' : HasProperPushforward hI (unfurlProj p I) P) :
    ∃ (Y : SSet.{u}) (π : Y ⟶ corr C E) (_ : CoCartesianFibration π)
      (e : ∀ c : C _⦋0⦌, (fiber p c : SSet) ⟶ (fiber π ((objEquiv hE).symm c) : SSet)),
      (∀ c, QCat.IsCategoricalEquivalence (X := ⟨(fiber p c : SSet), inferInstance⟩)
        (Y := ⟨(fiber π ((objEquiv hE).symm c) : SSet), inferInstance⟩)
        (ObjectProperty.homMk (e c))) ∧
      ∀ {A : SSet.{u}} (f : C _⦋1⦌) (u : A ⟶ (fiber p (C.δ 1 f) : SSet))
        (v : A ⟶ (fiber p (C.δ 0 f) : SSet)),
        (IsPullbackFamily p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
          IsPushforward π (contravariantEdge hE f) (v ≫ e _ ≫ (fiber π _).ι)
            (u ≫ e _ ≫ (fiber π _).ι)) ∧
        (∀ hf : f ∈ I, IsPushforward p f (u ≫ (fiber p _).ι) (v ≫ (fiber p _).ι) →
          IsPushforward π (covariantEdge hE (hIE hf)) (u ≫ e _ ≫ (fiber π _).ι)
            (v ≫ e _ ≫ (fiber π _).ι)) ∧
        (∀ hf : f ∈ P, IsPullbackFamily (unfurlProj p I) (contravariantEdge hI f)
            (v ≫ unfurlFiberMap p hI _ ≫ (fiber _ _).ι)
            (u ≫ unfurlFiberMap p hI _ ≫ (fiber _ _).ι) →
          IsPushforward π (covariantEdge hE (hPE hf)) (u ≫ e _ ≫ (fiber π _).ι)
            (v ≫ e _ ≫ (fiber π _).ι)) := by
  have := corr.quasicategory hI
  have := corr.quasicategory hE
  have := H.coCartesianFibration_unfurlProj
  obtain ⟨Y, π, hπ, e, he, he₁, he₂, he₃⟩ :=
    H'.exists_extension hC hE hP hI hPE hIE htr hfac
  refine ⟨Y, π, hπ, fun c ↦ unfurlFiberMap p hI c ≫ e c, fun c ↦
    (isCategoricalEquivalence_unfurlFiberMap p hI c).comp (he c), fun f u v ↦
      ⟨fun h ↦ ?_, fun hf h ↦ ?_, fun hf h ↦ ?_⟩⟩
  · simpa only [Category.assoc] using he₂ f (u ≫ unfurlFiberMap p hI _)
      (v ≫ unfurlFiberMap p hI _)
      (by simpa only [Category.assoc] using H.isPushforward_contravariantEdge hI f h)
  · simpa only [Category.assoc] using he₁ f hf (u ≫ unfurlFiberMap p hI _)
      (v ≫ unfurlFiberMap p hI _)
      (by simpa only [Category.assoc] using H.isPushforward_covariantEdge hI hf h)
  · simpa only [Category.assoc] using he₃ f hf (u ≫ unfurlFiberMap p hI _)
      (v ≫ unfurlFiberMap p hI _) (by simpa only [Category.assoc] using h)

end SSet
