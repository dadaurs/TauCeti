/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ArrowPushforward
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberwiseEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerve
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Op
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans

/-!
# A coCartesian fibration is equivalent to the weighted nerve of its strict model

Let `q : X ⟶ N(C)` be a coCartesian fibration over the nerve of a small category. We construct a
functor over `N(C)` from `X` to the weighted nerve of the strict model of `q` which preserves
coCartesian edges and is a categorical equivalence on every fibre.

On vertices it sends `x` over `c` to the functor `c / C ⟶ X` given by `g ↦ g_! x`. More generally we
choose pushforwards `f_! x` for all pairs of a vertex `x` over `c` and an arrow `f : c ⟶ d`,
coherently, by lifting the tautological homotopy from the source to the target of an arrow.

## Main results

* `SSet.arrowPushforward.exists_isArrowPushforward`: pushforwards along arrows, which are constant
  on identities.
* `SSet.strictModel.exists_coCartesianFunctor`: the comparison with the weighted nerve of the strict
  model.

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Functor

namespace SSet

variable {C : Type u} [SmallCategory C] {X : SSet.{u}} (q : X ⟶ nerve C)

namespace arrowPushforward

/-- The tautological homotopy from the source to the target of an arrow. -/
private noncomputable def arrowHomotopy : arrowSource q ⊗ Δ[1] ⟶ nerve C :=
  arrowSourceSnd q ▷ _ ≫ (NatTrans.nerveHomotopy (Arrow.leftToRight (C := C))).h

/-- A coherent choice of pushforwards `f_! x`. -/
private structure Pushforward {q : X ⟶ nerve C} (G : arrowSource q ⟶ X) where
  comp_eq : G ≫ q = arrowSourceSnd q ≫ nerveMap Arrow.rightFunc
  /-- The coCartesian edges `x ⟶ f_! x`. -/
  homotopy : Homotopy (arrowSourceFst q) G
  homotopy_comp : homotopy.h ≫ q = arrowHomotopy q
  isCoCartesian (z) : (homotopy.component z).IsCoCartesian q

private lemma arrowSourceId_arrowHomotopy :
    arrowSourceId q ▷ Δ[1] ≫ arrowHomotopy q = fst _ _ ≫ q := by
  have h : Functor.whiskerLeft idArrow (Arrow.leftToRight (C := C)) = 𝟙 (𝟭 C) := by
    ext c
    rfl
  rw [arrowHomotopy, ← comp_whiskerRight_assoc, arrowSourceId_snd, comp_whiskerRight_assoc,
    ← NatTrans.nerveHomotopy_whiskerLeft_h]
  refine (congrArg (fun η : 𝟭 C ⟶ 𝟭 C ↦ q ▷ Δ[1] ≫ η.nerveHomotopy.h) h).trans ?_
  rw [NatTrans.nerveHomotopy_id_h, whiskerRight_fst_assoc]
  exact congrArg (fst _ _ ≫ ·) (Category.comp_id q)

private lemma exists_pushforward [CoCartesianFibration q] :
    ∃ G : arrowSource q ⟶ X, Nonempty (Pushforward G) ∧ arrowSourceId q ≫ G = 𝟙 X := by
  have : Mono (arrowSourceId q) := mono_of_mono_fac (arrowSourceId_fst q)
  obtain ⟨H, hi, h₀, hq, hc⟩ := CoCartesianFibration.exists_lift_homotopy_extension q
    (arrowSourceId q) (arrowSourceFst q) (arrowHomotopy q) (by
      rw [arrowHomotopy, ι₀_comp_assoc, Homotopy.h₀, pullback.condition]) (fst _ _)
    (by rw [ι₀_fst, arrowSourceId_fst]) (arrowSourceId_arrowHomotopy q).symm fun x ↦ by
      have := quasicategory_of_innerFibration q
      refine ((Edge.isEquivalence_id x).isCoCartesian q).of_edge_eq ?_
      rw [Edge.mk'_edge, CartesianMonoidalCategory.lift_fst]
      exact ((yonedaEquiv_const_one x).trans (Edge.id_edge x).symm).symm
  refine ⟨ι₁ ≫ H, ⟨{
    comp_eq := by rw [Category.assoc, hq, arrowHomotopy, ι₁_comp_assoc, Homotopy.h₁]
    homotopy := .mk' H h₀ rfl
    homotopy_comp := hq
    isCoCartesian z := (hc z).of_edge_eq (by
      rw [Homotopy.component_edge]
      rfl) }⟩, ?_⟩
  rw [← ι₁_comp_assoc, hi, ι₁_fst]

namespace Pushforward

variable {q} {G : arrowSource q ⟶ X}

variable (P : Pushforward G)

include P in
/-- The pushforwards send edges with coCartesian component in `X` to coCartesian edges. -/
private lemma isCoCartesian_map [CoCartesianFibration q] {z z' : (arrowSource q) _⦋0⦌}
    (e : Edge z z')
    (he : (e.map (arrowSourceFst q)).IsCoCartesian q) : (e.map G).IsCoCartesian q :=
  P.homotopy.isCoCartesian_map_right e (P.isCoCartesian _) (P.isCoCartesian _) he

include P in
private lemma isArrowPushforward [CoCartesianFibration q] : IsArrowPushforward q G where
  comp_eq := P.comp_eq
  isCoCartesian e he := by
    have := quasicategory_of_innerFibration q
    exact P.isCoCartesian_map e (((Edge.isEquivalence_id _).isCoCartesian q).of_edge_eq
      ((Edge.id_edge _).trans he.symm))

/-- The strict functors into the strict model given by the pushforwards. -/
private noncomputable abbrev natTrans [CoCartesianFibration q] : overPullback q ⟶ strictModel q :=
  P.isArrowPushforward.toStrictModel

/-- The object `b` as a vertex of the nerve. -/
private def vtx (b : C) : (nerve C) _⦋0⦌ := nerveEquiv.symm b

/-- Evaluation at the identity of `b`. -/
private noncomputable def evalId (q : X ⟶ nerve C) (b : C) :
    (strictModel q).obj b ⟶ fiber q (vtx b) :=
  strictModel.eval q b

/-- The fibre of a weighted nerve. -/
private noncomputable def fibIso (Φ : C ⥤ SSet.{u}) (b : C) :
    (fiber (weightedNerve.π Φ) (vtx b) : SSet) ≅ Φ.obj b :=
  weightedNerve.fiberIso Φ b

private lemma fibIso_inv_ι (Φ : C ⥤ SSet.{u}) (b : C) :
    (fibIso Φ b).inv ≫ (fiber (weightedNerve.π Φ) (vtx b)).ι = weightedNerve.ι Φ b :=
  weightedNerve.fiberIso_inv_ι b

/-- The object `b` over itself. -/
private def overId (b : C) : (nerve (Over b)) _⦋0⦌ := nerveEquiv.symm (Over.mk (𝟙 b))

/-- The functor over `N(C)` to the weighted nerve of the strict model given by the
pushforwards. -/
private noncomputable def coCartesianFunctor [CoCartesianFibration q] :
    CoCartesianFunctor q (weightedNerve.π (strictModel q)) where
  hom := P.isArrowPushforward.functor
  hom_comp := P.isArrowPushforward.functor_π
  isCoCartesian_map e he := P.isArrowPushforward.isCoCartesian_map_functor e fun e' h ↦
    P.isCoCartesian_map e' (he.of_edge_eq h.symm)

/-- The objects of the fibre over `b`, with the identity of `b`. -/
private noncomputable def fiberPair (q : X ⟶ nerve C) (b : C) :
    (fiber q (vtx b) : SSet) ⟶ (overPullback q).obj b :=
  pullback.lift (fiber q (vtx b)).ι (const (overId b)) (by
    rw [fiber.ι_comp, const_comp]
    exact congrArg const (nerve.overForget_app b (overId b)).symm)

private lemma fiberPair_ι (b : C) : (fiber q (vtx b)).ι ≫ toWeightedNerve q =
    fiberPair q b ≫ weightedNerve.ι (overPullback q) b := by
  refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
  let x := (toWeightedNerve q).app _ σ.val
  have hx : x.base = (Functor.const _).obj b := (toWeightedNerve_app_base q σ.val).trans <|
    ConcreteCategory.congr_hom (NatTrans.congr_app (fiber.ι_comp q (vtx b)) (op ⦋n⦌)) σ
  obtain ⟨y, hy⟩ := weightedNerve.exists_ι_app_eq x hx
  refine hy.symm.trans (congrArg _ ?_)
  refine FunctorToTypes.pullback_app_ext ?_ ?_
  · have h := congrArg (fun s : (weightedNerve (overPullback q)) _⦋n⦌ ↦
      (pullback.fst q (nerve.overForget (s.base.obj (Fin.last n)))).app _ (s.fib (Fin.last n))) hy
    have h₁ : (pullback.fst q (nerve.overForget b)).app _ y = X.map (SimplexCategory.subinterval 0
        (Fin.last n) (by simp)).op σ.val :=
      (congrArg _ (weightedNerve.ι_app_fib_last b y).symm).trans <|
        h.trans (fst_toWeightedNerve_app_fib q σ.val (Fin.last n))
    refine (h₁.trans ?_).trans (FunctorToTypes.fst_app_lift_app _ _ _ _).symm
    refine (congrArg (fun k ↦ X.map k.op σ.val)
      (TauCeti.SimplexCategory.subinterval_zero_eq_id _)).trans ?_
    exact ConcreteCategory.congr_hom (X.map_id (op ⦋n⦌)) σ.val
  · have h := congrArg (fun s : (weightedNerve (overPullback q)) _⦋n⦌ ↦
      (⟨s.base.obj (Fin.last n), (pullback.snd q (nerve.overForget (s.base.obj (Fin.last n)))).app _
        (s.fib (Fin.last n))⟩ : Σ b, (nerve (Over b)) _⦋n⦌)) hy
    have h₁ : (⟨b, (pullback.snd q (nerve.overForget b)).app _ y⟩ : Σ b, (nerve (Over b)) _⦋n⦌) =
        ⟨x.base.obj (Fin.last n), x.base.frontOver (Fin.last n)⟩ :=
      (congrArg (fun z ↦ (⟨b, (pullback.snd q (nerve.overForget b)).app _ z⟩ :
        Σ b, (nerve (Over b)) _⦋n⦌)) (weightedNerve.ι_app_fib_last b y).symm).trans <|
      h.trans (congrArg (Sigma.mk _) (snd_toWeightedNerve_app_fib q σ.val (Fin.last n)))
    have h₂ := h₁.trans (congrArg (fun t : ComposableArrows C n ↦
      (⟨t.obj (Fin.last n), t.frontOver (Fin.last n)⟩ : Σ b, (nerve (Over b)) _⦋n⦌)) hx)
    refine (eq_of_heq (Sigma.mk.inj h₂).2).trans
      (Eq.trans ?_ (FunctorToTypes.snd_app_lift_app _ _ _ _).symm)
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (by ext; rfl)

private lemma fiberMap_eval [CoCartesianFibration q] (b : C) :
    P.coCartesianFunctor.fiberMap (vtx b) ≫ (fibIso _ b).hom =
      fiberPair q b ≫ P.natTrans.app b := by
  have h : fiber.map (toWeightedNerve q) (toWeightedNerve_π q) (vtx b) ≫
      (fibIso _ b).hom = fiberPair q b := by
    rw [← cancel_mono (fibIso _ b).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← cancel_mono (fiber (weightedNerve.π (overPullback q)) _).ι, fiber.map_ι,
      Category.assoc, fibIso_inv_ι]
    exact fiberPair_ι b
  have h' : P.coCartesianFunctor.fiberMap (vtx b) =
      fiber.map (toWeightedNerve q ≫ weightedNerve.map P.natTrans)
        (by rw [Category.assoc, weightedNerve.map_π, toWeightedNerve_π]) (vtx b) := by
    rw [← cancel_mono (fiber _ _).ι, fiber.map_ι, fiber.map_ι]
    exact congrArg _ P.isArrowPushforward.functor_def
  rw [h']
  refine (congrArg (· ≫ _) (fiber.map_comp (toWeightedNerve q) (toWeightedNerve_π q)
    (weightedNerve.map P.natTrans) (weightedNerve.map_π _) (vtx b))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (weightedNerve.fiberIso_hom_naturality P.natTrans b)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.natTrans.app b) h)

private lemma fiberPair_fst (b : C) : (fiberPair q b ≫ arrowOverPair q b) ≫ arrowSourceFst q =
    (fiber q (vtx b)).ι := by
  rw [Category.assoc, arrowOverPair_fst]
  exact pullback.lift_fst _ _ _

private lemma fiberPair_arrowHomotopy (b : C) :
    (fiberPair q b ≫ arrowOverPair q b) ▷ Δ[1] ≫ arrowHomotopy q = const (vtx b) := by
  let v : (nerve (Arrow C)) _⦋0⦌ := nerveEquiv.symm (Arrow.mk (𝟙 b ≫ 𝟙 b))
  have hv : (fiberPair q b ≫ arrowOverPair q b) ≫ arrowSourceSnd q = const v := by
    rw [Category.assoc, arrowOverPair_def, Category.assoc, arrowPair_snd,
      CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp,
      CartesianMonoidalCategory.comp_lift_assoc, comp_const]
    refine (congrArg (fun k ↦ CartesianMonoidalCategory.lift _ k ≫ arrowComp b)
      (pullback.lift_snd _ _ _)).trans ?_
    exact lift_const_arrowComp b
  have h : CartesianMonoidalCategory.lift (const v) (𝟙 Δ[1]) ≫
      (NatTrans.nerveHomotopy (Arrow.leftToRight (C := C))).h = const (vtx b) := by
    refine yonedaEquiv.injective ?_
    rw [yonedaEquiv_comp, yonedaEquiv_lift_const_id]
    refine (NatTrans.nerveHomotopy_h_app_verticalEdge _ _).trans ?_
    rw [yonedaEquiv_const_one, Edge.id_edge]
    exact (nerve.edgeMk_edge _).trans ((congrArg ComposableArrows.mk₁
      (Category.id_comp (𝟙 b))).trans (nerve.σ₀_mk₀_eq b).symm)
  rw [arrowHomotopy, ← comp_whiskerRight_assoc, hv]
  refine Eq.trans ?_ ((congrArg (snd _ _ ≫ ·) h).trans (comp_const _ _))
  rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, comp_const, Category.comp_id]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

private lemma exists_homotopy_fiberPair [CoCartesianFibration q] (b : C) :
    ∃ H : Homotopy (𝟙 (fiber q (vtx b) : SSet))
      (fiberPair q b ≫ P.natTrans.app b ≫ evalId q b),
        ∀ x, (H.component x).IsEquivalence := by
  have hq : ((fiberPair q b ≫ arrowOverPair q b) ▷ Δ[1] ≫ P.homotopy.h) ≫ q =
      const (vtx b) := by
    rw [Category.assoc, P.homotopy_comp]
    exact fiberPair_arrowHomotopy b
  let H : Homotopy (𝟙 (fiber q (vtx b) : SSet))
      (fiberPair q b ≫ P.natTrans.app b ≫ evalId q b) := .mk' (fiber.lift _ q _ hq)
    (by
      rw [← cancel_mono (fiber q (vtx b)).ι, Category.assoc, fiber.lift_ι,
        ι₀_comp_assoc, Homotopy.h₀, Category.id_comp]
      exact fiberPair_fst b)
    (by
      rw [← cancel_mono (fiber q (vtx b)).ι, Category.assoc, fiber.lift_ι,
        ι₁_comp_assoc, Homotopy.h₁, Category.assoc]
      exact (congrArg (fiberPair q b ≫ ·) (P.isArrowPushforward.toStrictModel_app_eval_ι b)).symm)
  refine ⟨H, fun x ↦ Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := q)
    ((P.isCoCartesian ((fiberPair q b ≫ arrowOverPair q b).app _ x)).of_edge_eq ?_)⟩
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    Category.assoc]
  refine congrArg yonedaEquiv ?_
  have h : H.h ≫ (fiber q (vtx b)).ι =
    (fiberPair q b ≫ arrowOverPair q b) ▷ Δ[1] ≫ P.homotopy.h := fiber.lift_ι _ _ _ _
  rw [h, lift_whiskerRight_assoc, const_comp]

private lemma isCategoricalEquivalence_fiberMap [CoCartesianFibration q] (s : (nerve C) _⦋0⦌) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber q s, inferInstance⟩)
      (Y := ⟨fiber (weightedNerve.π (strictModel q)) s, inferInstance⟩)
      (ObjectProperty.homMk (P.coCartesianFunctor.fiberMap s)) := by
  obtain ⟨b, rfl⟩ : ∃ b, vtx b = s := nerveEquiv.symm.surjective s
  obtain ⟨H, hH⟩ := P.exists_homotopy_fiberPair b
  obtain ⟨α, hα⟩ := EquivalentFunctors.iff_exists_edge.1 (.of_homotopy H hH)
  let A : QCat.{u} := ⟨fiber q (vtx b), inferInstance⟩
  let B : QCat.{u} := ⟨fiber (weightedNerve.π (strictModel q)) (vtx b), inferInstance⟩
  let D : QCat.{u} := ⟨coCartesianLifts q (nerveMap (Under.forget b)), inferInstance⟩
  let f : A ⟶ B := ObjectProperty.homMk (P.coCartesianFunctor.fiberMap (vtx b))
  let i : B ⟶ D := ObjectProperty.homMk (fibIso (strictModel q) b).hom
  let e : D ⟶ A := ObjectProperty.homMk (evalId q b)
  have he : QCat.IsCategoricalEquivalence e := .of_rlp_monomorphisms (strictModel.rlp_eval q b)
  have hi : QCat.IsCategoricalEquivalence i :=
    .of_rlp_monomorphisms (p := i) fun _ _ _ _ ↦ inferInstanceAs
      (HasLiftingProperty _ (fibIso (strictModel q) b).hom)
  let g : A ⟶ A :=
    ObjectProperty.homMk (fiberPair q b ≫ P.natTrans.app b ≫ evalId q b)
  obtain ⟨j⟩ := QCat.nonempty_iso_of_isEquivalence (f := 𝟙 A) (g := g) hα
  have hg : QCat.IsCategoricalEquivalence (f ≫ i ≫ e) := by
    have h : f ≫ i ≫ e = g := by
      ext1
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ evalId q b) (P.fiberMap_eval b)).trans (Category.assoc _ _ _))
    exact h ▸ .of_iso j (.id A)
  exact .of_comp_right (hi.comp he) hg

end Pushforward

end arrowPushforward

public section

/-- **Pushforwards along arrows exist.** They can be chosen to be constant on identities, and the
functor to the weighted nerve of the strict model which they define is a categorical equivalence on
the fibres. -/
theorem arrowPushforward.exists_isArrowPushforward [CoCartesianFibration q] :
    ∃ (T : arrowSource q ⟶ X) (hT : IsArrowPushforward q T) (_ : arrowSourceId q ≫ T = 𝟙 X)
      (F : CoCartesianFunctor q (weightedNerve.π (strictModel q))),
        F.hom = hT.functor ∧ F.IsFiberwiseEquivalence := by
  obtain ⟨G, ⟨P⟩, hG⟩ := arrowPushforward.exists_pushforward q
  exact ⟨G, P.isArrowPushforward, hG, P.coCartesianFunctor, rfl,
    P.isCategoricalEquivalence_fiberMap⟩

/-- **A coCartesian fibration over the nerve of a category is equivalent to the weighted nerve of
its strict model**: there is a functor over the base which preserves coCartesian edges and is a
categorical equivalence on the fibres. -/
theorem strictModel.exists_coCartesianFunctor [CoCartesianFibration q] :
    ∃ F : CoCartesianFunctor q (weightedNerve.π (strictModel q)), F.IsFiberwiseEquivalence := by
  obtain ⟨-, -, -, F, -, hF⟩ := arrowPushforward.exists_isArrowPushforward q
  exact ⟨F, hF⟩

end

end SSet
