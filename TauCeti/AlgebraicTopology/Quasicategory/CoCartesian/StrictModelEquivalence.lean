/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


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

/-- Pairs of an object of `X` and an arrow out of its image. -/
private noncomputable abbrev source : SSet.{u} := pullback q (nerveMap (Arrow.leftFunc (C := C)))

/-- The composite of arrows into and out of `b`. -/
private def compFunctor (b : C) : Under b × Over b ⥤ Arrow C where
  obj p := Arrow.mk (p.2.hom ≫ p.1.hom)
  map f := Arrow.homMk f.2.left f.1.right

private lemma arrowHomMk_eq {X Y X' Y' : C} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'} (hf : f = f')
    (hg : g = g') {u : X ⟶ X'} {v : Y ⟶ Y'} (w : u ≫ g = f ≫ v) (w' : u ≫ g' = f' ≫ v) :
    (Arrow.homMk u v w : Arrow.mk f ⟶ Arrow.mk g) =
      eqToHom (congrArg Arrow.mk hf) ≫ (Arrow.homMk u v w' : Arrow.mk f' ⟶ Arrow.mk g') ≫
        eqToHom (congrArg Arrow.mk hg).symm := by
  subst hf hg
  simp

private lemma compFunctor_naturality {b b' : C} (f : b ⟶ b') :
    (Under.map f).prod (𝟭 (Over b)) ⋙ compFunctor b =
      (𝟭 (Under b')).prod (Over.map f) ⋙ compFunctor b' :=
  CategoryTheory.Functor.ext (fun _ ↦ congrArg Arrow.mk (Category.assoc _ _ _).symm)
    fun _ _ _ ↦ arrowHomMk_eq (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm _ _

/-- The composite of strings of arrows into and out of `b`. -/
private def comp (b : C) : nerve (Under b) ⊗ nerve (Over b) ⟶ nerve (Arrow C) where
  app _ := ↾fun p ↦ Functor.prod' p.1 p.2 ⋙ compFunctor b
  naturality _ _ _ := rfl

private lemma comp_left (b : C) :
    comp b ≫ nerveMap Arrow.leftFunc = snd _ _ ≫ nerve.overForget b := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  exact (nerve.overForget_app b p.2).symm

private lemma comp_right (b : C) :
    comp b ≫ nerveMap Arrow.rightFunc = fst _ _ ≫ nerveMap (Under.forget b) := rfl

private lemma comp_naturality {b b' : C} (f : b ⟶ b') :
    nerveMap (Under.map f) ▷ _ ≫ comp b = _ ◁ nerveMap (Over.map f) ≫ comp b' := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  exact congrArg (Functor.prod' p.1 p.2 ⋙ ·) (compFunctor_naturality f)

/-- The object of `X` in a pair. -/
private noncomputable abbrev sourceFst : source q ⟶ X := pullback.fst _ _

/-- The arrow in a pair. -/
private noncomputable abbrev sourceSnd : source q ⟶ nerve (Arrow C) := pullback.snd _ _

/-- The pair of `x` and the composite of an arrow `q x ⟶ b` with an arrow `b ⟶ d`. -/
private noncomputable def pair (b : C) : nerve (Under b) ⊗ (overPullback q).obj b ⟶ source q :=
  pullback.lift (snd _ _ ≫ pullback.fst _ _) (_ ◁ pullback.snd _ _ ≫ comp b) (by
    rw [Category.assoc, Category.assoc, comp_left, whiskerLeft_snd_assoc, pullback.condition])

private lemma pair_fst (b : C) : pair q b ≫ sourceFst q =
    snd _ ((overPullback q).obj b) ≫ pullback.fst q (nerve.overForget b) :=
  pullback.lift_fst _ _ _

private lemma pair_snd (b : C) : pair q b ≫ sourceSnd q =
    _ ◁ pullback.snd q (nerve.overForget b) ≫ comp b :=
  pullback.lift_snd _ _ _

private lemma pair_naturality {b b' : C} (f : b ⟶ b') : nerveMap (Under.map f) ▷ _ ≫ pair q b =
    _ ◁ (overPullback q).map f ≫ pair q b' := by
  ext1
  · rw [Category.assoc, Category.assoc, pair_fst, pair_fst, whiskerRight_snd_assoc,
      whiskerLeft_snd_assoc, overPullback_map_fst]
  · rw [Category.assoc, Category.assoc, pair_snd, pair_snd, ← whisker_exchange_assoc,
      comp_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, overPullback_map_snd]

/-- The tautological homotopy from the source to the target of an arrow. -/
private noncomputable def arrowHomotopy : source q ⊗ Δ[1] ⟶ nerve C :=
  sourceSnd q ▷ _ ≫ (NatTrans.nerveHomotopy (Arrow.leftToRight (C := C))).h

/-- A coherent choice of pushforwards `f_! x`. -/
private structure Pushforward {q : X ⟶ nerve C} (G : source q ⟶ X) where
  comp_eq : G ≫ q = sourceSnd q ≫ nerveMap Arrow.rightFunc
  /-- The coCartesian edges `x ⟶ f_! x`. -/
  homotopy : Homotopy (sourceFst q) G
  homotopy_comp : homotopy.h ≫ q = arrowHomotopy q
  isCoCartesian (z) : (homotopy.component z).IsCoCartesian q

private lemma exists_pushforward [CoCartesianFibration q] :
    ∃ G : source q ⟶ X, Nonempty (Pushforward G) := by
  obtain ⟨H, h₀, hq, hc⟩ := CoCartesianFibration.exists_lift_homotopy q (sourceFst q)
    (arrowHomotopy q) (by
      rw [arrowHomotopy, ι₀_comp_assoc, Homotopy.h₀, sourceFst, pullback.condition])
  exact ⟨ι₁ ≫ H, ⟨{
    comp_eq := by rw [Category.assoc, hq, arrowHomotopy, ι₁_comp_assoc, Homotopy.h₁]
    homotopy := .mk' H h₀ rfl
    homotopy_comp := hq
    isCoCartesian z := (hc z).of_edge_eq (by
      rw [Homotopy.component_edge]
      rfl) }⟩⟩

namespace Pushforward

variable {q} {G : source q ⟶ X}

variable (P : Pushforward G)

include P in
/-- The pushforwards send edges with coCartesian component in `X` to coCartesian edges. -/
private lemma isCoCartesian_map [CoCartesianFibration q] {z z' : (source q) _⦋0⦌} (e : Edge z z')
    (he : (e.map (sourceFst q)).IsCoCartesian q) : (e.map G).IsCoCartesian q :=
  P.homotopy.isCoCartesian_map_right e (P.isCoCartesian _) (P.isCoCartesian _) he

include P in
private lemma pair_comp (b : C) : (pair q b ≫ G) ≫ q = fst _ _ ≫ nerveMap (Under.forget b) := by
  rw [Category.assoc, P.comp_eq, reassoc_of% pair_snd, comp_right, whiskerLeft_fst_assoc]
  rfl

/-- The functors `g ↦ (f ≫ g)_! x` on `b / C`, for `f : q x ⟶ b`. -/
private noncomputable def app [CoCartesianFibration q] (b : C) :
    (overPullback q).obj b ⟶ coCartesianLifts q (nerveMap (Under.forget b)) :=
  (coCartesianLifts.homEquiv (q := q) (φ := nerveMap (Under.forget b))).symm
    ⟨pair q b ≫ G, P.pair_comp b, fun z x y e ↦ by
      have := quasicategory_of_innerFibration q
      let j := CartesianMonoidalCategory.lift (𝟙 (nerve (Under b))) (const z) ≫ pair q b
      have hj : j ≫ sourceFst q =
          const ((pullback.fst q (nerve.overForget b)).app _ z) := by
        rw [Category.assoc, pair_fst, CartesianMonoidalCategory.lift_snd_assoc, const_comp]
      refine (P.isCoCartesian_map (e.map j)
        (((Edge.isEquivalence_id _).isCoCartesian q).of_edge_eq
          (f := Edge.id ((pullback.fst q (nerve.overForget b)).app _ z)) ?_)).of_edge_eq rfl
      exact ((const_app_one _ _).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hj _) e.edge).symm)⟩

private lemma app_universal [CoCartesianFibration q] (b : C) :
    nerve (Under b) ◁ P.app b ≫ coCartesianLifts.universal q (nerveMap (Under.forget b)) =
      pair q b ≫ G := by
  refine (coCartesianLifts.homEquiv_coe (P.app b)).symm.trans ?_
  rw [app, Equiv.apply_symm_apply]

private lemma underMap_forget {b b' : C} (f : b ⟶ b') :
    nerveMap (Under.map f) ≫ nerveMap (Under.forget b) = nerveMap (Under.forget b') := rfl

private lemma app_naturality [CoCartesianFibration q] {b b' : C} (f : b ⟶ b') :
    (overPullback q).map f ≫ P.app b' =
      P.app b ≫ coCartesianLifts.restrict q (nerveMap (Under.map f)) (underMap_forget f) := by
  refine coCartesianLifts.hom_ext ?_
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, P.app_universal, coCartesianLifts.whiskerLeft_restrict_universal,
    whisker_exchange_assoc, P.app_universal, reassoc_of% pair_naturality]

/-- The strict functors into the strict model given by the pushforwards. -/
private noncomputable def natTrans [CoCartesianFibration q] : overPullback q ⟶ strictModel q where
  app := P.app
  naturality _ _ f := P.app_naturality f

/-- The map to the weighted nerve of the strict model given by the pushforwards. -/
private noncomputable def hom [CoCartesianFibration q] : X ⟶ weightedNerve (strictModel q) :=
  toWeightedNerve q ≫ weightedNerve.map P.natTrans

private lemma hom_π [CoCartesianFibration q] : P.hom ≫ weightedNerve.π _ = q := by
  rw [hom, Category.assoc, weightedNerve.map_π, toWeightedNerve_π]

/-- The object `b` as a vertex of the nerve. -/
private def vtx (b : C) : (nerve C) _⦋0⦌ := nerveEquiv.symm b

/-- Evaluation at the identity of `b`. -/
private noncomputable def evalId (q : X ⟶ nerve C) (b : C) :
    (coCartesianLifts q (nerveMap (Under.forget b)) : SSet) ⟶ fiber q (vtx b) :=
  strictModel.eval q b

/-- The fibre of a weighted nerve. -/
private noncomputable def fibIso (Φ : C ⥤ SSet.{u}) (b : C) :
    (fiber (weightedNerve.π Φ) (vtx b) : SSet) ≅ Φ.obj b :=
  weightedNerve.fiberIso Φ b

private lemma fibIso_inv_ι (Φ : C ⥤ SSet.{u}) (b : C) :
    (fibIso Φ b).inv ≫ (fiber (weightedNerve.π Φ) (vtx b)).ι = weightedNerve.ι Φ b :=
  weightedNerve.fiberIso_inv_ι b

/-- The object `b` under itself. -/
private def underId (b : C) : (nerve (Under b)) _⦋0⦌ := nerveEquiv.symm (Under.mk (𝟙 b))

/-- The object `b` over itself. -/
private def overId (b : C) : (nerve (Over b)) _⦋0⦌ := nerveEquiv.symm (Over.mk (𝟙 b))

/-- The pair of an object `(x, f)` over `b` and the identity of `b`. -/
private noncomputable def idPair (q : X ⟶ nerve C) (b : C) : (overPullback q).obj b ⟶ source q :=
  CartesianMonoidalCategory.lift (const (underId b)) (𝟙 _) ≫ pair q b

private lemma app_eval [CoCartesianFibration q] (b : C) :
    P.app b ≫ evalId q b ≫ (fiber q (vtx b)).ι = idPair q b ≫ G := by
  have h : evalId q b ≫ (fiber q (vtx b)).ι =
      CartesianMonoidalCategory.lift (const (underId b)) (𝟙 _) ≫
        coCartesianLifts.universal q (nerveMap (Under.forget b)) :=
    coCartesianLifts.eval_ι _ _
  refine (congrArg (P.app b ≫ ·) h).trans ?_
  rw [idPair, Category.assoc, ← P.app_universal, CartesianMonoidalCategory.lift_whiskerLeft_assoc,
    Category.id_comp, CartesianMonoidalCategory.comp_lift_assoc, comp_const, Category.comp_id]

private lemma idPair_fst (q : X ⟶ nerve C) (b : C) :
    idPair q b ≫ sourceFst q = pullback.fst q (nerve.overForget b) := by
  rw [idPair, Category.assoc, pair_fst, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

/-- The map to the weighted nerve preserves coCartesian edges. -/
private lemma isCoCartesian_hom [CoCartesianFibration q] {x y : X _⦋0⦌} (e : Edge x y)
    (he : e.IsCoCartesian q) : (e.map P.hom).IsCoCartesian (weightedNerve.π (strictModel q)) := by
  rw [weightedNerve.isCoCartesian_iff]
  let s := (toWeightedNerve q).app _ e.edge
  let b := s.base.obj 1
  let e₁ : Edge (X := (overPullback q).obj b) _ _ := Edge.mk' (s.fib 1)
  have h₁ : (e₁.map (idPair q b)).map (sourceFst q) |>.IsCoCartesian q := by
    refine he.of_edge_eq (Eq.symm ?_)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (idPair_fst q b) _) _).trans
      ((fst_toWeightedNerve_app_fib q e.edge 1).trans ?_)
    have h : SimplexCategory.subinterval 0 1 (by simp) = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    exact (congrArg (fun k ↦ X.map k.op e.edge) h).trans
      (ConcreteCategory.congr_hom (X.map_id (op ⦋1⦌)) e.edge)
  have h₂ := P.isCoCartesian_map _ h₁
  have h₃ : (((e₁.map (P.app b)).map (evalId q b)).map
      (fiber q (vtx b)).ι).IsCoCartesian q :=
    h₂.of_edge_eq (ConcreteCategory.congr_hom (NatTrans.congr_app (P.app_eval b) _) e₁.edge).symm
  refine (Edge.isEquivalence_iff_of_edge_eq (e := e₁.map (P.app b)) ?_).1
    (((QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    (X := ⟨(strictModel q).obj b, inferInstance⟩)
    (Y := ⟨fiber q (vtx b), inferInstance⟩) (p := ObjectProperty.homMk (evalId q b))
    ((strictModel.rlp_eval q b))).isEquivalence_map_iff (e₁.map (P.app b))).1
      h₃.isEquivalence_of_map_fiber_ι)
  rfl

/-- The functor over `N(C)` to the weighted nerve of the strict model given by the
pushforwards. -/
private noncomputable def coCartesianFunctor [CoCartesianFibration q] :
    CoCartesianFunctor q (weightedNerve.π (strictModel q)) where
  hom := P.hom
  hom_comp := P.hom_π
  isCoCartesian_map := P.isCoCartesian_hom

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
      fiberPair q b ≫ P.app b := by
  have h : fiber.map (toWeightedNerve q) (toWeightedNerve_π q) (vtx b) ≫
      (fibIso _ b).hom = fiberPair q b := by
    rw [← cancel_mono (fibIso _ b).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← cancel_mono (fiber (weightedNerve.π (overPullback q)) _).ι, fiber.map_ι,
      Category.assoc, fibIso_inv_ι]
    exact fiberPair_ι b
  refine (congrArg (· ≫ _) (fiber.map_comp (toWeightedNerve q) (toWeightedNerve_π q)
    (weightedNerve.map P.natTrans) (weightedNerve.map_π _) (vtx b))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (weightedNerve.fiberIso_hom_naturality P.natTrans b)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.app b) h)

private lemma fiberPair_fst (b : C) : (fiberPair q b ≫ idPair q b) ≫ sourceFst q =
    (fiber q (vtx b)).ι := by
  rw [Category.assoc, idPair_fst]
  exact pullback.lift_fst _ _ _

private lemma fiberPair_arrowHomotopy (b : C) :
    (fiberPair q b ≫ idPair q b) ▷ Δ[1] ≫ arrowHomotopy q = const (vtx b) := by
  let v : (nerve (Arrow C)) _⦋0⦌ := nerveEquiv.symm (Arrow.mk (𝟙 b ≫ 𝟙 b))
  have hv : (fiberPair q b ≫ idPair q b) ≫ sourceSnd q = const v := by
    rw [Category.assoc, idPair, Category.assoc, pair_snd,
      CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp,
      CartesianMonoidalCategory.comp_lift_assoc, comp_const]
    refine (congrArg (fun k ↦ CartesianMonoidalCategory.lift _ k ≫ comp b)
      (pullback.lift_snd _ _ _)).trans ?_
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (by ext <;> rfl)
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
      (fiberPair q b ≫ P.app b ≫ evalId q b), ∀ x, (H.component x).IsEquivalence := by
  have hq : ((fiberPair q b ≫ idPair q b) ▷ Δ[1] ≫ P.homotopy.h) ≫ q =
      const (vtx b) := by
    rw [Category.assoc, P.homotopy_comp]
    exact fiberPair_arrowHomotopy b
  let H : Homotopy (𝟙 (fiber q (vtx b) : SSet))
      (fiberPair q b ≫ P.app b ≫ evalId q b) := .mk' (fiber.lift _ q _ hq)
    (by
      rw [← cancel_mono (fiber q (vtx b)).ι, Category.assoc, fiber.lift_ι,
        ι₀_comp_assoc, Homotopy.h₀, Category.id_comp]
      exact fiberPair_fst b)
    (by
      rw [← cancel_mono (fiber q (vtx b)).ι, Category.assoc, fiber.lift_ι,
        ι₁_comp_assoc, Homotopy.h₁, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg _ (P.app_eval b).symm)
  refine ⟨H, fun x ↦ Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := q)
    ((P.isCoCartesian ((fiberPair q b ≫ idPair q b).app _ x)).of_edge_eq ?_)⟩
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    Category.assoc]
  refine congrArg yonedaEquiv ?_
  have h : H.h ≫ (fiber q (vtx b)).ι =
    (fiberPair q b ≫ idPair q b) ▷ Δ[1] ≫ P.homotopy.h := fiber.lift_ι _ _ _ _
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
  let g : A ⟶ A := ObjectProperty.homMk (fiberPair q b ≫ P.app b ≫ evalId q b)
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

/-- **A coCartesian fibration over the nerve of a category is equivalent to the weighted nerve of
its strict model**: there is a functor over the base which preserves coCartesian edges and is a
categorical equivalence on the fibres. -/
theorem strictModel.exists_coCartesianFunctor [CoCartesianFibration q] :
    ∃ F : CoCartesianFunctor q (weightedNerve.π (strictModel q)), ∀ s,
      QCat.IsCategoricalEquivalence (X := ⟨fiber q s, inferInstance⟩)
        (Y := ⟨fiber (weightedNerve.π (strictModel q)) s, inferInstance⟩)
        (ObjectProperty.homMk (F.fiberMap s)) := by
  obtain ⟨G, ⟨P⟩⟩ := arrowPushforward.exists_pushforward q
  exact ⟨P.coCartesianFunctor, P.isCategoricalEquivalence_fiberMap⟩

end

end SSet
