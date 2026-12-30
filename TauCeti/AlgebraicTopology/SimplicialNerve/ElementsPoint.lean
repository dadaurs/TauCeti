/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport

/-!
# Coherent points of a simplicial copresheaf along a simplex

Let `M` be a simplicial copresheaf on a simplicial category `C`, and let `F` be a simplex of the
simplicial nerve of `C`, that is a homotopy coherent diagram `F 0 ⟶ ⋯ ⟶ F n`. A *coherent point* of
`M` along `F` consists of maps from the nerves of the posets of sets with greatest element `i` to
`M (F i)`, which are compatible with the action of the paths of `F`. We identify the simplicial set
of the simplices of the simplicial nerve with a coherent point with the elements of `M`. This gives
an explicit description of the left fibration associated with `M`, in which it is apparent that it
commutes with limits in `M`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.CoherentPoint M F`: the coherent points of `M` along `F`.
* `CategoryTheory.SimplicialCopresheaf.points M`, `CategoryTheory.SimplicialCopresheaf.pointsπ M`:
  the simplicial set of simplices with a coherent point.

## Main results

* `CategoryTheory.SimplicialCopresheaf.elementsPointsIso`: it is isomorphic to the elements of `M`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1 and §2.2.2.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve

universe v u

namespace CategoryTheory.SimplicialCopresheaf

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The coherent points of a simplicial copresheaf along a homotopy coherent diagram `F` indexed by
`{0, …, n}`. -/
structure CoherentPoint (M : SimplicialCopresheaf C) {n : ℕ}
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C) where
  /-- The maps of a coherent point. -/
  app (i : ULift.{v} (Fin (n + 1))) : nerve (TopSet i) ⟶ M.obj (F.obj ⟨i⟩)
  comp (i j : ULift.{v} (Fin (n + 1))) (h : i ≤ j) :
    nerveMapOrderHom (TopSet.incl i j) ≫ app j =
      lift (nerveMapOrderHom (TopSet.trunc i j) ≫ app i)
        (nerveMap (tailPath i j h) ≫ F.map ⟨i⟩ ⟨j⟩) ≫ M.act _ _

namespace CoherentPoint

variable {M N : SimplicialCopresheaf C} {n m : ℕ}

/-- Coherent points along equal diagrams are equal if their maps are. -/
lemma heq_of_app
    {F F' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
    (hF : F = F') {a : CoherentPoint M F} {a' : CoherentPoint M F'}
    (h : ∀ i, HEq (a.app i) (a'.app i)) : HEq a a' := by
  subst hF
  obtain ⟨a, ha⟩ := a
  obtain ⟨a', ha'⟩ := a'
  obtain rfl : a = a' := funext fun i ↦ eq_of_heq (h i)
  rfl

/-- Diagrams with coherent points are equal if the diagrams and the maps are. -/
lemma sigma_ext {x y : Σ F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C, CoherentPoint M F} (h : x.1 = y.1)
    (h' : ∀ i, HEq (x.2.app i) (y.2.app i)) : x = y :=
  Sigma.ext h (heq_of_app h h')

/-- The maps of equal diagrams with coherent points. -/
lemma heq_app_of_eq {x y : Σ F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C, CoherentPoint M F} (h : x = y)
    (i : ULift.{v} (Fin (n + 1))) : HEq (x.2.app i) (y.2.app i) := by
  subst h
  rfl

@[ext]
lemma ext {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
    {a a' : CoherentPoint M F} (h : ∀ i, a.app i = a'.app i) : a = a' :=
  eq_of_heq (heq_of_app rfl fun i ↦ heq_of_eq (h i))

/-- The restriction of a coherent point along a monotone map. -/
@[expose, simps]
def restrict {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
    (a : CoherentPoint M F) (θ : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1))) :
    CoherentPoint M ((SimplicialThickening.functor θ).comp SSet F) where
  app i := nerveMapOrderHom (TopSet.map θ i) ≫ a.app (θ i)
  comp i j h := by
    have h₁ := congrArg (nerveMapOrderHom (TopSet.mapMem θ i j) ≫ ·)
      (a.comp _ _ (θ.monotone h))
    refine h₁.trans ?_
    ext k x
    let y : ComposableArrows {S : TopSet j // i ∈ S.val} k.unop.len := x
    have h₂ : (nerveMapOrderHom (TopSet.trunc (θ i) (θ j))).app k
        ((nerveMapOrderHom (TopSet.mapMem θ i j)).app k x) =
          (nerveMapOrderHom (TopSet.map θ i)).app k
            ((nerveMapOrderHom (TopSet.trunc i j)).app k x) :=
      nerve.ext_of_isThin (C := TopSet (θ i)) (funext fun t ↦
        DFunLike.congr_fun (TopSet.trunc_mapMem θ i j) (y.obj t))
    have h₃ : (nerveMap (tailPath (θ i) (θ j) (θ.monotone h))).app k
        ((nerveMapOrderHom (TopSet.mapMem θ i j)).app k x) =
          ((SimplicialThickening.functor θ).map ⟨i⟩ ⟨j⟩).app k
            ((nerveMap (tailPath i j h)).app k x) := by
      refine nerve.ext_of_isThin (C := SimplicialThickening.Path (θ i) (θ j))
        (funext fun t ↦ SimplicialThickening.Path.ext ?_)
      change θ '' (y.obj t).val.val ∩ Set.Ici (θ i) = θ '' ((y.obj t).val.val ∩ Set.Ici i)
      ext l
      constructor
      · rintro ⟨⟨l, hl, rfl⟩, hli⟩
        obtain hil | hil := le_total i l
        · exact ⟨l, ⟨hl, hil⟩, rfl⟩
        · exact ⟨i, ⟨(y.obj t).property, le_refl i⟩, le_antisymm hli (θ.monotone hil)⟩
      · rintro ⟨l, ⟨hl, hil⟩, rfl⟩
        exact ⟨⟨l, hl, rfl⟩, θ.monotone hil⟩
    exact congrArg₂ (fun b c ↦ (M.act _ _).app k ((a.app (θ i)).app k b, (F.map _ _).app k c)) h₂ h₃

/-- The image of a coherent point under a morphism of copresheaves. -/
@[expose, simps]
def postcomp {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
    (a : CoherentPoint M F) (φ : Hom M N) : CoherentPoint N F where
  app i := a.app i ≫ φ.app _
  comp i j h := by
    rw [reassoc_of% a.comp i j h, φ.naturality]
    rfl

end CoherentPoint

variable {M N : SimplicialCopresheaf C}

variable (M) in
/-- The simplicial set of the simplices of the simplicial nerve of `C` with a coherent point of
`M`. -/
@[expose]
def points : SSet.{max u v} where
  obj n := Σ F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C, CoherentPoint M F
  map θ := ↾fun x ↦ ⟨(SimplicialNerve C).map θ x.1, x.2.restrict θ.unop.toOrderHom.uliftMap⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let y : Σ F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C, CoherentPoint M F :=
        ⟨(SimplicialNerve C).map (𝟙 n) x.1, x.2.restrict (𝟙 n : n ⟶ n).unop.toOrderHom.uliftMap⟩
    have h : y = x := CoherentPoint.sigma_ext ((SimplicialNerve C).map_id_apply n x.1)
      fun i ↦ heq_of_eq (congrArg (fun f ↦ nerveMapOrderHom f ≫ x.2.app i) (TopSet.map_id i))
    exact h
  map_comp {n m k} θ θ' := ConcreteCategory.hom_ext _ _ fun x ↦ by
    let y : Σ F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (k.unop.len + 1)))) C, CoherentPoint M F :=
        ⟨(SimplicialNerve C).map (θ ≫ θ') x.1, x.2.restrict (θ ≫ θ').unop.toOrderHom.uliftMap⟩
    let z : Σ F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (k.unop.len + 1)))) C, CoherentPoint M F :=
        ⟨(SimplicialNerve C).map θ' ((SimplicialNerve C).map θ x.1),
          (x.2.restrict θ.unop.toOrderHom.uliftMap).restrict θ'.unop.toOrderHom.uliftMap⟩
    have h : y = z := CoherentPoint.sigma_ext ((SimplicialNerve C).map_comp_apply θ θ' x.1)
      fun i ↦ heq_of_eq (congrArg (fun f ↦ nerveMapOrderHom f ≫ x.2.app _)
        (TopSet.map_comp θ'.unop.toOrderHom.uliftMap θ.unop.toOrderHom.uliftMap i))
    exact h

variable (M) in
/-- The projection to the simplicial nerve. -/
@[expose]
def pointsπ : points M ⟶ SimplicialNerve C where
  app _ := ↾Sigma.fst

/-- The functoriality of the coherent points. -/
@[expose]
def Hom.pointsMap (φ : Hom M N) : points M ⟶ points N where
  app _ := ↾fun x ↦ ⟨x.1, x.2.postcomp φ⟩

/-- The coherent point along `F` given by a simplex of `points M` over `F`. -/
@[expose]
def pointOf {n : SimplexCategoryᵒᵖ} (p : (points M).obj n) (F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C) (h : (pointsπ M).app n p = F) :
    CoherentPoint M F :=
  h ▸ p.2

lemma mk_pointOf {n : SimplexCategoryᵒᵖ} (p : (points M).obj n) (F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C) (h : (pointsπ M).app n p = F) :
    (⟨F, pointOf p F h⟩ : Σ F, CoherentPoint M F) = p := by
  subst h
  rfl

section iso

variable {n : ℕ}

/-- The maps given by a simplicial functor to the collage are compatible with the composition of
paths. -/
theorem incl_comp_coneValue_eq (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : ∀ i, H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (F.obj ⟨i⟩))
    (hδ : (SimplicialThickening.functor (succHom n)).comp SSet H = F.comp SSet M.collageι)
    {i j : ULift.{v} (Fin (n + 1))} (hij : i ≤ j) :
    nerveMapOrderHom (TopSet.incl i j) ≫ coneValue H rfl rfl h₀ (h j) =
      lift (nerveMapOrderHom (TopSet.trunc i j) ≫ coneValue H rfl rfl h₀ (h i))
        (nerveMap (tailPath i j hij) ≫ F.map ⟨i⟩ ⟨j⟩) ≫ M.act _ _ := by
  have ho := obj_eq_coneObj H (fun i ↦ F.obj ⟨i⟩) h₀ h
  obtain ⟨o, m, h₁, h₂⟩ := H
  obtain rfl : o = coneObj (fun i ↦ F.obj ⟨i⟩) := ho
  have key : (SimplicialThickening.functor (succHom n)).map ⟨i⟩ ⟨j⟩ ≫
      m ⟨⟨i.down.succ⟩⟩ ⟨⟨j.down.succ⟩⟩ = F.map ⟨i⟩ ⟨j⟩ :=
    (congrFun (congrFun (eq_of_heq (EnrichedFunctor.mk.inj hδ).2) ⟨i⟩) ⟨j⟩).trans
      (Category.comp_id _)
  let a : nerve {S : TopSet j // i ∈ S.val} ⟶ nerve (SimplicialThickening.Path
    (⟨0⟩ : ULift.{v} (Fin (n + 2))) ⟨i.down.succ⟩) :=
      nerveMapOrderHom (TopSet.trunc i j) ≫ nerveMap (conePath (a := ⟨0⟩) rfl rfl)
  ext k x
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (lift_comp_eComp i j hij) k) x
  have h₄ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (h₂ ⟨⟨0⟩⟩ ⟨⟨i.down.succ⟩⟩ ⟨⟨j.down.succ⟩⟩) k)
      ((lift a (nerveMap (tailPath i j hij) ≫
        (SimplicialThickening.functor (succHom n)).map ⟨i⟩ ⟨j⟩)).app k x)
  refine (congrArg ((m ⟨⟨0⟩⟩ ⟨⟨j.down.succ⟩⟩).app k) h₃.symm).trans (h₄.trans ?_)
  have h₅ := ConcreteCategory.congr_hom (NatTrans.congr_app key k)
    ((nerveMap (tailPath i j hij)).app k x)
  exact congrArg (fun z ↦ (M.act (F.obj ⟨i⟩) (F.obj ⟨j⟩)).app k ((m ⟨⟨0⟩⟩ ⟨⟨i.down.succ⟩⟩).app k
    (a.app k x), z)) h₅

/-- The path from `i` to `j` given by a path from `i + 1` to `j + 1`. -/
private def predPath (i j : Fin (n + 1)) : SimplicialThickening.Path
    (⟨i.succ⟩ : ULift.{v} (Fin (n + 2))) ⟨j.succ⟩ ⥤
      SimplicialThickening.Path (⟨i⟩ : ULift.{v} (Fin (n + 1))) ⟨j⟩ where
  obj P :=
    { I := {l | ULift.up l.down.succ ∈ P.I}
      left := P.left
      right := P.right
      left_le _ hl := Fin.succ_le_succ_iff.1 (P.left_le _ hl)
      le_right _ hl := Fin.succ_le_succ_iff.1 (P.le_right _ hl) }
  map f := ⟨⟨⟨fun _ hl ↦ f.hom.down.down hl⟩⟩⟩

variable {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C}
  (a : CoherentPoint M F)

/-- The maps of mapping simplicial sets of the simplicial functor given by a coherent point. -/
private noncomputable def pointMap : ∀ i j : Fin (n + 2),
    ((⟨⟨i⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨j⟩⟩) ⟶
      ((coneObj (fun i ↦ F.obj ⟨i⟩) ⟨⟨i⟩⟩ : Collage M) ⟶[SSet]
        coneObj (fun i ↦ F.obj ⟨i⟩) ⟨⟨j⟩⟩) :=
  Fin.cases (Fin.cases (toUnit _) fun j ↦ nerveMap (pathCone rfl) ≫ a.app ⟨j⟩) fun i ↦
    Fin.cases (fromEmpty i _) fun j ↦ nerveMap (predPath i j) ≫ F.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩

private lemma pointMap_comp_succ (j k : Fin (n + 1)) (q : SimplexCategoryᵒᵖ)
    (p : ((⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨j.succ⟩⟩).obj q)
    (r : ((⟨⟨j.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2)))) ⟶[SSet] ⟨⟨k.succ⟩⟩).obj q) :
    (a.app ⟨k⟩).app q ((nerveMap (pathCone rfl)).app q ((eComp SSet
      (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2))))
      (⟨⟨j.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2))))
      (⟨⟨k.succ⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 2))))).app q
        ((p, r) : ((_ ⊗ _ : SSet.{v}).obj q)))) =
      (M.act _ _).app q ((a.app ⟨j⟩).app q ((nerveMap (pathCone rfl)).app q p),
        (F.map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩).app q ((nerveMap (predPath j k)).app q r)) := by
  let p' : ComposableArrows (SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin (n + 2)))
    ⟨j.succ⟩) q.unop.len := p
  let r' : ComposableArrows (SimplicialThickening.Path (⟨j.succ⟩ : ULift.{v} (Fin (n + 2)))
    ⟨k.succ⟩) q.unop.len := r
  have hjk : j ≤ k := Fin.succ_le_succ_iff.1 (SimplicialThickening.Path.le (r'.obj 0) :)
  let y : (nerve {S : TopSet (⟨k⟩ : ULift.{v} (Fin (n + 1))) // ⟨j⟩ ∈ S.val}).obj q :=
    p'.prod' r' ⋙ unionCone ⟨j⟩ ⟨k⟩ hjk
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (a.comp ⟨j⟩ ⟨k⟩ hjk) q) y
  have h₁ : (nerveMapOrderHom (TopSet.trunc (⟨j⟩ : ULift.{v} (Fin (n + 1))) ⟨k⟩)).app q y =
      (nerveMap (pathCone rfl)).app q p := by
    refine nerve.ext_of_isThin (C := TopSet _) (funext fun t ↦ Subtype.ext ?_)
    change {l : ULift.{v} (Fin (n + 1)) | ULift.up l.down.succ ∈ (p'.obj t).I ∪ (r'.obj t).I} ∩
      Set.Iic ⟨j⟩ = {l | ULift.up l.down.succ ∈ (p'.obj t).I}
    ext l
    constructor
    · rintro ⟨hl | hl, hlj⟩
      · exact hl
      · have h₂ : j ≤ l.down := Fin.succ_le_succ_iff.1 ((r'.obj t).left_le _ hl)
        obtain rfl : l = ⟨j⟩ := le_antisymm hlj h₂
        exact (p'.obj t).right
    · exact fun hl ↦ ⟨Or.inl hl, Fin.succ_le_succ_iff.1 ((p'.obj t).le_right _ hl)⟩
  have h₂ : (nerveMap (tailPath (⟨j⟩ : ULift.{v} (Fin (n + 1))) ⟨k⟩ hjk)).app q y =
      (nerveMap (predPath j k)).app q r := by
    refine nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
      (funext fun t ↦ SimplicialThickening.Path.ext ?_)
    change {l : ULift.{v} (Fin (n + 1)) | ULift.up l.down.succ ∈ (p'.obj t).I ∪ (r'.obj t).I} ∩
      Set.Ici ⟨j⟩ = {l | ULift.up l.down.succ ∈ (r'.obj t).I}
    ext l
    constructor
    · rintro ⟨hl | hl, hlj⟩
      · have h₂ : l.down ≤ j := Fin.succ_le_succ_iff.1 ((p'.obj t).le_right _ hl)
        obtain rfl : l = ⟨j⟩ := le_antisymm h₂ hlj
        exact (r'.obj t).left
      · exact hl
    · exact fun hl ↦ ⟨Or.inr hl, Fin.succ_le_succ_iff.1 ((r'.obj t).left_le _ hl)⟩
  exact h.trans (congrArg₂ (fun b c ↦ (M.act _ _).app q
    ((a.app ⟨j⟩).app q b, (F.map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩).app q c)) h₁ h₂)

/-- **Every coherent point comes from a simplicial functor to the collage.** -/
theorem CoherentPoint.exists_coneValue_eq : ∃ (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M))
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h : ∀ i : ULift.{v} (Fin (n + 1)), H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (F.obj ⟨i⟩)),
    (SimplicialThickening.functor (succHom n)).comp SSet H = F.comp SSet M.collageι ∧
      ∀ i, coneValue H rfl rfl h₀ (h i) = a.app i := by
  let H : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) (Collage M) :=
    { obj := coneObj fun i ↦ F.obj ⟨i⟩
      map i j := pointMap a i.as.down j.as.down
      map_id := by
        rintro ⟨⟨i⟩⟩
        induction i using Fin.cases with
        | zero => exact toUnit_unique _ _
        | succ i =>
          refine Eq.trans ?_ (F.map_id ⟨⟨i⟩⟩)
          refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.map ⟨⟨i⟩⟩ ⟨⟨i⟩⟩) ?_)
          exact SimplicialThickening.hom_ext_of_subsingleton _ _
      map_comp := by
        rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨k⟩⟩
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero =>
            induction k using Fin.cases with
            | zero => exact toUnit_unique _ _
            | succ k =>
              ext q ⟨p, r⟩
              let p' : ComposableArrows (SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin (n + 2)))
                ⟨0⟩) q.unop.len := p
              refine congrArg ((a.app ⟨k⟩).app q) (nerve.ext_of_isThin (C := TopSet _)
                (funext fun t ↦ Subtype.ext (Set.ext fun l ↦ or_iff_right fun hl ↦ ?_)))
              exact absurd (show l.down.succ ≤ 0 from (p'.obj t).le_right _ hl)
                (Fin.succ_pos _).not_ge
          | succ j =>
            induction k using Fin.cases with
            | zero => exact toUnit_unique _ _
            | succ k =>
              ext q ⟨p, r⟩
              exact pointMap_comp_succ a j k q p r
        | succ i =>
          induction j using Fin.cases with
          | zero =>
            ext q ⟨p, r⟩
            exact (false_of_simplex p).elim
          | succ j =>
            induction k using Fin.cases with
            | zero =>
              ext q ⟨p, r⟩
              exact (false_of_simplex r).elim
            | succ k =>
              ext q ⟨p, r⟩
              let v (i : Fin (n + 1)) : SimplicialThickening (ULift.{v} (Fin (n + 1))) := ⟨⟨i⟩⟩
              let z : (((v i ⟶[SSet] v j) ⊗ (v j ⟶[SSet] v k)) : SSet.{v}).obj q :=
                  ((nerveMap (predPath i j)).app q p, (nerveMap (predPath j k)).app q r)
              refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
                (F.map_comp ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨k⟩⟩) q) z)
              exact congrArg ((F.map ⟨⟨i⟩⟩ ⟨⟨k⟩⟩).app q)
                (nerve.ext_of_isThin (C := SimplicialThickening.Path _ _) (funext fun t ↦ rfl)) }
  refine ⟨H, rfl, fun _ ↦ rfl, ?_, fun i ↦ ?_⟩
  · refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun i j ↦ ?_
    refine (Category.comp_id _).trans (.trans ?_ (Category.comp_id _).symm)
    ext q s
    refine congrArg ((F.map i j).app q) (nerve.ext_of_isThin (C := SimplicialThickening.Path _ _)
      (funext fun t ↦ SimplicialThickening.Path.ext ?_))
    let s' : ComposableArrows (SimplicialThickening.Path i.as j.as) q.unop.len := s
    change {l : ULift.{v} (Fin (n + 1)) | ULift.up l.down.succ ∈ succHom n '' (s'.obj t).I} = _
    ext l
    constructor
    · rintro ⟨l', hl, h⟩
      obtain rfl : l' = l := ULift.ext (Fin.succ_injective _ (congrArg ULift.down h))
      exact hl
    · exact fun hl ↦ ⟨l, hl, rfl⟩
  · exact (congrArg (· ≫ a.app i) (conePath_pathCone rfl rfl)).trans (Category.id_comp _)

end iso

section elements

variable {n m : SimplexCategoryᵒᵖ}

lemma elementsFunctor_obj_succ_eq (e : M.elements.obj n) (i : ULift.{v} (Fin (n.unop.len + 1))) :
    (elementsFunctor e).obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M (EnrichedFunctor.obj
      (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C
        from M.elementsπ.app n e) ⟨i⟩) :=
  congrArg (fun F ↦ F.obj ⟨i⟩) (functor_comp_elementsFunctor e)

private lemma coneValue_heq {k : ℕ} (H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (k + 2)))) (Collage M)) (i : ULift.{v} (Fin (k + 1)))
    {Y Y' : C} (hY : Y = Y') (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M)
    (h₁ : H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M Y)
    (h₁' : H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M Y') :
    HEq (coneValue H rfl rfl h₀ h₁) (coneValue H rfl rfl h₀ h₁') := by
  subst hY
  rfl

private lemma coneValue_comp_collageMap (φ : Hom M N) {k : ℕ} {H : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (k + 2)))) (Collage M)} {H' : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (k + 2)))) (Collage N)}
    (hH : H' = H.comp SSet φ.collageMap) {i : ULift.{v} (Fin (k + 1))} {Y : C}
    (h₀ : H.obj ⟨⟨0⟩⟩ = Collage.conePt M) (h₁ : H.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl M Y)
    (h₀' : H'.obj ⟨⟨0⟩⟩ = Collage.conePt N) (h₁' : H'.obj ⟨⟨i.down.succ⟩⟩ = Collage.incl N Y) :
    coneValue H rfl rfl h₀ h₁ ≫ φ.app Y = coneValue H' rfl rfl h₀' h₁' := by
  subst hH
  have key {x y : Collage M} (hx : x = Collage.conePt M) (hy : y = Collage.incl M Y)
      {A : SSet.{v}} (f : A ⟶ (x ⟶[SSet] y)) :
      (f ≫ eqToHom (by rw [hx, hy]; rfl) : A ⟶ M.obj Y) ≫ φ.app Y =
        (f ≫ φ.collageMap.map x y) ≫ eqToHom (by
          subst hx hy; rfl) := by
    subst hx hy
    exact (congrArg (· ≫ φ.app Y) (Category.comp_id f)).trans (Category.comp_id _).symm
  exact key h₀ h₁ (nerveMap (conePath rfl rfl) ≫ H.map ⟨⟨0⟩⟩ ⟨⟨i.down.succ⟩⟩)

/-- The coherent point given by a simplex of the elements. -/
noncomputable def coherentPoint (e : M.elements.obj n) :
    CoherentPoint M (n := n.unop.len) (M.elementsπ.app n e) where
  app i := coneValue (elementsFunctor e) rfl rfl (elementsFunctor_obj_zero e)
    (elementsFunctor_obj_succ_eq e i)
  comp _ _ h := incl_comp_coneValue_eq _ _ _ _ (functor_comp_elementsFunctor e) h

lemma coherentPoint_app (e : M.elements.obj n) (i : ULift.{v} (Fin (n.unop.len + 1))) :
    (coherentPoint e).app i = coneValue (elementsFunctor e) rfl rfl (elementsFunctor_obj_zero e)
      (elementsFunctor_obj_succ_eq e i) := (rfl)

variable (M) in
/-- The comparison of the elements of a copresheaf with the simplices with a coherent point. -/
noncomputable def elementsToPoints : M.elements ⟶ points M where
  app n := ↾fun e ↦ ⟨M.elementsπ.app n e, coherentPoint e⟩
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun e ↦ by
    let y : Σ F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (m.unop.len + 1)))) C, CoherentPoint M F :=
        ⟨M.elementsπ.app m (M.elements.map θ e), coherentPoint (M.elements.map θ e)⟩
    let z : Σ F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (m.unop.len + 1)))) C, CoherentPoint M F :=
        ⟨(SimplicialNerve C).map θ (M.elementsπ.app n e),
          (coherentPoint e).restrict θ.unop.toOrderHom.uliftMap⟩
    have h : y = z := CoherentPoint.sigma_ext (NatTrans.naturality_apply M.elementsπ θ e)
      fun i ↦ by
        have hY := congrArg (fun F : EnrichedFunctor SSet.{v}
          (SimplicialThickening (ULift.{v} (Fin (m.unop.len + 1)))) C ↦ F.obj ⟨i⟩)
            (NatTrans.naturality_apply M.elementsπ θ e)
        refine (coneValue_heq _ i hY (elementsFunctor_obj_zero _)
          (elementsFunctor_obj_succ_eq _ i)
          ((elementsFunctor_obj_succ_eq _ i).trans (congrArg _ hY))).trans (heq_of_eq ?_)
        exact coneValue_restrict _ θ.unop.toOrderHom.uliftMap (elementsFunctor_map θ e)
          (ULift.ext (SimplexCategory.vertexJoin_map_zero θ.unop))
          (fun i ↦ ULift.ext (SimplexCategory.vertexJoin_map_succ θ.unop i.down)) i
          (elementsFunctor_obj_zero _) _ (elementsFunctor_obj_zero e)
          (elementsFunctor_obj_succ_eq e _)
    exact h

lemma elementsToPoints_π : elementsToPoints M ≫ pointsπ M = M.elementsπ := (rfl)

instance : IsIso (elementsToPoints M) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  constructor
  · intro e e' h
    have h₁ : M.elementsπ.app n e = M.elementsπ.app n e' := congrArg Sigma.fst h
    refine elements_ext (eq_of_coneValue_eq (elementsFunctor_obj_zero e)
      (elementsFunctor_obj_zero e') (elementsFunctor_obj_succ_eq e)
      (fun i ↦ (elementsFunctor_obj_succ_eq e' i).trans (congrArg _ (congrArg (fun F :
        EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C ↦
          F.obj ⟨i⟩) h₁.symm))) ?_ fun i ↦ eq_of_heq ?_) h₁
    · rw [functor_comp_elementsFunctor, functor_comp_elementsFunctor, h₁]
    · have h₂ : HEq ((coherentPoint e).app i) ((coherentPoint e').app i) :=
        CoherentPoint.heq_app_of_eq h i
      exact h₂.trans (coneValue_heq _ i (congrArg (fun F :
        EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C ↦
          F.obj ⟨i⟩) h₁.symm) _ (elementsFunctor_obj_succ_eq e' i) _)
  · rintro ⟨F, a⟩
    obtain ⟨H, h₀, h, hF, hH⟩ := a.exists_coneValue_eq
    obtain ⟨e, rfl, rfl⟩ := exists_elementsFunctor_eq H F h₀ hF
    exact ⟨e, CoherentPoint.sigma_ext rfl fun i ↦ heq_of_eq (hH i)⟩

variable (M) in
/-- **The elements of a simplicial copresheaf are the simplices with a coherent point.** -/
noncomputable def elementsPointsIso : M.elements ≅ points M := asIso (elementsToPoints M)

lemma elementsPointsIso_hom_app_apply (e : M.elements.obj n) :
    (elementsPointsIso M).hom.app n e = ⟨M.elementsπ.app n e, coherentPoint e⟩ := (rfl)

@[reassoc (attr := simp)]
lemma elementsPointsIso_hom_π : (elementsPointsIso M).hom ≫ pointsπ M = M.elementsπ :=
  elementsToPoints_π

@[reassoc (attr := simp)]
lemma elementsPointsIso_inv_π : (elementsPointsIso M).inv ≫ M.elementsπ = pointsπ M := by
  rw [← elementsPointsIso_hom_π, Iso.inv_hom_id_assoc]

@[reassoc]
lemma elementsPointsIso_hom_pointsMap (φ : Hom M N) :
    (elementsPointsIso M).hom ≫ φ.pointsMap = φ.elementsMap ≫ (elementsPointsIso N).hom := by
  ext n e
  have h₁ : N.elementsπ.app n (φ.elementsMap.app n e) = M.elementsπ.app n e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app φ.elementsMap_π n) e
  let y : Σ F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C, CoherentPoint N F :=
      ⟨M.elementsπ.app n e, (coherentPoint e).postcomp φ⟩
  let z : Σ F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C, CoherentPoint N F :=
      ⟨N.elementsπ.app n (φ.elementsMap.app n e), coherentPoint (φ.elementsMap.app n e)⟩
  have h : y = z := CoherentPoint.sigma_ext h₁.symm fun i ↦ by
    have hY := congrArg (fun F : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C ↦ F.obj ⟨i⟩) h₁
    have h₂ := elementsFunctor_elementsMap φ e
    refine .trans (heq_of_eq ?_) (coneValue_heq _ i hY (elementsFunctor_obj_zero _)
      (elementsFunctor_obj_succ_eq _ i)
      ((elementsFunctor_obj_succ_eq _ i).trans (congrArg _ hY))).symm
    exact coneValue_comp_collageMap φ h₂ (elementsFunctor_obj_zero e)
      (elementsFunctor_obj_succ_eq e i) _ _
  exact h

/-- The left fibration of simplices with a coherent point. -/
theorem leftFibration_pointsπ [LeftFibration M.elementsπ] : LeftFibration (pointsπ M) := by
  rw [← elementsPointsIso_inv_π]
  infer_instance

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **A pointwise Kan fibration of copresheaves induces a left fibration of coherent points.** -/
theorem Hom.leftFibration_pointsMap (φ : Hom M N) (h : ∀ X, Fibration (φ.app X)) :
    LeftFibration φ.pointsMap := by
  have := φ.leftFibration_elementsMap h
  rw [← Iso.inv_hom_id_assoc (elementsPointsIso M) φ.pointsMap, elementsPointsIso_hom_pointsMap]
  infer_instance

end elements

end CategoryTheory.SimplicialCopresheaf
