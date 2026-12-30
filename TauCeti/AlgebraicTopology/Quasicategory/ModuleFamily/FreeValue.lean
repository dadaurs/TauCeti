/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Underlying
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.CommAlgebra
public import TauCeti.CategoryTheory.Category.Pointed.SegalAction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeTensor

/-!
# The values of maps out of free modules

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `q : X ⟶ N(Fin_*)`, let `x`
be an object of the underlying quasicategory, and let `M` be a module over `A`. A map `η : x ⟶ M`
extends to a map `φ : A ⊗ x ⟶ M` from the free module, and its underlying map is the composite of
`A ⊗ x ⟶ A ⊗ M` with the action of `A` on `M`. In terms of `X`, the object `A ⊗ x` is the target of
a coCartesian edge over the fold map `⟨2⟩ ⟶ ⟨1⟩` with source the pair of `A` and `x`. This file
gives these data and their relations in the homotopy category of `X`.

## Main definitions

* `SSet.modulesOver.mapShape`: the map between values of a module given by a map of finite pointed
  sets with a marked point.
* `SSet.modulesOver.FreePair`: the pair of `A` and `x`, with its projections, its tensor product and
  its map to the pairs of elements of `A` and `M`.

## Main results

* `SSet.Coreflection.exists_square_adjunct`: the values of the maps out of a free functor.
* `SSet.modulesOver.nonempty_freePair`: the values of the maps out of a free module.

## References

* J. Lurie, *Higher Algebra*, Section 4.2.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory

/-- The components of a homotopy over the base are edges over degenerate edges. -/
lemma Homotopy.map_component_edge {Y Z B : SSet.{u}} {p : Z ⟶ B} {f g : Y ⟶ Z}
    (H : Homotopy f g) (hH : H.h ≫ p = fst _ _ ≫ f ≫ p) (y : Y _⦋0⦌) :
    ((H.component y).map p).edge = B.σ 0 (p.app _ (f.app _ y)) := by
  rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH,
    lift_fst_assoc, const_comp, σ_zero_eq_yonedaEquiv_const]
  rfl

namespace Coreflection

variable {X B L P Z : SSet.{u}} {i : L ⟶ P} (R : Coreflection i) {q : X ⟶ B}
  (c : UnitalCleavage q) (β : P ⊗ Z ⟶ B)

/-- **The values of the maps out of a free functor.** Let `η : G ⟶ i^* M` be a map of functors, and
let `φ : F G ⟶ M` be its adjunct. The value of `φ` at `x` is determined by a square
```
G (T x) ⟶ M (i T x)
   ↓          ↓
(F G) x ⟶   M x
```
with the value of `η` at the top, in which the left map is coCartesian. -/
lemma exists_square_adjunct [(ihomFamily q β).Quasicategory]
    {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌} {M : (ihomFamily q β) _⦋0⦌}
    (η : Edge G ((ihomFamily.restr q i rfl).app _ M)) (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    {x : P _⦋0⦌} {l : L _⦋0⦌} (hl : R.right.app _ x = l) (e : Edge (i.app _ l) x)
    (he : e.edge = (R.counit.component x).edge) :
    ∃ (κ : Edge ((ihomFamily.evalAt q _ l).app _ G)
        ((ihomFamily.evalAt q β x).app _ ((R.freeFunctor c β).app _ G)))
      (w : Edge ((ihomFamily.evalAt q _ l).app _ G)
        ((ihomFamily.evalAt q β (i.app _ l)).app _ M)),
      κ.IsCoCartesian q ∧ (κ.map q).edge = β.app _ ((e.edge,
        (ihomFamily.π q _).app _ (Edge.id G).edge) : (P ⊗ Z : SSet.{u}) _⦋1⦌) ∧
      w.edge = (η.map (ihomFamily.evalAt q _ l)).edge ∧
      homMk κ ≫ homMk (φ.map (ihomFamily.evalAt q β x)) =
        homMk w ≫ homMk (ihomFamily.mapEdge q β M e) := by
  subst hl
  let k := R.right.app _ x
  let κ₀ := (R.freeHomotopy c β).component (x, G)
  have hr : ihomFamily.restr q i rfl ≫ ihomFamily.evalAt q (i ▷ Z ≫ β) k =
      ihomFamily.evalAt q β (i.app _ k) := ihomFamily.restr_evalAt i rfl k
  have hr₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) M
  have ha : ∀ N : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌,
      (lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)).app _ (x, N) =
        (ihomFamily.evalAt q _ k).app _ N := fun N ↦ ihomFamily.ev_app_mk N k
  let κ : Edge ((ihomFamily.evalAt q _ k).app _ G)
      ((ihomFamily.evalAt q β x).app _ ((R.freeFunctor c β).app _ G)) :=
    .mk κ₀.edge (κ₀.src_eq.trans (ha G)) (κ₀.tgt_eq.trans (ihomFamily.ev_app_mk _ x))
  let w₀ := η.map (ihomFamily.evalAt q _ k)
  let w : Edge ((ihomFamily.evalAt q _ k).app _ G)
      ((ihomFamily.evalAt q β (i.app _ k)).app _ M) :=
    .mk w₀.edge w₀.src_eq (w₀.tgt_eq.trans hr₀)
  refine ⟨κ, w, (R.isCoCartesian_freeHomotopy_component c β (x, G)).of_edge_eq rfl, ?_, rfl, ?_⟩
  · rw [he, Homotopy.component_edge]
    change q.app _ κ₀.edge = _
    have hp : lift (const (x, G)) (𝟙 Δ[1]) ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ R.counit.h)
        (fst _ _ ≫ snd _ _ ≫ ihomFamily.π q _) = lift (lift (const x) (𝟙 Δ[1]) ≫ R.counit.h)
          (const ((ihomFamily.π q _).app _ G)) := by
      ext1
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc, comp_lift, lift_fst_assoc,
          lift_snd]
        rfl
      · rw [Category.assoc, lift_snd, lift_snd, lift_fst_assoc, ← Category.assoc, const_comp]
        exact const_comp _ _
    rw [Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, freeHomotopy_h_comp,
      ← Category.assoc, hp, yonedaEquiv_comp]
    refine congrArg (β.app (op ⦋1⦌)) (Prod.ext rfl ?_)
    refine (σ_zero_eq_yonedaEquiv_const _).symm.trans ?_
    rw [Edge.id_edge]
    exact (σ_naturality_apply _ _ _).symm
  · let v₀ := ihomFamily.mapEdge q β M e
    let v : Edge ((lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)).app _
        (x, (ihomFamily.restr q i rfl).app _ M)) ((ihomFamily.ev q β).app _ (x, M)) :=
      .mk v₀.edge (v₀.src_eq.trans (hr₀.symm.trans (ha _).symm))
        (v₀.tgt_eq.trans (ihomFamily.ev_app_mk _ x).symm)
    have h := R.homMk_freeHomotopy_component_comp_adjunct c β η φ hφ x v (by
      refine (ihomFamily.mapEdge_edge _ _).trans ?_
      rw [Edge.map_edge, Edge.map_edge, Edge.tensor_edge, Edge.tensor_edge, he])
    have hid : R.right.app _ (Edge.id x).edge = (Edge.id k).edge := by
      rw [Edge.id_edge, Edge.id_edge]
      exact σ_naturality_apply _ _ _
    exact homMk_square_of_edge_eq h rfl (ihomFamily.tensor_id_map_ev_edge φ x)
      ((congrArg (fun s ↦ (ihomFamily.ev q (i ▷ Z ≫ β)).app (op ⦋1⦌) (s, η.edge)) hid).trans
        (ihomFamily.tensor_id_map_ev_edge η k)) rfl

end Coreflection

namespace modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

/-- The value of a module at a finite pointed set with a marked point. -/
noncomputable abbrev value (k : MarkedFinPointed.{u}) : modulesOver A ⟶ X :=
  toModuleFamily A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ (nerveEquiv.symm k)

lemma forgetTensor_eq_value : forgetTensor A = value A modShape := by
  rw [forgetTensor_eq_evalAt]
  exact congrArg (fun k ↦ toModuleFamily A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k)
    (nerveEquiv.injective rfl)

/-- The functor on finite pointed sets with a marked point given by a module. -/
noncomputable abbrev functorOf (M : (modulesOver A) _⦋0⦌) :
    (ihomFamily q (moduleShape (𝟭 MarkedFinPointed.{u}))) _⦋0⦌ :=
  (toModuleFamily A ≫ markedFamily.ι q _ _).app _ M

/-- The map between values of a module given by a map of finite pointed sets with a marked point. -/
noncomputable abbrev mapShape (M : (modulesOver A) _⦋0⦌) {k k' : MarkedFinPointed.{u}}
    (f : k ⟶ k') : Edge ((value A k).app _ M) ((value A k').app _ M) :=
  ihomFamily.mapEdge q _ (functorOf A M) (nerve.edgeMk f)

variable {A}

lemma toModuleFamily_ι_π :
    (toModuleFamily A ≫ markedFamily.ι q _ _) ≫ ihomFamily.π q _ = π A := by
  have h₁ : toAlgebra q ≫ moduleFamily.π q (nullShape ⋙ linear.{u}) = moduleFamily.π q _ :=
    (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  rw [(isPullback A).w_assoc]
  exact (congrArg (π A ≫ ·) (base_π A)).trans (Category.comp_id _)

lemma π_functorOf (M : (modulesOver A) _⦋0⦌) :
    (ihomFamily.π q _).app _ (functorOf A M) = (π A).app _ M :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (toModuleFamily_ι_π (A := A)) (op ⦋0⦌)) M

lemma map_mapShape_edge {n : FinPointed.{u}} {M : (modulesOver A) _⦋0⦌}
    (hM : (π A).app _ M = n.vertex) {k k' : MarkedFinPointed.{u}} (f : k ⟶ k') :
    ((mapShape A M f).map q).edge =
      (nerve.edgeMk (smashForget.map (X := (k, n)) (Y := (k', n)) (f, 𝟙 n))).edge := by
  refine (ihomFamily.map_mapEdge_edge _ _).trans ?_
  have h : (ihomFamily.π q (moduleShape (𝟭 MarkedFinPointed.{u}))).app _
      (Edge.id (functorOf A M)).edge = (nerve.edgeMk (𝟙 n)).edge := by
    rw [Edge.id_edge, σ_naturality_apply, π_functorOf, hM]
    exact nerve.σ_zero_nerveEquiv_symm n
  rw [h]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (A) in
/-- The functor given by an object without action. -/
private noncomputable abbrev bareFunctorOf (x : (bare A) _⦋0⦌) :
    (ihomFamily q (moduleShape linear.{u})) _⦋0⦌ :=
  (bareι A ≫ markedFamily.ι q _ _).app _ x

private lemma toBare_functor : toBare A ≫ bareι A ≫ markedFamily.ι q _ _ =
    (toModuleFamily A ≫ markedFamily.ι q _ _) ≫ ihomFamily.restr q (nerveMap linear)
      (moduleShape_comp linear (𝟭 _)) := by
  rw [toBare_bareι_assoc]
  exact (Category.assoc _ _ _).trans ((congrArg (toModuleFamily A ≫ ·)
    (markedFamily.restr_ι _ _ _)).trans (Category.assoc _ _ _).symm)

section Free

variable [CoCartesianFibration q] (c : UnitalCleavage q)

private noncomputable abbrev R := linearAdjunction.{u}.nerveCoreflection

private lemma left_functor : (freeTensorAdjunction A c).left ≫ toModuleFamily A ≫
    markedFamily.ι q _ _ = (bareι A ≫ markedFamily.ι q _ _) ≫
      R.freeFunctor c (moduleShape (𝟭 MarkedFinPointed.{u})) := by
  rw [← Category.assoc, freeTensorAdjunction_left_toModuleFamily, Category.assoc,
    freeAdjunction_left_ι]
  exact (Category.assoc _ _ _).symm

private lemma counit_functor (M : (modulesOver A) _⦋0⦌) :
    (toModuleFamily A ≫ markedFamily.ι q _ _).app _
      ((freeTensorAdjunction A c).counit.component M).edge =
        ((R.freeCounit c (moduleShape (𝟭 _))).component (functorOf A M)).edge :=
  (congrArg ((markedFamily.ι q _ _).app _) (toModuleFamily_counit_component_edge A c M)).trans
      (freeAdjunction_counit_component_edge c _)

private lemma counit_edge :
    (R.{u}.counit.component modObject).edge = (nerve.edgeMk action.{u}).edge := by
  exact linearAdjunction_counit_component_edge.trans
    (congrArg (fun f ↦ (nerve.edgeMk f).edge) linearAdjunction_counit_app_modShape)

private lemma exists_functor_square {x : (bare A) _⦋0⦌} {M : (modulesOver A) _⦋0⦌}
    (η : Edge x ((toBare A).app _ M)) (φ : Edge ((freeTensorAdjunction A c).left.app _ x) M)
    (ε : Edge ((freeTensorAdjunction A c).left.app _ ((toBare A).app _ M)) M)
    (hε : ε.edge = ((freeTensorAdjunction A c).counit.component M).edge)
    (hφ : homMk φ = homMk (η.map (freeTensorAdjunction A c).left) ≫ homMk ε) :
    ∃ (κ : Edge ((ihomFamily.evalAt q _ pairVertex).app _ (bareFunctorOf A x))
        ((value A modShape).app _ ((freeTensorAdjunction A c).left.app _ x)))
      (w : Edge ((ihomFamily.evalAt q _ pairVertex).app _ (bareFunctorOf A x))
        ((value A actionShape).app _ M)),
      κ.IsCoCartesian q ∧ (κ.map q).edge = (moduleShape (𝟭 _)).app _
        (((nerve.edgeMk action.{u}).edge,
          (ihomFamily.π q _).app _ (Edge.id (bareFunctorOf A x)).edge) :
            (nerve MarkedFinPointed.{u} ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋1⦌) ∧
      w.edge = (η.map (bareι A ≫ markedFamily.ι q _ _ ≫
        ihomFamily.evalAt q _ pairVertex)).edge ∧
      homMk κ ≫ homMk (φ.map (value A modShape)) = homMk w ≫ homMk (mapShape A M action) := by
  let j := bareι A ≫ markedFamily.ι q _ _
  let j' := toModuleFamily A ≫ markedFamily.ι q _ _
  let F := R.freeFunctor c (moduleShape (𝟭 MarkedFinPointed.{u}))
  have hl (z : (bare A) _⦋0⦌) : j'.app _ ((freeTensorAdjunction A c).left.app _ z) =
      F.app _ (j.app _ z) := ConcreteCategory.congr_hom (NatTrans.congr_app (left_functor c) _) z
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (toBare_functor (A := A)) (op ⦋0⦌)) M
  let η₀ : Edge (j.app _ x) ((ihomFamily.restr q (nerveMap linear)
      (moduleShape_comp linear (𝟭 _))).app _ (functorOf A M)) := (η.map j).ofEq rfl hr
  let φ₀ : Edge (F.app _ (j.app _ x)) (functorOf A M) := (φ.map j').ofEq (hl x) rfl
  have hη₀ : η₀.edge = (η.map j).edge := Edge.ofEq_edge (η.map j) rfl hr
  have hφ₁ : φ₀.edge = (φ.map j').edge := Edge.ofEq_edge (φ.map j') (hl x) rfl
  have hφ₀ : homMk φ₀ = homMk (η₀.map F) ≫
      homMk ((R.freeCounit c (moduleShape (𝟭 _))).component (functorOf A M)) := by
    have h := congrArg (mapHomotopyCategory j').map hφ
    rw [Functor.map_comp] at h
    have h' : homMk (φ.map j') ≫ homMk (.id _) =
        homMk ((η.map (freeTensorAdjunction A c).left).map j') ≫ homMk (ε.map j') := by
      rw [homMk_id, Category.comp_id]
      exact h
    refine (Category.comp_id _).symm.trans ((congrArg (homMk φ₀ ≫ ·) (homMk_id _).symm).trans ?_)
    refine homMk_square_of_edge_eq h' hφ₁.symm rfl ?_ ?_
    · refine (congrArg (fun f ↦ f.app (op ⦋1⦌) η.edge) (left_functor c)).trans ?_
      exact congrArg (F.app _) hη₀.symm
    · exact (congrArg (j'.app _) hε).trans (counit_functor c M)
  obtain ⟨e₀, he₀⟩ : ∃ e : Edge ((nerveMap linear).app _ pairVertex.{u}) modObject,
      e.edge = (nerve.edgeMk action.{u}).edge :=
    ⟨(nerve.edgeMk action).ofEq (nerveEquiv.injective rfl) rfl, Edge.ofEq_edge _ _ _⟩
  obtain ⟨κ, w, hκ, hκq, hw, h⟩ := R.exists_square_adjunct c (moduleShape (𝟭 _)) η₀ φ₀ hφ₀
    (x := modObject) (l := pairVertex) (by
      rw [Adjunction.nerveCoreflection_right]
      exact nerveEquiv.injective rfl) e₀ (he₀.trans counit_edge.symm)
  have hκ' : (ihomFamily.evalAt q _ modObject).app _ (F.app _ (j.app _ x)) =
      (value A modShape).app _ ((freeTensorAdjunction A c).left.app _ x) :=
    congrArg ((ihomFamily.evalAt q _ modObject).app _) (hl x).symm
  have hw' : (ihomFamily.evalAt q _ ((nerveMap linear).app _ pairVertex)).app _
      (functorOf A M) = (value A actionShape).app _ M :=
    congrArg (fun k ↦ (ihomFamily.evalAt q _ k).app _ (functorOf A M))
      (nerveEquiv.injective rfl)
  have hκ₁ : (κ.ofEq rfl hκ').edge = κ.edge := Edge.ofEq_edge κ rfl hκ'
  have hw₁ : (w.ofEq rfl hw').edge = w.edge := Edge.ofEq_edge w rfl hw'
  refine ⟨κ.ofEq rfl hκ', w.ofEq rfl hw', hκ.of_edge_eq hκ₁.symm, ?_, ?_, ?_⟩
  · refine (congrArg (q.app _) hκ₁).trans (hκq.trans ?_)
    exact congrArg (fun z ↦ (moduleShape (𝟭 _)).app (op ⦋1⦌) (z, _)) he₀
  · exact hw₁.trans (hw.trans (congrArg ((ihomFamily.evalAt q _ pairVertex).app _) hη₀))
  · refine homMk_square_of_edge_eq h hκ₁.symm ?_ hw₁.symm ?_
    · exact congrArg ((ihomFamily.evalAt q _ modObject).app _) hφ₁
    · refine (ihomFamily.mapEdge_edge _ _).trans (.trans ?_ (ihomFamily.mapEdge_edge _ _).symm)
      exact congrArg (fun z ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌)
        (z, (Edge.id (functorOf A M)).edge)) he₀

/-- **The value of a map out of a free module.** Let `φ` be the map from the free module on `x` to
`M` which extends `η : x ⟶ M`. The tensor product of the algebra and `x` is given by the pair of
`A` and `x`, with its projections, and its coCartesian edge over the fold map. The composite
`A ⊗ x ⟶ M` is the composite of the map to the value of `M` at the pairs of elements of the algebra
and the module with the components `η`, and the action. -/
structure FreePair {x : (bare A) _⦋0⦌} {M : (modulesOver A) _⦋0⦌}
    (η : Edge x ((toBare A).app _ M)) (φ : Edge ((freeTensorAdjunction A c).left.app _ x) M) where
  /-- The pair of the algebra and the object. -/
  pair : X _⦋0⦌
  /-- The coCartesian edge to the underlying object of the free module. -/
  mul : Edge pair ((value A modShape).app _ ((freeTensorAdjunction A c).left.app _ x))
  /-- The map to the pairs of elements of the algebra and the module. -/
  toPairs : Edge pair ((value A actionShape).app _ M)
  /-- The projection to the algebra. -/
  fst : Edge pair ((value A algShape).app _ M)
  /-- The projection to the object. -/
  snd : Edge pair ((bareEval A).app _ x)
  /-- The underlying map of `η`. -/
  val : Edge ((bareEval A).app _ x) ((value A modShape).app _ M)
  val_edge : val.edge = (η.map (bareEval A)).edge
  isCoCartesian_mul : mul.IsCoCartesian q
  map_mul : (mul.map q).edge = (nerve.edgeMk foldTwo).edge
  map_toPairs : (toPairs.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge
  isCoCartesian_fst : fst.IsCoCartesian q
  map_fst : (fst.map q).edge = (nerve.edgeMk (projTwo 0)).edge
  isCoCartesian_snd : snd.IsCoCartesian q
  map_snd : (snd.map q).edge = (nerve.edgeMk (projTwo 1)).edge
  mul_comp : homMk mul ≫ homMk (φ.map (value A modShape)) =
    homMk toPairs ≫ homMk (mapShape A M action)
  toPairs_comp_toAlg : homMk toPairs ≫ homMk (mapShape A M toAlg) = homMk fst
  toPairs_comp_toModule :
    homMk toPairs ≫ homMk (mapShape A M toModule) = homMk snd ≫ homMk val

private lemma edgeMk_id (n : FinPointed.{u}) :
    (nerve.edgeMk (𝟙 n)).edge = (nerve FinPointed.{u}).σ 0 n.vertex :=
  (nerve.σ_zero_nerveEquiv_symm n).symm

private lemma moduleShape_edge {S : Type u} [Category.{u} S] (J : S ⥤ MarkedFinPointed.{u})
    {k k' : S} (f : k ⟶ k') (n : FinPointed.{u}) :
    (moduleShape J).app _ ((nerve.edgeMk f).edge, (nerve FinPointed.{u}).σ 0 n.vertex) =
      (nerve.edgeMk (smashForget.map (X := (J.obj k, n)) (Y := (J.obj k', n))
        (J.map f, 𝟙 n))).edge := by
  rw [← edgeMk_id]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [CoCartesianFibration q] in
private lemma bareι_π : (bareι A ≫ markedFamily.ι q _ _) ≫ ihomFamily.π q _ = bareπ A := by
  have h₁ : restr q nullShape linear.{u} ≫ moduleFamily.π q (nullShape ⋙ linear.{u}) =
      moduleFamily.π q _ :=
    (markedFamily.restr_ι_assoc _ _ _ _).trans (congrArg _ (ihomFamily.restr_π _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  rw [(isPullback_bareι A).w_assoc]
  exact (congrArg (bareπ A ≫ ·) (base_π A)).trans (Category.comp_id _)

omit [CoCartesianFibration q] in
private lemma π_bareFunctorOf (x : (bare A) _⦋0⦌) :
    (ihomFamily.π q _).app _ (bareFunctorOf A x) = (bareπ A).app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (bareι_π (A := A)) (op ⦋0⦌)) x

omit [CoCartesianFibration q] in
/-- The value of an object without action at the algebra is the algebra. -/
private lemma bareι_evalAt_algVertex : bareι A ≫ markedFamily.ι q _ _ ≫
    ihomFamily.evalAt q (moduleShape linear.{u}) algVertex = bareπ A ≫ base A ≫
      markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ (FinPointed.mk 1).vertex := by
  rw [← (isPullback_bareι A).w_assoc]
  refine congrArg (bareι A ≫ ·) (Eq.symm ?_)
  exact (markedFamily.restr_evalAt _ _ _ _).trans
    (congrArg (fun k ↦ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k) (nerveEquiv.injective rfl))

omit [CoCartesianFibration q] in
/-- The value of a module at the algebra is the algebra. -/
lemma value_algShape : value A algShape = π A ≫ base A ≫
      markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ (FinPointed.mk 1).vertex := by
  rw [← (isPullback A).w_assoc]
  refine congrArg (toModuleFamily A ≫ ·) (Eq.symm ?_)
  exact (markedFamily.restr_evalAt _ _ _ _).trans
    (congrArg (fun k ↦ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ k) (nerveEquiv.injective rfl))

omit [CoCartesianFibration q] in
private lemma bareι_evalAt_comp (k : (nerve (FinPointed.{u} × ULift.{u} Bool)) _⦋0⦌) :
    (bareι A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q (moduleShape linear) k) ≫ q =
      bareπ A ≫ CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ moduleShape linear := by
  rw [← bareι_π]
  simp [ihomFamily.evalAt_eq, ihomFamily.ev_comp, CartesianMonoidalCategory.comp_lift_assoc]

omit [CoCartesianFibration q] in
/-- The restriction of the functor given by a module to the objects without action. -/
private lemma mapEdge_restr_edge (M : (modulesOver A) _⦋0⦌) {k k' : FinPointed.{u} × ULift.{u} Bool}
    (f : k ⟶ k') : (ihomFamily.mapEdge q _ ((ihomFamily.restr q (nerveMap linear)
      (moduleShape_comp linear (𝟭 _))).app _ (functorOf A M)) (nerve.edgeMk f)).edge =
        (mapShape A M (linear.map f)).edge := by
  refine (ihomFamily.mapEdge_edge _ _).trans (.trans ?_ (ihomFamily.mapEdge_edge _ _).symm)
  have h := congrArg (fun g : nerve (FinPointed.{u} × ULift.{u} Bool) ⊗ _ ⟶ X ↦
    g.app (op ⦋1⦌) ((nerve.edgeMk f).edge, (Edge.id (functorOf A M)).edge))
      (ihomFamily.whiskerLeft_restr_ev (q := q) (nerveMap linear.{u})
        (moduleShape_comp linear (𝟭 MarkedFinPointed.{u})))
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun z ↦ (ihomFamily.ev q (moduleShape linear)).app (op ⦋1⦌)
      ((nerve.edgeMk f).edge, z)) ?_
    rw [Edge.id_edge, Edge.id_edge]
    exact (σ_naturality_apply _ _ _).symm
  · exact congrArg (fun z ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌)
      (z, (Edge.id (functorOf A M)).edge)) (nerveMap_app_mk₁ linear f)

omit [CoCartesianFibration q] in
/-- Maps to a module are natural in the shape of the objects without action. -/
private lemma homMk_comp_mapShape_eq {x : (bare A) _⦋0⦌} {M : (modulesOver A) _⦋0⦌}
    (η : Edge x ((toBare A).app _ M)) {k k' : FinPointed.{u} × ULift.{u} Bool} (f : k ⟶ k')
    {P Y Y' Z : X _⦋0⦌} {w : Edge P Y} {m : Edge Y Z} {p : Edge P Y'} {v : Edge Y' Z}
    (hw : w.edge = (η.map (bareι A ≫ markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q _ (nerveEquiv.symm k))).edge)
    (hm : m.edge = (mapShape A M (linear.map f)).edge)
    (hp : p.edge = (ihomFamily.mapEdge q _ (bareFunctorOf A x) (nerve.edgeMk f)).edge)
    (hv : v.edge = (η.map (bareι A ≫ markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q _ (nerveEquiv.symm k'))).edge) :
    homMk w ≫ homMk m = homMk p ≫ homMk v := by
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app (toBare_functor (A := A)) (op ⦋0⦌)) M
  let j := bareι A ≫ markedFamily.ι q _ _
  let η₀ : Edge (j.app _ x) ((ihomFamily.restr q (nerveMap linear)
      (moduleShape_comp linear (𝟭 _))).app _ (functorOf A M)) := (η.map j).ofEq rfl hr
  have hη₀ : η₀.edge = (η.map j).edge := Edge.ofEq_edge (η.map j) rfl hr
  refine homMk_square_of_edge_eq (ihomFamily.homMk_map_evalAt_comp_mapEdge η₀ (nerve.edgeMk f))
    ?_ ?_ hp.symm ?_
  · exact (congrArg ((ihomFamily.evalAt q _ _).app _) hη₀).trans hw.symm
  · exact (mapEdge_restr_edge M f).trans hm.symm
  · exact (congrArg ((ihomFamily.evalAt q _ _).app _) hη₀).trans hv.symm

/-- The value of a map out of a free module. -/
theorem nonempty_freePair {x : (bare A) _⦋0⦌} {M : (modulesOver A) _⦋0⦌}
    (hx : (bareπ A).app _ x = (FinPointed.mk 1).vertex)
    (hM : (π A).app _ M = (FinPointed.mk 1).vertex) (η : Edge x ((toBare A).app _ M))
    (hη : (η.map (bareπ A)).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge)
    (φ : Edge ((freeTensorAdjunction A c).left.app _ x) M)
    (ε : Edge ((freeTensorAdjunction A c).left.app _ ((toBare A).app _ M)) M)
    (hε : ε.edge = ((freeTensorAdjunction A c).counit.component M).edge)
    (hφ : homMk φ = homMk (η.map (freeTensorAdjunction A c).left) ≫ homMk ε) :
    Nonempty (FreePair c η φ) := by
  obtain ⟨κ, w, hκ, hκq, hw, h⟩ := exists_functor_square c η φ ε hε hφ
  have hπ : (ihomFamily.π q _).app _ (Edge.id (bareFunctorOf A x)).edge =
      (nerve FinPointed.{u}).σ 0 (FinPointed.mk 1).vertex := by
    rw [Edge.id_edge, σ_naturality_apply, π_bareFunctorOf, hx]
  have hshape {k k' : FinPointed.{u} × ULift.{u} Bool} (f : k ⟶ k') :
      ((ihomFamily.mapEdge q _ (bareFunctorOf A x) (nerve.edgeMk f)).map q).edge =
        (nerve.edgeMk (smashForget.map (X := (linear.obj k, .mk 1)) (Y := (linear.obj k', .mk 1))
          (linear.map f, 𝟙 _))).edge := by
    refine (ihomFamily.map_mapEdge_edge _ _).trans ?_
    rw [hπ]
    exact moduleShape_edge _ _ _
  have hcart {k k' : FinPointed.{u} × ULift.{u} Bool} (f : k ⟶ k') (hf : f.1.IsInert) :
      (ihomFamily.mapEdge q _ (bareFunctorOf A x) (nerve.edgeMk f)).IsCoCartesian q := by
    have := ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
      ((bareι A).app _ x).property) (nerve.edgeMk f) ((isInert_linear_map_iff f).2 hf)
    exact this.of_edge_eq (ihomFamily.mapEdge_edge _ _).symm
  have halg : (ihomFamily.evalAt q _ algVertex).app _ (bareFunctorOf A x) =
      (value A algShape).app _ M := by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (bareι_evalAt_algVertex (A := A)) (op ⦋0⦌)) x).trans (.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app (value_algShape (A := A)) _) M).symm)
    exact congrArg ((base A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ _).app _)
      (hx.trans hM.symm)
  let p₀ := (ihomFamily.mapEdge q _ (bareFunctorOf A x) (nerve.edgeMk toNull)).ofEq rfl halg
  have hp₀ : p₀.edge = _ := Edge.ofEq_edge _ rfl halg
  have hval : (bareEval A).app _ ((toBare A).app _ M) = (value A modShape).app _ M :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((forgetTensor_def A).symm.trans
      (forgetTensor_eq_value A)) (op ⦋0⦌)) M
  have hev : (ihomFamily.evalAt q _ (nerveEquiv.symm (.mk 0, .up false))).app _
      (bareFunctorOf A x) = (bareEval A).app _ x := by
    rw [bareEval_def]
    rfl
  let p₁ := (ihomFamily.mapEdge q _ (bareFunctorOf A x) (nerve.edgeMk toMod)).ofEq rfl hev
  have hp₁ : p₁.edge = _ := Edge.ofEq_edge _ rfl hev
  refine ⟨{
    pair := _
    mul := κ
    toPairs := w
    fst := p₀
    snd := p₁
    val := (η.map (bareEval A)).ofEq rfl hval
    val_edge := Edge.ofEq_edge _ _ _
    isCoCartesian_mul := hκ
    map_mul := ?_
    map_toPairs := ?_
    isCoCartesian_fst := (hcart toNull isInert_toNull).of_edge_eq hp₀.symm
    map_fst := ?_
    isCoCartesian_snd := (hcart toMod isInert_toMod).of_edge_eq hp₁.symm
    map_snd := ?_
    mul_comp := h
    toPairs_comp_toAlg := ?_
    toPairs_comp_toModule := ?_ }⟩
  · rw [hκq, hπ, ← smashForget_map_action]
    exact moduleShape_edge (𝟭 _) _ _
  · refine (congrArg (q.app _) hw).trans ?_
    refine (congrArg (fun g ↦ g.app (op ⦋1⦌) η.edge) (bareι_evalAt_comp pairVertex)).trans ?_
    refine (congrArg ((CartesianMonoidalCategory.lift (const pairVertex.{u}) (𝟙 _) ≫
      moduleShape linear.{u}).app (op ⦋1⦌)) hη).trans ?_
    refine (congrArg (fun e ↦ (moduleShape linear.{u}).app (op ⦋1⦌)
      (e, (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge)) (const_app_one pairVertex.{u}
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge)).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (linear.{u}.prod (𝟭 FinPointed.{u}) ⋙ smashForget).map_id ((.mk 1, .up false), .mk 1)
  · rw [← smashForget_map_toAlg, ← linear_map_toNull]
    exact (congrArg (q.app _) hp₀).trans (hshape toNull)
  · rw [← smashForget_map_toModule, ← linear_map_toMod]
    exact (congrArg (q.app _) hp₁).trans (hshape toMod)
  · refine (homMk_comp_mapShape_eq η toNull (v := .id _) hw
      (congrArg (fun f ↦ (mapShape A M f).edge) linear_map_toNull.symm) hp₀
      ?_).trans ((congrArg (homMk p₀ ≫ ·) (homMk_id _)).trans (Category.comp_id _))
    refine .trans ?_ (congrArg (fun g ↦ g.app (op ⦋1⦌) η.edge)
      (bareι_evalAt_algVertex (A := A))).symm
    refine .trans ?_ (congrArg ((base A ≫ markedFamily.ι q _ _ ≫
      ihomFamily.evalAt q _ _).app (op ⦋1⦌)) hη).symm
    rw [Edge.id_edge, edgeMk_id]
    refine .trans ?_ (σ_naturality_apply _ _ _).symm
    refine congrArg (X.σ 0) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (value_algShape (A := A)) _) M).trans ?_
    exact congrArg ((base A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ _).app _) hM
  · refine homMk_comp_mapShape_eq η toMod hw
      (congrArg (fun f ↦ (mapShape A M f).edge) linear_map_toMod.symm) hp₁ ?_
    refine (Edge.ofEq_edge _ _ _).trans ?_
    rw [bareEval_def]

/-- The formula for the unit of the adjunction. -/
theorem exists_freePair_unit [(modulesOver A).Quasicategory] {x : (bare A) _⦋0⦌}
    (hx : (bareπ A).app _ x = (FinPointed.mk 1).vertex)
    {M : (modulesOver A) _⦋0⦌} (hM : M = (freeTensorAdjunction A c).left.app _ x)
    (hc : IsIso ((freeTensorAdjunction A c).zigzag x)) :
    ∃ (η : Edge x ((toBare A).app _ M)) (φ : Edge ((freeTensorAdjunction A c).left.app _ x) M),
      η.edge = ((freeTensorAdjunction A c).unit.component x).edge ∧ IsIso (homMk φ) ∧
        (φ.map (π A)).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge ∧
        Nonempty (FreePair c η φ) := by
  subst hM
  let L := freeTensorAdjunction A c
  have hr := freeTensorAdjunction_right A c
  have h₁ : (L.left ≫ L.right).app _ x = (toBare A).app _ (L.left.app _ x) := by
    rw [← hr]
    rfl
  have h₂ : (L.right ≫ L.left).app _ (L.left.app _ x) =
      L.left.app _ ((toBare A).app _ (L.left.app _ x)) := by
    rw [← hr]
    rfl
  let η := (L.unit.component x).ofEq rfl h₁
  have hη : η.edge = (L.unit.component x).edge := Edge.ofEq_edge _ rfl h₁
  let ε := (L.counit.component (L.left.app _ x)).ofEq h₂ rfl
  have hε : ε.edge = (L.counit.component (L.left.app _ x)).edge := Edge.ofEq_edge _ h₂ rfl
  obtain ⟨φ, hφ⟩ := homMk_surjective (homMk (η.map L.left) ≫ homMk ε)
  have hηq : (η.map (bareπ A)).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge := by
    refine (congrArg ((bareπ A).app _) hη).trans ((L.unit.map_component_edge ?_ x).trans ?_)
    · rw [L.unit_comp, Category.id_comp]
    · exact (congrArg ((nerve FinPointed.{u}).σ 0) hx).trans (edgeMk_id _).symm
  have hM : (π A).app _ (L.left.app _ x) = (FinPointed.mk 1).vertex :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app L.left_comp (op ⦋0⦌)) x).trans hx
  refine ⟨η, φ, hη, ?_, ?_, nonempty_freePair c hx hM η hηq φ ε hε hφ⟩
  · rw [hφ]
    rw [RelativeAdjunction.zigzag_def] at hc
    exact isIso_homMk_comp_homMk_of_edge_eq (e := (L.unit.component x).map L.left)
      (f := L.counit.component (L.left.app _ x)) (congrArg (L.left.app _) hη.symm) hε.symm hc
  · have h₁ : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (homMk (η.map L.left)) := by
      exact isHomLift_homMk_iff.2
        ((congrArg (fun f ↦ f.app (op ⦋1⦌) η.edge) L.left_comp).trans hηq)
    have h₂ : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (homMk ε) := by
      refine isHomLift_homMk_iff.2 ((congrArg ((π A).app _) hε).trans
        ((L.counit.map_component_edge ?_ _).trans ?_))
      · rw [L.counit_comp, Category.assoc, L.left_comp, L.right_comp]
      · refine .trans (congrArg ((nerve FinPointed.{u}).σ 0) ?_) (edgeMk_id _).symm
        exact (congrArg (fun f ↦ f.app (op ⦋0⦌) (L.left.app _ x)) (show
          (L.right ≫ L.left) ≫ π A = π A by
            rw [Category.assoc, L.left_comp, L.right_comp])).trans hM
    refine isHomLift_homMk_iff.1 ?_
    rw [hφ]
    exact (Category.comp_id (𝟙 (FinPointed.mk.{u} 1))) ▸ IsHomLift.comp _ _ _ _ _

end Free

end modulesOver

end SSet
