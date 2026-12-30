/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeValue
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyHoFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor

/-!
# The action on a commutative algebra in modules

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C`, and let `B` be a
commutative algebra in `Mod_A(C)`, with its map `s : A ⟶ B`. We show that the action `A ⊗ B ⟶ B` is
the composite of `s ⊗ B` and the multiplication of `B`. In terms of the quasicategory `X` over
`N(Fin_*)`, the values of `B` form a functor `(S, n) ↦ B(n)(S)` on finite pointed sets with a marked
point and finite pointed sets, over the smash product. In the homotopy category this functor
satisfies the Segal condition, and we apply the statement for such functors.

## Main definitions

* `SSet.modulesOver.algebraModule A n`: the value at `n` of a commutative algebra in modules.
* `SSet.modulesOver.mapValue B g`: the map between underlying values given by `g`.

## Main results

* `SSet.modulesOver.exists_mapShape_action_eq`: the formula for the action.

## References

* J. Lurie, *Higher Algebra*, Section 3.4.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

/-- The values of the module `A` are the values of the commutative algebra `A`. -/
lemma value_self (k : MarkedFinPointed.{u}) (n : FinPointed.{u}) :
    (value A k).app _ ((self A).app _ n.vertex) =
      (algebraSection A).app _ (smashForget.obj (k, n)).vertex := by
  refine (ihomFamily.ev_app_mk _ _).symm.trans ?_
  refine (congrArg (fun g : nerve MarkedFinPointed.{u} ⊗ nerve FinPointed.{u} ⟶ X ↦
    g.app (op ⦋0⦌) (nerveEquiv.symm k, n.vertex)) (self_ev A)).trans ?_
  exact congrArg ((algebraSection A).app _) (nerveEquiv.injective rfl)

lemma mapShape_self_edge (n : FinPointed.{u}) {k k' : MarkedFinPointed.{u}} (f : k ⟶ k') :
    (mapShape A ((self A).app _ n.vertex) f).edge = ((nerve.edgeMk
      (smashForget.map (X := (k, n)) (Y := (k', n)) (f, 𝟙 n))).map (algebraSection A)).edge := by
  refine (ihomFamily.mapEdge_edge _ _).trans ?_
  have h := congrArg (fun g : nerve MarkedFinPointed.{u} ⊗ nerve FinPointed.{u} ⟶ X ↦
    g.app (op ⦋1⦌) ((nerve.edgeMk f).edge, (nerve.edgeMk (𝟙 n)).edge)) (self_ev A)
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun z ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌)
      ((nerve.edgeMk f).edge, z)) ?_
    rw [Edge.id_edge]
    refine (σ_naturality_apply (self A ≫ toModuleFamily A ≫ markedFamily.ι q _ _) 0
      n.vertex).symm.trans ?_
    exact congrArg ((self A ≫ toModuleFamily A ≫ markedFamily.ι q _ _).app (op ⦋1⦌))
      (nerve.σ_zero_nerveEquiv_symm n)
  · refine congrArg ((algebraSection A).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The functors `(S, n) ↦ B(n)(S)` given by commutative algebras `B` in modules. -/
private noncomputable def actionFamily : nerve (MarkedFinPointed.{u} × FinPointed.{u}) ⊗
    ihomFamily (π A) algebraShape ⟶ X :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ nerveMap (CategoryTheory.Prod.fst _ _))
    (CartesianMonoidalCategory.lift (fst _ _ ≫ nerveMap (CategoryTheory.Prod.snd _ _)) (snd _ _) ≫
      ihomFamily.ev (π A) algebraShape ≫ toModuleFamily A ≫ markedFamily.ι q _ _) ≫
        ihomFamily.ev q _

private lemma actionFamily_comp : actionFamily A ≫ q = fst _ _ ≫ nerveMap smashForget := by
  have h : ihomFamily.ev (π A) algebraShape ≫ toModuleFamily A ≫ markedFamily.ι q _ _ ≫
      ihomFamily.π q _ = fst _ _ := by
    have h' := toModuleFamily_ι_π (A := A)
    rw [Category.assoc] at h'
    rw [h', ihomFamily.ev_comp]
    exact whiskerLeft_fst _ _
  simp only [Category.assoc] at h
  rw [actionFamily, Category.assoc, ihomFamily.ev_comp, lift_whiskerLeft_assoc]
  simp only [Category.assoc]
  rw [h, lift_fst]
  rfl

private abbrev pt (k : MarkedFinPointed.{u}) (n : FinPointed.{u}) :
    (nerve (MarkedFinPointed.{u} × FinPointed.{u})) _⦋0⦌ := nerveEquiv.symm (k, n)

variable {A}

/-- The value of a commutative algebra in modules. -/
private noncomputable abbrev valueAt (n : FinPointed.{u})
    (B : (ihomFamily (π A) algebraShape) _⦋0⦌) :
    (modulesOver A) _⦋0⦌ := (ihomFamily.evalAt (π A) algebraShape n.vertex).app _ B

private lemma actionFamily_app (k : MarkedFinPointed.{u}) (n : FinPointed.{u})
    (B : (ihomFamily (π A) algebraShape) _⦋0⦌) :
    (actionFamily A).app _ (pt k n, B) = (value A k).app _ (valueAt n B) := by
  refine Eq.trans ?_ (ihomFamily.ev_app_mk _ _)
  have h : (ihomFamily.ev (π A) algebraShape).app _ (n.vertex, B) = valueAt n B :=
    ihomFamily.ev_app_mk _ _
  refine congrArg₂ (fun x y ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋0⦌) (x, y))
    (nerveEquiv.injective rfl) (congrArg (functorOf A) (Eq.trans ?_ h))
  exact congrArg (fun x ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋0⦌) (x, B))
    (nerveEquiv.injective rfl)

private lemma edgeMk_fst {k k' : MarkedFinPointed.{u}} {n n' : FinPointed.{u}} (f : k ⟶ k')
    (g : n ⟶ n') : (nerveMap (CategoryTheory.Prod.fst _ _)).app (op ⦋1⦌)
      (nerve.edgeMk (show ((k, n) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (k', n') from
        (f, g))).edge = (nerve.edgeMk f).edge :=
  nerveMap_app_mk₁ _ _

private lemma edgeMk_snd {k k' : MarkedFinPointed.{u}} {n n' : FinPointed.{u}} (f : k ⟶ k')
    (g : n ⟶ n') : (nerveMap (CategoryTheory.Prod.snd _ _)).app (op ⦋1⦌)
      (nerve.edgeMk (show ((k, n) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (k', n') from
        (f, g))).edge = (nerve.edgeMk g).edge :=
  nerveMap_app_mk₁ _ _

private lemma edgeMk_id (n : FinPointed.{u}) :
    (nerve.edgeMk (𝟙 n)).edge = (Edge.id n.vertex).edge :=
  (nerve.σ_zero_nerveEquiv_symm n).symm.trans (Edge.id_edge _).symm

variable (A) in
private noncomputable abbrev G :
    modulesOver A ⟶ ihomFamily q (moduleShape (𝟭 MarkedFinPointed.{u})) :=
  toModuleFamily A ≫ markedFamily.ι q _ _

private lemma actionFamily_shape_edge {k k' : MarkedFinPointed.{u}} (f : k ⟶ k')
    (n : FinPointed.{u}) (B : (ihomFamily (π A) algebraShape) _⦋0⦌) :
    (((nerve.edgeMk (show ((k, n) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (k', n) from
      (f, 𝟙 n))).tensor (Edge.id B)).map (actionFamily A)).edge =
        (mapShape A (valueAt n B) f).edge := by
  refine Eq.trans ?_ (ihomFamily.mapEdge_edge _ _).symm
  refine congrArg₂ (fun x y ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌) (x, y))
    (edgeMk_fst _ _) ?_
  have h₁ : (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌)
      ((nerve.edgeMk (𝟙 n)).edge, (Edge.id B).edge) = (modulesOver A).σ 0 (valueAt n B) := by
    refine (congrArg (fun x ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌)
      (x, (Edge.id B).edge)) (edgeMk_id n)).trans ?_
    refine (ihomFamily.tensor_id_map_ev_edge (Edge.id B) n.vertex).trans ?_
    rw [Edge.map_id, Edge.id_edge]
  refine (congrArg (fun x ↦ (G A).app (op ⦋1⦌) ((ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌)
    (x, (Edge.id B).edge))) (edgeMk_snd _ _)).trans ?_
  refine (congrArg ((G A).app (op ⦋1⦌)) h₁).trans ?_
  rw [Edge.id_edge]
  exact σ_naturality_apply (G A) 0 _

private lemma actionFamily_section_edge (k : MarkedFinPointed.{u}) {n n' : FinPointed.{u}}
    (g : n ⟶ n') (B : (ihomFamily (π A) algebraShape) _⦋0⦌) :
    (((nerve.edgeMk (show ((k, n) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (k, n') from
      (𝟙 k, g))).tensor (Edge.id B)).map (actionFamily A)).edge =
        ((ihomFamily.mapEdge (π A) algebraShape B (nerve.edgeMk g)).map (value A k)).edge := by
  refine Eq.trans ?_ (ihomFamily.tensor_id_map_ev_edge
    ((ihomFamily.mapEdge (π A) algebraShape B (nerve.edgeMk g)).map (G A)) (nerveEquiv.symm k))
  refine congrArg₂ (fun x y ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌) (x, y))
    ((edgeMk_fst _ _).trans ((nerve.σ_zero_nerveEquiv_symm k).symm.trans (Edge.id_edge _).symm)) ?_
  refine congrArg ((G A).app (op ⦋1⦌)) (.trans ?_ (ihomFamily.mapEdge_edge _ _).symm)
  exact congrArg (fun x ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌)
    (x, (Edge.id B).edge)) (edgeMk_snd _ _)

private lemma actionFamily_param_edge (k : MarkedFinPointed.{u}) (n : FinPointed.{u})
    {B B' : (ihomFamily (π A) algebraShape) _⦋0⦌} (s : Edge B B') :
    (((Edge.id (pt k n)).tensor s).map (actionFamily A)).edge =
      ((s.map (ihomFamily.evalAt (π A) algebraShape n.vertex)).map (value A k)).edge := by
  refine Eq.trans ?_ (ihomFamily.tensor_id_map_ev_edge
    ((s.map (ihomFamily.evalAt (π A) algebraShape n.vertex)).map (G A)) (nerveEquiv.symm k))
  have h₀ : (Edge.id (pt k n)).edge = (nerve.edgeMk (show ((k, n) :
      MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (k, n) from (𝟙 k, 𝟙 n))).edge :=
    (Edge.id_edge _).trans (nerve.σ_zero_nerveEquiv_symm (k, n))
  refine (congrArg (fun x ↦ (actionFamily A).app (op ⦋1⦌) (x, s.edge)) h₀).trans ?_
  refine congrArg₂ (fun x y ↦ (ihomFamily.ev q (moduleShape (𝟭 _))).app (op ⦋1⦌) (x, y))
    ((edgeMk_fst _ _).trans ((nerve.σ_zero_nerveEquiv_symm k).symm.trans (Edge.id_edge _).symm)) ?_
  refine congrArg ((G A).app (op ⦋1⦌)) (.trans ?_ (ihomFamily.tensor_id_map_ev_edge s n.vertex))
  exact congrArg (fun x ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌) (x, s.edge))
    ((edgeMk_snd _ _).trans (edgeMk_id n))

/-- The marked edges give coCartesian edges. -/
private lemma isCoCartesian_actionFamily [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)
    (B : (algebraFunctors (π A)) _⦋0⦌) {x y : MarkedFinPointed.{u} × FinPointed.{u}} (r : x ⟶ y)
    (h₁ : r.1.hom.IsInert) (h₂ : r.2.IsInert) : (((nerve.edgeMk r).tensor (Edge.id
      ((markedFamily.ι (π A) _ _).app _ B))).map (actionFamily A)).IsCoCartesian q := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  let B' := (markedFamily.ι (π A) _ _).app _ B
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff
    (show ((x.1, x.2) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (y.1, x.2) from (r.1, 𝟙 _))
    (show ((y.1, x.2) : MarkedFinPointed.{u} × FinPointed.{u}) ⟶ (y.1, y.2) from (𝟙 _, r.2))
    r).2 (Prod.ext (Category.comp_id _) (Category.id_comp _))
  refine Edge.IsCoCartesian.of_compStruct ?_ ?_ ((c.tensor (.idComp (Edge.id B'))).map
    (actionFamily A))
  · refine Edge.IsCoCartesian.of_edge_eq ?_ (actionFamily_shape_edge r.1 x.2 B').symm
    exact (ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
      ((toModuleFamily A).app _ (valueAt x.2 B')).property) (nerve.edgeMk r.1) h₁).of_edge_eq
        (ihomFamily.mapEdge_edge _ _).symm
  · refine Edge.IsCoCartesian.of_edge_eq ?_ (actionFamily_section_edge y.1 r.2 B').symm
    refine isCoCartesian_map_evalAt A hq ((algebraFunctors.isCoCartesian_map_ev B h₂).of_edge_eq
      (ihomFamily.mapEdge_edge _ _).symm) ?_ _
    have h : ((ihomFamily.mapEdge (π A) algebraShape B' (nerve.edgeMk r.2)).map (π A)).edge =
        (nerve.edgeMk r.2).edge := ihomFamily.map_mapEdge_edge _ _
    exact (congrArg (fun e : ComposableArrows FinPointed.{u} 1 ↦ FinPointed.inert e.hom) h).mpr
      ((FinPointed.inert_iff _).2 h₂)

/-- The functor to the homotopy category given by a commutative algebra in modules satisfies the
Segal condition. -/
private lemma isSegalAction [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)
    (B : (algebraFunctors (π A)) _⦋0⦌) : IsSegalAction (toBase q)
      (familyHoFunctor (actionFamily A) ((markedFamily.ι (π A) _ _).app _ B)) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hqS : IsSegal q := SymmetricMonoidal.isSegal
  intro n y z r hz hr hu
  refine .of_equiv Equiv.ulift.{u} (hqS.isSegalCone_homMk
    (fun j : ULift.{u} (Fin n) ↦ smashForget.map (r j.down)) (fun j ↦ hr j.down) (fun i ↦
      (Equiv.ulift.existsUnique_congr fun {_} ↦ Iff.rfl).2 (hu i.succ (Fin.succ_ne_zero i))) ?_ _
        (fun j ↦ ?_) fun j ↦ ?_)
  · refine (congrArg (fun g : nerve (MarkedFinPointed.{u} × FinPointed.{u}) ⊗
      ihomFamily (π A) algebraShape ⟶ _ ↦ g.app (op ⦋0⦌) (nerveEquiv.symm y,
        (markedFamily.ι (π A) _ _).app _ B)) (actionFamily_comp A)).trans ?_
    exact nerveEquiv.injective rfl
  · have h := Nat.mul_ne_zero_iff.1 ((hz j.down).trans_ne one_ne_zero)
    obtain ⟨h₁, h₂⟩ := FinPointed.Hom.IsInert.of_smash_map (hr j.down) h.1 h.2
    exact isCoCartesian_actionFamily hq B (r j.down) h₁ h₂
  · exact isHomLift_homMk_iff.1 (isHomLift_familyHoFunctor_map _ (actionFamily_comp A) _ _)

private lemma lift_const_actionFamily [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q) :
    CartesianMonoidalCategory.lift (𝟙 _) (const ((markedFamily.ι (π A) _ _).app _
      (selfAlgebra A hq))) ≫ actionFamily A = nerveMap smashForget ≫ algebraSection A := by
  have h : CartesianMonoidalCategory.lift (𝟙 _) (const ((markedFamily.ι (π A) _ _).app _
      (selfAlgebra A hq))) ≫ CartesianMonoidalCategory.lift (fst _ _ ≫
        nerveMap (CategoryTheory.Prod.snd MarkedFinPointed.{u} FinPointed.{u})) (snd _ _) ≫
          ihomFamily.ev (π A) algebraShape =
            nerveMap (CategoryTheory.Prod.snd MarkedFinPointed.{u} FinPointed.{u}) ≫ self A := by
    rw [← lift_selfAlgebra_ev A hq, comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.id_comp, comp_const, Category.comp_id]
  rw [actionFamily, comp_lift_assoc, lift_fst_assoc, Category.id_comp]
  have h' := congrArg (fun g ↦ CartesianMonoidalCategory.lift
    (nerveMap (CategoryTheory.Prod.fst MarkedFinPointed.{u} FinPointed.{u}))
      (nerveMap (CategoryTheory.Prod.snd _ _)) ≫ g) (self_ev A)
  refine Eq.trans ?_ h'
  rw [lift_whiskerLeft_assoc]
  refine congrArg (fun g ↦ CartesianMonoidalCategory.lift _ g ≫ _) ?_
  have h₂ := congrArg (· ≫ G A) h
  simpa only [Category.assoc] using h₂

private lemma actionFamily_self [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)
    (e : (nerve (MarkedFinPointed.{u} × FinPointed.{u})) _⦋1⦌) : (actionFamily A).app (op ⦋1⦌)
      ((e, (Edge.id ((markedFamily.ι (π A) _ _).app _ (selfAlgebra A hq))).edge) :
        (nerve (MarkedFinPointed.{u} × FinPointed.{u}) ⊗
          ihomFamily (π A) algebraShape : SSet.{u}) _⦋1⦌) =
        (algebraSection A).app (op ⦋1⦌) ((nerveMap smashForget).app (op ⦋1⦌) e) := by
  let b := (markedFamily.ι (π A) algebraShape algebraInertEdges).app (op ⦋0⦌) (selfAlgebra A hq)
  have h₁ := congrArg (fun g : nerve (MarkedFinPointed.{u} × FinPointed.{u}) ⟶ X ↦
    g.app (op ⦋1⦌) e) (lift_const_actionFamily (A := A) hq)
  have h₂ : (const b : nerve (MarkedFinPointed.{u} × FinPointed.{u}) ⟶ _).app (op ⦋1⦌) e =
    (Edge.id b).edge := const_app_one b e
  rw [← h₂]
  exact h₁

private lemma actionFamily_self_zero [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)
    (x : MarkedFinPointed.{u} × FinPointed.{u}) : (actionFamily A).app (op ⦋0⦌)
      (nerveEquiv.symm x, (markedFamily.ι (π A) _ _).app _ (selfAlgebra A hq)) =
        (algebraSection A).app _ (smashForget.obj x).vertex := by
  refine (actionFamily_app x.1 x.2 _).trans (.trans ?_ (value_self A x.1 x.2))
  refine congrArg ((value A x.1).app _) ((ihomFamily.ev_app_mk _ _).symm.trans ?_)
  refine .trans ?_ (congrArg (fun g ↦ g.app (op ⦋0⦌) x.2.vertex) (lift_selfAlgebra_ev A hq))
  exact (congrArg ((ihomFamily.ev (π A) algebraShape).app _)
    (lift_id_const_app_zero _ x.2.vertex)).symm

private noncomputable def algebraEdge [SymmetricMonoidal q]
    (hq : HasFiberwiseRealizations q) {B : (algebraFunctors (π A)) _⦋0⦌}
    (s : Edge (selfAlgebra A hq) B) (x : MarkedFinPointed.{u} × FinPointed.{u}) :
    Edge ((algebraSection A).app _ (smashForget.obj x).vertex)
      ((actionFamily A).app _ (nerveEquiv.symm x, (markedFamily.ι (π A) _ _).app _ B)) :=
  (((Edge.id (nerveEquiv.symm x)).tensor (s.map (markedFamily.ι (π A) _ _))).map
    (actionFamily A)).ofEq (actionFamily_self_zero hq x) rfl

private lemma algebraEdge_edge [SymmetricMonoidal q]
    (hq : HasFiberwiseRealizations q) {B : (algebraFunctors (π A)) _⦋0⦌}
    (s : Edge (selfAlgebra A hq) B) (x : MarkedFinPointed.{u} × FinPointed.{u}) :
    (algebraEdge hq s x).edge = (((Edge.id (nerveEquiv.symm x)).tensor
      (s.map (markedFamily.ι (π A) _ _))).map (actionFamily A)).edge :=
  Edge.ofEq_edge _ (actionFamily_self_zero hq x) rfl

/-- The transformation given by a map from the commutative algebra `A` to `B`. -/
private noncomputable def algebraTransformation [SymmetricMonoidal q]
    (hq : HasFiberwiseRealizations q) {B : (algebraFunctors (π A)) _⦋0⦌}
    (s : Edge (selfAlgebra A hq) B) : smashForget ⋙ nerveHoFunctor (algebraSection A) ⟶
      familyHoFunctor (actionFamily A) ((markedFamily.ι (π A) _ _).app _ B) where
  app x := homMk (algebraEdge hq s x)
  naturality x y f := by
    have h := (familyHoFunctorMap (actionFamily A) (s.map (markedFamily.ι (π A) _ _))).naturality f
    refine homMk_square_of_edge_eq h ?_ (algebraEdge_edge hq s y).symm
      (algebraEdge_edge hq s x).symm rfl
    refine (actionFamily_self hq _).trans (congrArg ((algebraSection A).app _) ?_)
    exact nerveMap_app_mk₁ smashForget f

/-- A functor which lies over `G`, up to equality of objects, is a lift of `G`. -/
private noncomputable def isoOfIsHomLift {C : Type u} [Category.{u} C] {𝒳 S : Type*}
    [Category* 𝒳] [Category* S] {Q : 𝒳 ⥤ S} (Φ : C ⥤ 𝒳) (F : C ⥤ S)
    (h : ∀ {x y : C} (f : x ⟶ y), Q.IsHomLift (F.map f) (Φ.map f)) : Φ ⋙ Q ≅ F :=
  NatIso.ofComponents (fun x ↦ eqToIso (IsHomLift.domain_eq Q (F.map (𝟙 x)) (Φ.map (𝟙 x))))
    fun {x y} f ↦ by
      have := h f
      rw [Functor.comp_map, IsHomLift.fac' Q (F.map f) (Φ.map f)]
      simp

variable (A) in
/-- The module underlying a commutative algebra in modules. -/
noncomputable abbrev algebraModule (n : FinPointed.{u}) : algebraFunctors (π A) ⟶ modulesOver A :=
  algebraFunctors.eval (π A) n.vertex

/-- The map between underlying values of a commutative algebra in modules. -/
noncomputable abbrev mapValue (B : (algebraFunctors (π A)) _⦋0⦌) {m n : FinPointed.{u}}
    (g : m ⟶ n) : Edge ((value A modShape).app _ ((algebraModule A m).app _ B))
      ((value A modShape).app _ ((algebraModule A n).app _ B)) :=
  (ihomFamily.mapEdge (π A) algebraShape ((markedFamily.ι (π A) _ _).app _ B)
    (nerve.edgeMk g)).map (value A modShape)

/-- **The action on a commutative algebra in modules.** Let `B` be a commutative algebra in
`Mod_A(C)`, and let `s` be the map from `A` to `B`. The action of `A` on `B` is the composite of the
map given by `s` and the multiplication of `B`. -/
theorem exists_mapShape_action_eq [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)
    {B : (algebraFunctors (π A)) _⦋0⦌} (s : Edge (selfAlgebra A hq) B)
    (s₁ : Edge ((value A algShape).app _ ((algebraModule A (.mk 1)).app _ B))
      ((value A modShape).app _ ((algebraModule A (.mk 1)).app _ B)))
    (hs₁ : s₁.edge = ((s.map (algebraModule A (.mk 1))).map (value A modShape)).edge) :
    ∃ w : Edge ((value A actionShape).app _ ((algebraModule A (.mk 1)).app _ B))
        ((value A modShape).app _ ((algebraModule A (.mk 2)).app _ B)),
      (w.map q).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 2))).edge ∧
      homMk w ≫ homMk (mapValue B (projTwo 0)) = homMk (mapShape A _ toAlg) ≫ homMk s₁ ∧
      homMk w ≫ homMk (mapValue B (projTwo 1)) = homMk (mapShape A _ toModule) ∧
      homMk w ≫ homMk (mapValue B foldTwo) = homMk (mapShape A _ action) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  let B' := (markedFamily.ι (π A) algebraShape algebraInertEdges).app _ B
  let s' := s.map (markedFamily.ι (π A) algebraShape algebraInertEdges)
  let Φ := familyHoFunctor (actionFamily A) B'
  let a := nerveHoFunctor (algebraSection A)
  let H : smashForget ⋙ a ⟶ Φ := algebraTransformation hq s
  have hΦL {x y : MarkedFinPointed.{u} × FinPointed.{u}} (f : x ⟶ y) :
      (toBase q).IsHomLift (smashForget.map f) (Φ.map f) :=
    isHomLift_familyHoFunctor_map _ (actionFamily_comp A) _ _
  have haL {m n : FinPointed.{u}} (f : m ⟶ n) : (toBase q).IsHomLift f (a.map f) :=
    isHomLift_nerveHoFunctor_map (F := 𝟭 _) ((algebraSection_comp A).trans rfl) f
  let e : Φ ⋙ toBase q ≅ smashForget := isoOfIsHomLift Φ smashForget hΦL
  let e' : a ⋙ toBase q ≅ 𝟭 _ := isoOfIsHomLift a (𝟭 _) haL
  have hHL (x : MarkedFinPointed.{u} × FinPointed.{u}) :
      (toBase q).map (H.app x) ≫ e.hom.app x = e'.hom.app (smashForget.obj x) := by
    have h : (toBase q).IsHomLift (𝟙 (smashForget.obj x)) (H.app x) :=
      isHomLift_homMk_iff.2 ((congrArg (q.app _) (algebraEdge_edge hq s x)).trans
        (isHomLift_homMk_iff.1 (isHomLift_familyHoFunctorMap_app _ (actionFamily_comp A) s' x)))
    rw [IsHomLift.fac' (toBase q) (𝟙 (smashForget.obj x)) (H.app x)]
    simp [e, e', isoOfIsHomLift]
  let M (n : FinPointed.{u}) := (algebraModule A n).app _ B
  have hM (k : MarkedFinPointed.{u}) (n : FinPointed.{u}) :
      (actionFamily A).app _ (pt k n, B') = (value A k).app _ (M n) := actionFamily_app k n B'
  have hH (k : MarkedFinPointed.{u}) (n : FinPointed.{u}) : (algebraEdge hq s (k, n)).edge =
      ((s.map (algebraModule A n)).map (value A k)).edge :=
    (algebraEdge_edge hq s (k, n)).trans (actionFamily_param_edge k n s')
  have hHa : (algebraEdge hq s (algShape, .mk 1)).edge =
      (Edge.id ((value A algShape).app _ (M (.mk 1)))).edge := by
    refine (hH _ _).trans ?_
    let g := base A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ (FinPointed.mk 1).vertex
    have hg {n : SimplexCategoryᵒᵖ} (z : (modulesOver A).obj n) :
        (value A algShape).app n z = g.app n ((π A).app n z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (value_algShape (A := A)) n) z
    have h₁ : (π A).app _ (s.map (algebraModule A (.mk 1))).edge =
        (nerve FinPointed.{u}).σ 0 (FinPointed.mk 1).vertex :=
      ihomFamily.map_map_evalAt_edge s' (FinPointed.mk 1).vertex
    have h₂ : (π A).app _ (M (.mk 1)) = (FinPointed.mk 1).vertex := by
      refine ((s.map (algebraModule A (.mk 1))).map (π A)).tgt_eq.symm.trans ?_
      exact (congrArg ((nerve FinPointed.{u}).δ 0) h₁).trans (δ_comp_σ_self_apply (0 : Fin 1) _)
    refine (hg _).trans ((congrArg (g.app _) h₁).trans ((σ_naturality_apply g 0 _).trans ?_))
    rw [Edge.id_edge]
    exact congrArg (X.σ 0) ((congrArg (g.app _) h₂).symm.trans (hg _).symm)
  have hiso : IsIso (H.app (algShape.{u}, FinPointed.mk.{u} 1)) := by
    refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ?_
    exact (Edge.isEquivalence_iff_of_edge_eq hHa).2 (Edge.isEquivalence_id _)
  let σ₁ := s₁.ofEq (hM algShape (.mk 1)).symm (hM modShape (.mk 1)).symm
  have hσ₁ : σ₁.edge = s₁.edge := Edge.ofEq_edge _ (hM algShape (.mk 1)).symm
    (hM modShape (.mk 1)).symm
  have hHs : inv (H.app (algShape, .mk 1)) ≫ H.app (modShape, .mk 1) = homMk σ₁ := by
    refine (IsIso.inv_comp_eq _).2 ?_
    refine (homMk_comp_homMk_eq_of_edge_eq (e := .id _) (f := s₁) (g := s₁) hHa.symm hσ₁.symm
      (hs₁.trans (hH _ _).symm) ?_).symm
    rw [homMk_id, Category.id_comp]
  obtain ⟨w, hw, h₀, h₁, h₂⟩ := (isSegalAction hq B).exists_action_eq e e' H hHL
  obtain ⟨w, rfl⟩ := homMk_surjective (x := (actionFamily A).app _ (pt actionShape (.mk 1), B'))
    (y := (actionFamily A).app _ (pt modShape (.mk 2), B')) w
  have hwe := Edge.ofEq_edge w (hM actionShape (.mk 1)) (hM modShape (.mk 2))
  refine ⟨w.ofEq (hM actionShape (.mk 1)) (hM modShape (.mk 2)), ?_, ?_, ?_, ?_⟩
  · have h : (toBase q).IsHomLift (𝟙 (FinPointed.mk.{u} 2)) (homMk w) := by
      have h₃ := (Iso.eq_comp_inv (e.app (modShape, .mk 2))).2 hw
      have hobj (x : MarkedFinPointed.{u} × FinPointed.{u}) :
          (toBase q).obj (Φ.obj x) = smashForget.obj x :=
        have := hΦL (𝟙 x)
        IsHomLift.domain_eq (toBase q) (smashForget.map (𝟙 x)) (Φ.map (𝟙 x))
      refine IsHomLift.of_fac' (toBase q) _ _ (hobj (actionShape, FinPointed.mk 1))
        (hobj (modShape, FinPointed.mk 2)) (h₃.trans ?_)
      simp only [e, isoOfIsHomLift, NatIso.ofComponents_hom_app, eqToIso.hom, Iso.app_inv,
        NatIso.ofComponents_inv_app, eqToIso.inv, Category.id_comp]
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    exact (congrArg (q.app _) hwe).trans (isHomLift_homMk_iff.1 h)
  · refine homMk_square_of_edge_eq (h₀.trans (congrArg (_ ≫ ·) hHs)) hwe.symm
      (actionFamily_section_edge _ _ _) (actionFamily_shape_edge _ _ _) hσ₁
  · exact homMk_comp_homMk_eq_of_edge_eq hwe.symm (actionFamily_section_edge _ _ _)
      (actionFamily_shape_edge _ _ _) h₁
  · exact homMk_comp_homMk_eq_of_edge_eq hwe.symm (actionFamily_section_edge _ _ _)
      (actionFamily_shape_edge _ _ _) h₂

end SSet.modulesOver
