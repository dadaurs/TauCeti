/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Initial
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeValue
import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
public import TauCeti.CategoryTheory.Category.Pointed.SegalUnit
import Mathlib.Tactic.FinCases

/-!
# An algebra is the initial algebra in its modules

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C` with realizations which
are preserved by the tensor product. We show that `A`, as a commutative algebra in `Mod_A(C)`, is
the initial one. The initial commutative algebra sends all maps of finite pointed sets to
coCartesian edges, and a map of commutative algebras is an equivalence if it is one on underlying objects, so it
suffices that the unit map `A(⟨0⟩) ⟶ A(⟨1⟩)` of modules is coCartesian. For this we compare `A(⟨1⟩)`
with the free module on the unit of `C`: the comparison map is given by `A ⊗ 1 ⟶ A ⊗ A ⟶ A`, which
is an equivalence by the unitality of `A`.

## Main results

* `SSet.modulesOver.isCoCartesian_map_self_ofPoint`: the unit of `Mod_A(C)` is `A`.
* `SSet.modulesOver.isInitialVertex_selfAlgebra`: `A` is the initial commutative algebra in
  `Mod_A(C)`.

## References

* J. Lurie, *Higher Algebra*, Sections 3.2.1 and 3.4.4.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)

private lemma value_self (k : MarkedFinPointed.{u}) (n : FinPointed.{u}) :
    (value A k).app _ ((self A).app _ n.vertex) =
      (algebraSection A).app _ (smashForget.obj (k, n)).vertex := by
  refine (ihomFamily.ev_app_mk _ _).symm.trans ?_
  refine (congrArg (fun g : nerve MarkedFinPointed.{u} ⊗ nerve FinPointed.{u} ⟶ X ↦
    g.app (op ⦋0⦌) (nerveEquiv.symm k, n.vertex)) (self_ev A)).trans ?_
  exact congrArg ((algebraSection A).app _) (nerveEquiv.injective rfl)

private lemma mapShape_self_edge (n : FinPointed.{u}) {k k' : MarkedFinPointed.{u}} (f : k ⟶ k') :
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

/-- The functor from finite pointed sets to the homotopy category given by a commutative algebra. -/
private noncomputable abbrev hoSection : FinPointed.{u} ⥤ X.HomotopyCategory :=
  nerveHoFunctor (algebraSection A)

private lemma isHomLift_hoSection {m n : FinPointed.{u}} (f : m ⟶ n) :
    (toBase q).IsHomLift f ((hoSection A).map f) :=
  isHomLift_nerveHoFunctor_map (F := 𝟭 _) ((algebraSection_comp A).trans rfl) f

variable [CoCartesianFibration q]

omit [CoCartesianFibration q] in
private lemma isSegalCone_congr {y : X.HomotopyCategory} {z z' : Fin 2 → X.HomotopyCategory}
    {r : ∀ j, y ⟶ z j} {r' : ∀ j, y ⟶ z' j} (h : IsSegalCone (toBase q) r) (h₀ : z 0 = z' 0)
    (h₁ : z 1 = z' 1) (hr₀ : r 0 ≍ r' 0) (hr₁ : r 1 ≍ r' 1) : IsSegalCone (toBase q) r' := by
  obtain rfl : z = z' := funext fun j ↦ by
    fin_cases j
    exacts [h₀, h₁]
  obtain rfl : r = r' := funext fun j ↦ by
    fin_cases j
    exacts [eq_of_heq hr₀, eq_of_heq hr₁]
  exact h

/-- **The free module on the unit is `A`.** -/
private lemma isEquivalence_adjunct (hqS : IsSegal q) (c : UnitalCleavage q)
    {y : (bare A) _⦋0⦌}
    (o : Edge ((toBare A).app _ ((self A).app _ (FinPointed.mk 0).vertex)) y)
    (ho : (o.map (bareEval A)).IsCoCartesian q)
    (hoe : (o.map (bareπ A)).edge = (nerve.edgeMk ofPoint).edge)
    (η : Edge y ((toBare A).app _ ((self A).app _ (FinPointed.mk 1).vertex)))
    (hoη : homMk o ≫ homMk η = homMk (((nerve.edgeMk ofPoint).map (self A)).map (toBare A)))
    (φ : Edge ((freeTensorAdjunction A c).left.app _ y) ((self A).app _ (FinPointed.mk 1).vertex))
    (hφ : (φ.map (π A)).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge)
    (D : FreePair c η φ) : (φ.map (value A modShape)).IsEquivalence := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  let a := hoSection A
  have h₀ : (forgetTensor A).app _ ((self A).app _ (FinPointed.mk 0).vertex) =
      (algebraSection A).app _ (FinPointed.mk 0).vertex :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (self_forgetTensor A) (op ⦋0⦌)) _
  have h₀' : (bareEval A).app _ ((toBare A).app _ ((self A).app _ (FinPointed.mk 0).vertex)) =
      (algebraSection A).app _ (FinPointed.mk 0).vertex := by
    rw [← h₀, forgetTensor_def]
    rfl
  let S (n : ℕ) := (algebraSection A).app _ (FinPointed.mk.{u} n).vertex
  have e₂ : (value A actionShape).app _ ((self A).app _ (FinPointed.mk 1).vertex) = S 2 :=
    value_self A actionShape (.mk 1)
  have e₁ : (value A algShape).app _ ((self A).app _ (FinPointed.mk 1).vertex) = S 1 :=
    value_self A algShape (.mk 1)
  have e₀ : (value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex) = S 1 :=
    value_self A modShape (.mk 1)
  let W := D.toPairs.ofEq rfl e₂
  let P₀ := D.fst.ofEq rfl e₁
  let b := D.val.ofEq rfl e₀
  let o' := (o.map (bareEval A)).ofEq h₀' rfl
  let t := (φ.map (value A modShape)).ofEq rfl e₀
  have hW : W.edge = D.toPairs.edge := Edge.ofEq_edge _ rfl e₂
  have hP₀ : P₀.edge = D.fst.edge := Edge.ofEq_edge _ rfl e₁
  have hb : b.edge = D.val.edge := Edge.ofEq_edge _ rfl e₀
  have ho' : o'.edge = (o.map (bareEval A)).edge := Edge.ofEq_edge _ h₀' rfl
  have ht : t.edge = (φ.map (value A modShape)).edge := Edge.ofEq_edge _ rfl e₀
  let p : ∀ j : Fin 2, Edge D.pair (![S 1, (bareEval A).app _ y] j) :=
    Fin.cases P₀ fun j ↦ Fin.cases D.snd (fun j ↦ j.elim0) j
  have hp (j : Fin 2) : (p j).IsCoCartesian q := by
    fin_cases j
    · exact D.isCoCartesian_fst.of_edge_eq hP₀.symm
    · exact D.isCoCartesian_snd
  have hpe (j : Fin 2) : ((p j).map q).edge = (nerve.edgeMk (projTwo j)).edge := by
    fin_cases j
    · exact (congrArg (q.app _) hP₀).trans D.map_fst
    · exact D.map_snd
  have hP : q.app _ D.pair = (FinPointed.mk 2).vertex :=
    (D.snd.map q).src_eq.symm.trans ((congrArg ((nerve FinPointed.{u}).δ 1) D.map_snd).trans
      (nerve.edgeMk (projTwo 1)).src_eq)
  have hSc : IsSegalCone (toBase q) fun j : Fin 2 ↦ a.map (projTwo j) := by
    refine hqS.isSegalCone_homMk_projTwo ?_ (fun j ↦ (nerve.edgeMk (projTwo j)).map _)
      (fun j ↦ isCoCartesian_map_algebraSection A _ ?_) fun j ↦ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (algebraSection_comp A) (op ⦋0⦌)) _
    · exact (FinPointed.inert_iff _).2 (isInert_projTwo j)
    · exact congrArg (fun g : nerve FinPointed.{u} ⟶ _ ↦ g.app (op ⦋1⦌)
        (nerve.edgeMk (projTwo j)).edge) (algebraSection_comp A)
  have hpS : IsSegalCone (toBase q) fun j ↦ homMk (p j) := hqS.isSegalCone_homMk_projTwo hP p hp hpe
  let B : X.HomotopyCategory := mk ((bareEval A).app _ y)
  let p' : ∀ j : Fin 2, mk D.pair ⟶ ![a.obj (.mk 1), B] j :=
    Fin.cases (homMk P₀) fun j ↦ Fin.cases (homMk D.snd) (fun j ↦ j.elim0) j
  have hoη' : homMk (o.map (bareEval A)) ≫ homMk (η.map (bareEval A)) =
      homMk ((((nerve.edgeMk ofPoint).map (self A)).map (toBare A)).map (bareEval A)) := by
    have h := congrArg (mapHomotopyCategory (bareEval A)).map hoη
    rw [Functor.map_comp] at h
    exact h
  have hs : IsIso (homMk t) := by
    refine MarkedFinPointed.isIso_of_unit (Q := toBase q) a (isHomLift_hoSection A) hSc (homMk W) ?_
      p' ?_ ?_ (homMk o') ?_ (homMk b) ?_ ?_ ?_ (homMk D.mul) ?_ (homMk t) ?_ ?_ ?_
    · exact isHomLift_homMk_iff.2 ((congrArg (q.app _) hW).trans D.map_toPairs)
    · intro j
      fin_cases j
      · exact isHomLift_homMk_iff.2 (hpe 0)
      · exact isHomLift_homMk_iff.2 (hpe 1)
    · exact isSegalCone_congr hpS rfl rfl .rfl .rfl
    · refine isHomLift_homMk_iff.2 ((congrArg (q.app _) ho').trans (.trans ?_ hoe))
      exact congrArg (fun g ↦ g.app (op ⦋1⦌) o.edge) (bareEval_comp A)
    · refine homMk_comp_homMk_eq_of_edge_eq ho'.symm (D.val_edge.symm.trans hb.symm) ?_ hoη'
      refine .trans ?_ (congrArg (fun g ↦ g.app (op ⦋1⦌) (nerve.edgeMk ofPoint).edge)
        (self_forgetTensor A))
      rw [forgetTensor_def]
      rfl
    · refine homMk_comp_homMk_eq_of_edge_eq hW.symm ?_ hP₀.symm D.toPairs_comp_toAlg
      refine (mapShape_self_edge A _ _).trans ?_
      exact congrArg (fun f ↦ ((nerve.edgeMk f).map (algebraSection A)).edge) smashForget_map_toAlg
    · refine homMk_square_of_edge_eq D.toPairs_comp_toModule hW.symm ?_ rfl hb.symm
      refine (mapShape_self_edge A _ _).trans ?_
      exact congrArg (fun f ↦ ((nerve.edgeMk f).map (algebraSection A)).edge)
        smashForget_map_toModule
    · exact D.isCoCartesian_mul.isStronglyCocartesian_homMk D.map_mul
    · refine isHomLift_homMk_iff.2 ((congrArg (q.app _) ht).trans (.trans ?_ hφ))
      exact congrArg (fun g ↦ g.app (op ⦋1⦌) φ.edge) ((congrArg (· ≫ q)
        (forgetTensor_eq_value A).symm).trans (forgetTensor_comp A))
    · refine homMk_square_of_edge_eq D.mul_comp rfl ht.symm hW.symm ?_
      refine (mapShape_self_edge A _ _).trans ?_
      exact congrArg (fun f ↦ ((nerve.edgeMk f).map (algebraSection A)).edge)
        smashForget_map_action
    · intro j hj hj₀ hj₁
      obtain ⟨j', rfl⟩ := homMk_surjective (x := S 1) (y := D.pair) j
      obtain ⟨m, hm⟩ := homMk_surjective (a.map toPoint ≫ homMk o')
      obtain ⟨m'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hm.symm
      have hmc : m.IsCoCartesian q :=
        (isCoCartesian_map_algebraSection A (nerve.edgeMk toPoint) ((FinPointed.inert_iff _).2
          isInert_toPoint)).of_compStruct (ho.of_edge_eq ho'.symm) m'
      refine Edge.IsCoCartesian.isStronglyCocartesian_homMk ?_ (isHomLift_homMk_iff.1 hj)
      refine hqS.isCoCartesian_of_projTwo hP j' p hp hpe
        (Fin.cases (.id _) fun j ↦ Fin.cases m (fun j ↦ j.elim0) j) ?_ ?_
      · intro j
        fin_cases j
        · exact (Edge.isEquivalence_id _).isCoCartesian q
        · exact hmc
      · intro j
        fin_cases j
        · exact hj₀.trans (homMk_id _).symm
        · exact hj₁.trans hm.symm
  exact (Edge.isEquivalence_iff_of_edge_eq ht).1
    ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk t).2 hs)

private lemma map_component_edge {Y Z B : SSet.{u}} {p : Z ⟶ B} {f g : Y ⟶ Z}
    (H : Homotopy f g) (hH : H.h ≫ p = fst _ _ ≫ f ≫ p) (y : Y _⦋0⦌) :
    ((H.component y).map p).edge = B.σ 0 (p.app _ (f.app _ y)) := by
  rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH,
    lift_fst_assoc, const_comp, σ_zero_eq_yonedaEquiv_const]
  rfl

end SSet.modulesOver

namespace SSet.modulesOver

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)
  [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

include hq in
/-- **The unit of `Mod_A(C)` is `A`.** The map `A(⟨0⟩) ⟶ A(⟨1⟩)` of modules is coCartesian. -/
theorem isCoCartesian_map_self_ofPoint :
    ((nerve.edgeMk ofPoint).map (self A)).IsCoCartesian (π A) := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hqS : IsSegal q := SymmetricMonoidal.isSegal
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have hi : InnerFibration q := hq'.toInnerFibration
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have hi'' : InnerFibration (bareπ A) := hb.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  let L := freeTensorAdjunction A c
  let So := (nerve.edgeMk ofPoint.{u}).map (self A)
  have hs (n : FinPointed.{u}) : (π A).app _ ((self A).app _ n.vertex) = n.vertex :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (self_π A) (op ⦋0⦌)) n.vertex
  have hso : (So.map (π A)).edge = (nerve.edgeMk ofPoint.{u}).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (self_π A) (op ⦋1⦌)) _
  have hsb : ((So.map (toBare A)).map (bareπ A)).edge = (nerve.edgeMk ofPoint.{u}).edge :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toBare_bareπ A) (op ⦋1⦌)) _).trans hso
  obtain ⟨y, o, ho, hoe, hy⟩ := nerve.exists_isCoCartesian_lift_edgeMk (q := bareπ A)
    (y := (toBare A).app _ ((self A).app _ (FinPointed.mk 0).vertex))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (toBare_bareπ A) (op ⦋0⦌)) _).trans (hs _))
    ofPoint
  have hoc : (toBase (bareπ A)).IsStronglyCocartesian ofPoint (homMk o) :=
    ho.isStronglyCocartesian_homMk hoe
  have hsL : (toBase (bareπ A)).IsHomLift ofPoint (homMk (So.map (toBare A))) :=
    isHomLift_homMk_iff.2 hsb
  obtain ⟨χ, ⟨hχ, hoχ⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property (toBase (bareπ A))
    ofPoint (homMk o) (𝟙 _) _ (Category.comp_id _).symm (homMk (So.map (toBare A)))
  obtain ⟨η, rfl⟩ := homMk_surjective χ
  have hη := isHomLift_homMk_iff.1 hχ
  have hηL : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (homMk (η.map L.left)) :=
    isHomLift_homMk_iff.2 ((congrArg (fun g ↦ g.app (op ⦋1⦌) η.edge) L.left_comp).trans hη)
  have hr (n : FinPointed.{u}) : (L.right ≫ L.left).app _ ((self A).app _ n.vertex) =
      L.left.app _ ((toBare A).app _ ((self A).app _ n.vertex)) := by
    rw [← freeTensorAdjunction_right A c]
    rfl
  let ε (n : FinPointed.{u}) := (L.counit.component ((self A).app _ n.vertex)).ofEq (hr n) rfl
  have hε (n : FinPointed.{u}) :
      (ε n).edge = (L.counit.component ((self A).app _ n.vertex)).edge :=
    Edge.ofEq_edge _ (hr n) rfl
  have hεπ (n : FinPointed.{u}) :
      ((ε n).map (π A)).edge = (nerve FinPointed.{u}).σ 0 n.vertex := by
    refine (congrArg ((π A).app _) (hε n)).trans ((map_component_edge L.counit ?_ _).trans
      (congrArg _ ?_))
    · rw [L.counit_comp, Category.assoc, L.left_comp, L.right_comp]
    · refine (congrArg (fun g ↦ g.app (op ⦋0⦌) ((self A).app _ n.vertex)) (show
        (L.right ≫ L.left) ≫ π A = π A by
          rw [Category.assoc, L.left_comp, L.right_comp])).trans (hs n)
  have hnat : homMk ((So.map (toBare A)).map L.left) ≫ homMk (ε (.mk 1)) =
      homMk (ε (.mk 0)) ≫ homMk So := by
    refine homMk_square_of_edge_eq (L.counit.homMk_component_naturality So) ?_ (hε _).symm
      (hε _).symm rfl
    rw [← freeTensorAdjunction_right A c]
    rfl
  obtain ⟨φ, hφ⟩ := homMk_surjective (homMk (η.map L.left) ≫ homMk (ε (.mk 1)))
  have hoφ : homMk (o.map L.left) ≫ homMk φ = homMk (ε (.mk 0)) ≫ homMk So := by
    rw [hφ, ← hnat, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    have h := congrArg (mapHomotopyCategory L.left).map hoχ
    rw [Functor.map_comp] at h
    exact h
  have hεL : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (homMk (ε (.mk 1))) :=
    isHomLift_homMk_iff.2 ((hεπ _).trans (nerve.σ_zero_nerveEquiv_symm _))
  have hφL : (toBase (π A)).IsHomLift (𝟙 (FinPointed.mk.{u} 1)) (homMk φ) := by
    rw [hφ]
    exact IsHomLift.comp_lift_id_right (toBase (π A)) _ _ _
  have hφπ := isHomLift_homMk_iff.1 hφL
  obtain ⟨D⟩ := nonempty_freePair c hy (hs _) η hη φ (ε (.mk 1)) (hε _) hφ
  have hφe : φ.IsEquivalence := by
    refine isEquivalence_of_map_forgetTensor A hq φ ?_
    rw [forgetTensor_eq_value]
    exact isEquivalence_adjunct A hqS c o (isCoCartesian_map_bareEval A ho) hoe η hoχ φ hφπ D
  have hε₀ : (ε (.mk 0)).IsEquivalence :=
    (symmetricMonoidal A hq).isSegal.isEquivalence_of_map_eq_id _ (hεπ _)
  obtain ⟨m, hm⟩ := homMk_surjective (homMk (o.map L.left) ≫ homMk φ)
  obtain ⟨d⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hm.symm
  obtain ⟨d'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hm.trans hoφ).symm
  exact (hε₀.isCoCartesian (π A)).right_of_compStruct ((L.isCoCartesian_map
    (isIso_zigzag_freeTensorAdjunction A c) ho).of_compStruct (hφe.isCoCartesian (π A)) d) d'

/-- **The commutative algebra `A` is the initial commutative algebra in `Mod_A(C)`.** -/
theorem isInitialVertex_selfAlgebra :
    (algebraFunctors (π A)).IsInitialVertex (selfAlgebra A hq) := by
  have hs' := symmetricMonoidal A hq
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have : (algebraFunctors (π A)).Quasicategory := inferInstance
  obtain ⟨I, hI, hIm⟩ := algebraFunctors.exists_isInitialVertex (π A)
  obtain ⟨e⟩ := hI.nonempty_edge (selfAlgebra A hq)
  refine (Edge.IsEquivalence.isInitialVertex_iff (e := e) ?_).1 hI
  refine algebraFunctors.isEquivalence_of_evalAt_one e ?_
  let ψ := e.map (markedFamily.ι (π A) _ _)
  let f := nerve.edgeMk ofPoint.{u}
  have hS : (ihomFamily.mapEdge (π A) algebraShape ((markedFamily.ι (π A) _ _).app _
      (selfAlgebra A hq)) f).IsCoCartesian (π A) := by
    refine (isCoCartesian_map_self_ofPoint A hq).of_edge_eq ?_
    refine Eq.trans ?_ (ihomFamily.mapEdge_edge _ _).symm
    refine (congrArg (fun g ↦ g.app (op ⦋1⦌) f.edge) (lift_selfAlgebra_ev A hq)).symm.trans ?_
    exact congrArg (fun z ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌) (f.edge, z))
      (const_app_one _ f.edge)
  have hG : (ihomFamily.mapEdge (π A) algebraShape ((markedFamily.ι (π A) _ _).app _ I)
      f).IsCoCartesian (π A) :=
    (ihomFamily.preservesMarked_iff.1 hIm f (Set.mem_univ _)).of_edge_eq
      (ihomFamily.mapEdge_edge _ _).symm
  have hψ (n : FinPointed.{u}) :
      ((ψ.map (ihomFamily.evalAt (π A) algebraShape n.vertex)).map (π A)).edge =
        (nerve FinPointed.{u}).σ 0 n.vertex :=
    (ihomFamily.map_map_evalAt_edge ψ _).trans rfl
  have h₀ := hs'.isSegal.isEquivalence_of_map_eq_id _ (hψ (.mk 0))
  have hsq := ihomFamily.homMk_map_evalAt_comp_mapEdge ψ f
  obtain ⟨m, hm⟩ := homMk_surjective (homMk (ψ.map (ihomFamily.evalAt (π A) algebraShape
    (FinPointed.mk 0).vertex)) ≫ homMk (ihomFamily.mapEdge (π A) algebraShape _ f))
  obtain ⟨d⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hm.symm
  obtain ⟨d'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hm.trans hsq).symm
  have h₁ := (hG.right_of_compStruct ((h₀.isCoCartesian (π A)).of_compStruct hS d)
    d').isStronglyCocartesian_homMk ((hψ (.mk 1)).trans (nerve.σ_zero_nerveEquiv_symm _))
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
    (Functor.IsStronglyCocartesian.isIso_of_base_isIso (toBase (π A))
      (𝟙 (FinPointed.mk.{u} 1)) (homMk (ψ.map (ihomFamily.evalAt (π A) algebraShape
        (FinPointed.mk 1).vertex))))

end SSet.modulesOver
