/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Coproduct
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverBase
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.AlgebraAction
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeValue

/-!
# The algebra underlying a free commutative algebra in modules

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory with fibrewise geometric realizations
which are preserved by the tensor product, and let `A` be a commutative algebra. The free
commutative algebra in `A`-modules on a commutative algebra `B` has underlying algebra `A ⊗ B`,
and this is the coproduct of `A` and `B`. The value of the algebra at `⟨1⟩` is the free module
`A ⊗ B`, and the action of `A` on an algebra `B'` in modules is multiplication by the image of `A`
in `B'`. Hence the map `A ⊗ B ⟶ B' ⊗ B' ⟶ B'` is an equivalence.

## Main results

* `SSet.modulesOver.exists_isUniversalArrow_diagonal`: the maps from `A` and `B` to the algebra
  underlying the free algebra on `B` exhibit it as the coproduct of `A` and `B`.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.4.7 and Corollary 3.4.1.7.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open HomotopyCategory moduleFamily algebraDoubles algebraPairs

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} (A : (commAlgebras q : SSet) _⦋0⦌)
  [SymmetricMonoidal q] (hq : HasFiberwiseRealizations q)

omit [SymmetricMonoidal q] in
private lemma mapEdge_edge_congr {Y : SSet.{u}} (p : Y ⟶ nerve FinPointed.{u})
    (B : (algebraFunctors p) _⦋0⦌) {m n m' n' : (nerve FinPointed.{u}) _⦋0⦌} {g : Edge m n}
    {g' : Edge m' n'} (h : g.edge = g'.edge) :
    (ihomFamily.mapEdge p algebraShape ((markedFamily.ι p _ _).app _ B) g).edge =
      (ihomFamily.mapEdge p algebraShape ((markedFamily.ι p _ _).app _ B) g').edge :=
  (ihomFamily.mapEdge_edge _ _).trans ((congrArg (fun z ↦ (ihomFamily.ev p algebraShape).app
    (op ⦋1⦌) (z, (Edge.id ((markedFamily.ι p _ _).app _ B)).edge)) h).trans
      (ihomFamily.mapEdge_edge _ _).symm)

/-- The structure maps of the commutative algebra underlying an algebra in modules. -/
private lemma mapEdge_algebraForget_edge (B : (algebraFunctors (π A)) _⦋0⦌)
    {m n : (nerve FinPointed.{u}) _⦋0⦌} (g : Edge m n) :
    (ihomFamily.mapEdge q algebraShape ((markedFamily.ι q _ _).app _
      ((algebraForget A hq).app _ B)) g).edge =
      ((ihomFamily.mapEdge (π A) algebraShape ((markedFamily.ι (π A) _ _).app _ B) g).map
        (value A modShape)).edge := by
  refine (ihomFamily.mapEdge_edge _ _).trans ?_
  have h := congrArg (fun f : nerve FinPointed.{u} ⊗ algebraFunctors (π A) ⟶ X ↦
    f.app (op ⦋1⦌) (g.edge, (Edge.id B).edge)) (algebraForget_ev A hq)
  rw [forgetTensor_eq_value] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg (fun z ↦ (ihomFamily.ev q algebraShape).app (op ⦋1⦌) (g.edge, z)) ?_
    rw [Edge.id_edge, Edge.id_edge]
    exact (σ_naturality_apply (algebraForget A hq ≫ markedFamily.ι q _ _) 0 B).symm
  · refine congrArg ((value A modShape).app (op ⦋1⦌)) (.trans ?_ (ihomFamily.mapEdge_edge _ _).symm)
    refine congrArg (fun z ↦ (ihomFamily.ev (π A) algebraShape).app (op ⦋1⦌) (g.edge, z)) ?_
    rw [Edge.id_edge, Edge.id_edge]
    exact (σ_naturality_apply (markedFamily.ι (π A) algebraShape algebraInertEdges) 0 B)

private lemma eval_algebraForget (n : FinPointed.{u}) :
    algebraForget A hq ≫ algebraFunctors.eval q n.vertex =
      algebraModule A n ≫ value A modShape := by
  rw [algebraForget_evalAt, forgetTensor_eq_value]

omit [SymmetricMonoidal q] in
private lemma π_algebraModule (B : (algebraFunctors (π A)) _⦋0⦌) (n : FinPointed.{u}) :
    (π A).app _ ((algebraModule A n).app _ B) = n.vertex := by
  refine (congrArg ((π A).app _) (ihomFamily.ev_app_mk _ _)).symm.trans ?_
  exact congrArg (fun g : nerve FinPointed.{u} ⊗ ihomFamily (π A) algebraShape ⟶ _ ↦
    g.app (op ⦋0⦌) (n.vertex, (markedFamily.ι (π A) _ _).app _ B)) (ihomFamily.ev_comp _ _)

private lemma algebraModule_selfAlgebra (n : FinPointed.{u}) :
    (algebraModule A n).app _ (selfAlgebra A hq) = (self A).app _ n.vertex := by
  refine (ihomFamily.ev_app_mk _ _).symm.trans ?_
  refine .trans ?_ (congrArg (fun g ↦ g.app (op ⦋0⦌) n.vertex) (lift_selfAlgebra_ev A hq))
  exact (congrArg ((ihomFamily.ev (π A) algebraShape).app _)
    (lift_id_const_app_zero _ n.vertex)).symm

/-- **The underlying algebra of the free algebra on `B` is the coproduct of `A` and `B`.** Here the
map from `A` is the image of any map to `B'` from `A`, regarded as an algebra in modules over
itself. -/
theorem exists_isUniversalArrow_diagonal (B : (algebraFunctors q) _⦋0⦌) :
    ∃ (B' : (algebraFunctors (π A)) _⦋0⦌) (e : Edge B ((algebraForget A hq).app _ B')),
      IsUniversalArrow (algebraForget A hq) e ∧ ∀ (s : Edge (selfAlgebra A hq) B')
        (η : Edge ((((toAlgebraFunctors q).app _ A, B) :
          (algebraFunctors q ⊗ algebraFunctors q : SSet.{u}) _⦋0⦌))
            ((diagonal (algebraFunctors q)).app _ ((algebraForget A hq).app _ B'))),
        η.edge.1 = (s.map (algebraForget A hq)).edge → η.edge.2 = e.edge →
          IsUniversalArrow (diagonal (algebraFunctors q)) η := by
  have hq' : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hi : InnerFibration q := hq'.toInnerFibration
  have hi' : InnerFibration (π A) := hπ.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage q
  obtain ⟨B₁, B', e, he, hk⟩ := exists_isUniversalArrow_algebraForget A hq c B
  refine ⟨B', e, he, fun s η hη₁ hη₂ ↦ ?_⟩
  let L := freeTensorAdjunction A c
  let x := (algebraFunctors.eval (bareπ A) (FinPointed.mk 1).vertex).app _ B₁
  let M := (algebraModule A (.mk 1)).app _ B'
  obtain ⟨hM, heM⟩ := hk (FinPointed.mk 1).vertex
  change M = L.left.app _ x at hM
  have hπm (B : (algebraFunctors (π A)) _⦋0⦌) (n : FinPointed.{u}) :
      (π A).app _ ((algebraModule A n).app _ B) = n.vertex := π_algebraModule A B n
  have hx : (bareπ A).app _ x = (FinPointed.mk 1).vertex := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app L.left_comp (op ⦋0⦌)) x).symm.trans ?_
    exact (congrArg ((π A).app _) hM).symm.trans (hπm B' _)
  obtain ⟨η₀, φ, hη₀, hφ, -, ⟨D⟩⟩ := exists_freePair_unit c hx hM
    (isIso_zigzag_freeTensorAdjunction A c x)
  have hs₀ : (value A modShape).app _ ((algebraModule A (.mk 1)).app _ (selfAlgebra A hq)) =
      (value A algShape).app _ M := by
    have h₀ : (algebraModule A (.mk 1)).app _ (selfAlgebra A hq) =
        (self A).app _ (FinPointed.mk 1).vertex := algebraModule_selfAlgebra A hq _
    rw [h₀]
    refine (value_self A modShape (.mk 1)).trans ((value_self A algShape (.mk 1)).symm.trans ?_)
    rw [value_algShape]
    refine congrArg ((base A ≫ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ _).app _) ?_
    exact (congrArg ((π A).app _) h₀).symm.trans ((hπm _ _).trans (hπm B' _).symm)
  let s₁ := ((s.map (algebraModule A (.mk 1))).map (value A modShape)).ofEq hs₀ rfl
  have hs₁ : s₁.edge = ((s.map (algebraModule A (.mk 1))).map (value A modShape)).edge :=
    Edge.ofEq_edge _ hs₀ rfl
  obtain ⟨w, hw, hw₀, hw₁, hw₂⟩ := exists_mapShape_action_eq hq s s₁ hs₁
  have hwL : (toBase q).IsHomLift (𝟙 (FinPointed.mk.{u} 2)) (homMk w) := isHomLift_homMk_iff.2 hw
  have hDL : (toBase q).IsHomLift (𝟙 (FinPointed.mk.{u} 2)) (homMk D.toPairs) :=
    isHomLift_homMk_iff.2 D.map_toPairs
  obtain ⟨u, hu⟩ := homMk_surjective (homMk D.toPairs ≫ homMk w)
  have huL : (toBase q).IsHomLift (𝟙 (FinPointed.mk.{u} 2)) (homMk u) := by
    rw [hu]
    exact IsHomLift.comp_lift_id_right (toBase q) _ _ _
  obtain ⟨v, hv⟩ := homMk_surjective (homMk D.mul ≫ homMk (φ.map (value A modShape)))
  have hvc : v.IsCoCartesian q := by
    obtain ⟨d⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hv.symm
    exact D.isCoCartesian_mul.of_compStruct ((((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk
      φ).2 hφ).map _).isCoCartesian q) d
  -- The relations.
  have hu₀ : homMk u ≫ homMk (mapValue B' (projTwo 0)) = homMk D.fst ≫ homMk s₁ := by
    rw [hu, Category.assoc, hw₀, ← Category.assoc, D.toPairs_comp_toAlg]
  have hu₁ : homMk u ≫ homMk (mapValue B' (projTwo 1)) = homMk D.snd ≫ homMk D.val := by
    rw [hu, Category.assoc, hw₁, D.toPairs_comp_toModule]
  have hu₂ : homMk u ≫ homMk (mapValue B' foldTwo) = homMk v := by
    rw [hu, Category.assoc, hw₂, hv, D.mul_comp]
  -- The values of the algebras.
  have hU (n : FinPointed.{u}) : (value A modShape).app _ ((algebraModule A n).app _ B') =
      (algebraFunctors.eval q n.vertex).app _ ((algebraForget A hq).app _ B') :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (eval_algebraForget A hq n) (op ⦋0⦌)) B').symm
  have hUA : (value A algShape).app _ M =
      (algebraFunctors.eval q (FinPointed.mk 1).vertex).app _ ((toAlgebraFunctors q).app _ A) := by
    rw [← algebraForget_selfAlgebra A hq]
    exact hs₀.symm.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (eval_algebraForget A hq (.mk 1)) (op ⦋0⦌)) _).symm
  have hUB : (bareEval A).app _ x =
      (algebraFunctors.eval q (FinPointed.mk 1).vertex).app _ B := by
    refine ((L.unit.component x).map (bareEval A)).src_eq.symm.trans (.trans ?_
      (e.map (algebraFunctors.eval q (FinPointed.mk 1).vertex)).src_eq)
    exact congrArg (X.δ 1) heM.symm
  let R := (algebraForget A hq).app _ B'
  have hoo : (nerveMap FinPointed.wedge.{u}).app _ oneOne = (FinPointed.mk 2).vertex :=
    nerveEquiv.injective rfl
  have hUo : (value A modShape).app _ ((algebraModule A (.mk 2)).app _ B') =
      (algebraFunctors.eval q ((nerveMap FinPointed.wedge.{u}).app _ oneOne)).app _ R := by
    rw [hoo]
    exact hU _
  let p : ∀ b, Edge D.pair ((algebraFunctors.eval q (FinPointed.mk 1).vertex).app _
      ((proj q b).app _ (((toAlgebraFunctors q).app _ A, B) :
        (algebraFunctors q ⊗ algebraFunctors q : SSet.{u}) _⦋0⦌))) := fun b ↦ match b with
    | false => D.fst.ofEq rfl hUA
    | true => D.snd.ofEq rfl hUB
  have hp₀ : (p false).edge = D.fst.edge := Edge.ofEq_edge _ rfl hUA
  have hp₁ : (p true).edge = D.snd.edge := Edge.ofEq_edge _ rfl hUB
  let f : ∀ b, Edge ((proj q b).app _ (((toAlgebraFunctors q).app _ A, B) :
      (algebraFunctors q ⊗ algebraFunctors q : SSet.{u}) _⦋0⦌)) R := fun b ↦ match b with
    | false => η.map (proj q false)
    | true => η.map (proj q true)
  have hpe₀ : (projEdge.{u} false).edge = (nerve.edgeMk (projTwo 0)).edge :=
    congrArg (fun g ↦ (nerve.edgeMk g).edge) (FinPointed.hom_ext (by decide))
  have hpe₁ : (projEdge.{u} true).edge = (nerve.edgeMk (projTwo 1)).edge :=
    congrArg (fun g ↦ (nerve.edgeMk g).edge) (FinPointed.hom_ext (by decide))
  have hfe : (foldEdge.{u}).edge = (nerve.edgeMk foldTwo).edge :=
    congrArg (fun g ↦ (nerve.edgeMk g).edge) ((FinPointed.wedgeAdjunction_counit_app (.mk 1)).trans
      (FinPointed.hom_ext (by decide)))
  have hR {m n : (nerve FinPointed.{u}) _⦋0⦌} {m' n' : FinPointed.{u}} {a : Edge m n}
      {b : m' ⟶ n'} (h : (nerve.edgeMk b).edge = a.edge) : (mapValue B' b).edge =
        (ihomFamily.mapEdge q algebraShape ((markedFamily.ι q _ _).app _ R) a).edge := by
    refine .trans ?_ (mapEdge_algebraForget_edge A hq B' a).symm
    exact congrArg ((value A modShape).app _) (mapEdge_edge_congr (π A) B' h)
  have hu' : (u.ofEq rfl hUo).edge = u.edge := Edge.ofEq_edge u rfl hUo
  have hv' : (v.ofEq rfl (hU _)).edge = v.edge := Edge.ofEq_edge v rfl (hU _)
  refine isUniversalArrow_diagonal η f (fun b ↦ by cases b <;> rfl) p (fun b ↦ ?_) (fun b ↦ ?_)
    (u.ofEq rfl hUo) ?_ (fun b ↦ ?_) (v := v.ofEq rfl (hU _)) ?_ (hvc.of_edge_eq hv'.symm)
  · cases b
    · exact D.isCoCartesian_fst.of_edge_eq hp₀.symm
    · exact D.isCoCartesian_snd.of_edge_eq hp₁.symm
  · cases b
    · exact (congrArg (q.app _) hp₀).trans (D.map_fst.trans hpe₀.symm)
    · exact (congrArg (q.app _) hp₁).trans (D.map_snd.trans hpe₁.symm)
  · refine (congrArg (q.app _) hu').trans ((isHomLift_homMk_iff.1 huL).trans ?_)
    rw [hoo]
    exact (nerve.σ_zero_nerveEquiv_symm _).symm
  · cases b
    · refine homMk_square_of_edge_eq hu₀ hu'.symm (hR hpe₀.symm) hp₀.symm ?_
      refine hs₁.trans (Eq.trans ?_ (congrArg ((algebraFunctors.eval q _).app _) hη₁).symm)
      exact (congrArg (fun g : algebraFunctors (π A) ⟶ X ↦ g.app (op ⦋1⦌) s.edge)
        (eval_algebraForget A hq (.mk 1))).symm
    · refine homMk_square_of_edge_eq hu₁ hu'.symm (hR hpe₁.symm) hp₁.symm ?_
      refine D.val_edge.trans ((congrArg ((bareEval A).app _) hη₀).trans ?_)
      exact heM.symm.trans (congrArg ((algebraFunctors.eval q _).app _) hη₂).symm
  · exact homMk_comp_homMk_eq_of_edge_eq hu'.symm (hR hfe.symm) hv'.symm hu₂

end SSet.modulesOver
