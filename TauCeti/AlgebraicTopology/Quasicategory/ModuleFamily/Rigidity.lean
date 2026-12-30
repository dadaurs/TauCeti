/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ModuleExtension
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.EndofunctorEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Rigidity of categories of modules

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C` with fibrewise
realizations. A symmetric monoidal functor `T : C ⟶ D` together with a map `φ` from `T A` to the
unit of `D` gives a symmetric monoidal functor `G : Mod_A(C) ⟶ D` with a natural transformation
`T M ⟶ G M` (`SSet.CoCartesianFunctor.exists_moduleExtension`). For `D = Mod_A(C)`, `T` the free
module functor and `φ` the multiplication `A ⊗ A ⟶ A`, the functor `G` should be the identity. We
show that `G` is an equivalence. This is the main point of the universal property of `Mod_A(C)`.

## Main results

* `SSet.modulesOver.isFiberwiseEquivalence_moduleExtension`

## References

* J. Lurie, *Higher Algebra*, Corollary 4.8.5.21.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet.modulesOver

open HomotopyCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal₃ :
    CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration

variable (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

omit [SymmetricMonoidal q] in
private lemma homMk_comp_comp_eq_id_of_edge_eq {x y z x' y' z' : X _⦋0⦌} [X.Quasicategory]
    {e : Edge x y} {f : Edge y z} {g : Edge z x} {e' : Edge x' y'} {f' : Edge y' z'}
    {g' : Edge z' x'} (h : (homMk e ≫ homMk f) ≫ homMk g = 𝟙 _) (he : e.edge = e'.edge)
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) :
    (homMk e' ≫ homMk f') ≫ homMk g' = 𝟙 _ := by
  obtain rfl : x = x' := by rw [← e.src_eq, he, e'.src_eq]
  obtain rfl : y = y' := by rw [← e.tgt_eq, he, e'.tgt_eq]
  obtain rfl : z = z' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl := Edge.ext he
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  exact h

/-- **Rigidity of `Mod_A(C)`.** There is a map `φ : A ⊗ A ⟶ A` of commutative algebras in `Mod_A(C)`
such that each symmetric monoidal endofunctor `G` of `Mod_A(C)` which corresponds to `φ` is an
equivalence. -/
theorem isFiberwiseEquivalence_moduleExtension [InnerFibration (π A)] :
    ∃ φ : Edge ((freeFunctor A hq c hs).mapAlgebras.app _ A) (unitAlgebra A hq),
      ∀ (G : CoCartesianFunctor (π A) (π A))
        (H : Homotopy (forgetTensor A ≫ (freeFunctor A hq c hs).hom) G.hom),
        G.PreservesFiberwiseRealizations → H.h ≫ π A = fst _ _ ≫ π A →
        self A ▷ _ ≫ H.h = CartesianMonoidalCategory.lift (fst _ _)
          (snd _ _ ≫ yonedaEquiv.symm φ.edge) ≫ univAlgebra (π A) →
        (∀ (x : (bare A) _⦋0⦌) (η : Edge ((bareEval A).app _ x) ((forgetTensor A).app _
            ((freeTensorAdjunction A c).left.app _ x))),
          η.edge = (bareEval A).app _ ((freeTensorAdjunction A c).unit.component x).edge →
          IsIso (homMk (η.map (freeFunctor A hq c hs).hom) ≫ homMk (H.component _))) →
        G.IsFiberwiseEquivalence := by
  have hi : InnerFibration q := SymmetricMonoidal.toCoCartesianFibration.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have := symmetricMonoidal A hq
  obtain ⟨φ, hφ⟩ := exists_algebraMap A hq c hs
  refine ⟨φ, fun G H hr hH hHs hHi ↦ ?_⟩
  -- The section of the unit algebra is preserved.
  have hG : self A ≫ G.hom = self A := by
    have h := congrArg (ι₁ ≫ ·) hHs
    simp only [ι₁_comp_assoc, H.h₁, comp_lift_assoc, ι₁_fst, Edge.ι₁_snd_yonedaEquiv_symm_edge φ]
      at h
    exact h.trans (algebraSection_unitAlgebra A hq)
  let h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom :=
    .mk' H.h (by rw [H.h₀, forgetTensor_eq_value, freeFunctor_hom]) H.h₁
  have hc (M : (modulesOver A) _⦋0⦌) : (h.component M).edge = (H.component M).edge := by
    rw [h.component_edge, H.component_edge, Homotopy.mk'_h]
  have hV : value A modShape = forgetTensor A := (forgetTensor_eq_value A).symm
  refine SymmetricMonoidalFunctor.isFiberwiseEquivalence_of_underlying G
    (isCategoricalEquivalence_fiberMap c hq hs hG
      (CoCartesianFunctor.preservesFiberwiseRealizations_iff.1 hr _) h hH (fun t ht ↦ ?_)
      fun x ↦ ?_)
  · let k : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
    have hVk : (value A modShape).app _ ((self A).app _ k) = (algebraSection A).app _ k :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) k) ((congrArg (self A ≫ ·) hV).trans (self_forgetTensor A))
    have hT : (algebraSection ((freeFunctor A hq c hs).mapAlgebras.app _ A)).app _ k =
        (s ≫ (freeTensorAdjunction A c).left).app _ ((algebraSection A).app _ k) :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) k)
        ((freeFunctor A hq c hs).algebraSection_mapAlgebras A)
    have hT' := congrArg ((s ≫ (freeTensorAdjunction A c).left).app _) hVk
    have hGk : G.hom.app _ ((self A).app _ k) = (self A).app _ k :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) k) hG
    let η := (freeUnit c hs).component ((algebraSection A).app _ k)
    have hηt := congrArg₂ (fun (f : modulesOver A ⟶ X) x ↦ f.app (op ⦋0⦌) x) hV hT.symm
    let η' := η.ofEq rfl hηt
    let ε := (h.component ((self A).app _ k)).ofEq (hT'.trans hT.symm) hGk
    have htt := congrArg₂ (fun (f : modulesOver A ⟶ X) x ↦ f.app (op ⦋0⦌) x) hV hGk
    let t' := t.ofEq htt hVk
    have hη : η'.edge = η.edge := Edge.ofEq_edge η rfl hηt
    have hε : ε.edge = (h.component ((self A).app _ k)).edge :=
      Edge.ofEq_edge _ (hT'.trans hT.symm) hGk
    have ht' : t'.edge = t.edge := Edge.ofEq_edge t htt hVk
    refine homMk_comp_comp_eq_id_of_edge_eq (hφ k η' ε t'
      (hη.trans (freeUnit_component_edge c hs _)) (hε.trans ((hc _).trans ?_))
      (ht'.trans (ht.trans ?_))) ?_ ?_ ht'
    · have hk := congrArg (fun f ↦ yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ f))
        hHs
      simp only [lift_whiskerRight_assoc, const_comp] at hk
      rw [H.component_edge]
      refine hk.trans ?_
      rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, yonedaEquiv_comp]
      refine congrArg ((univAlgebra (π A)).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
      · exact (σ_zero_eq_yonedaEquiv_const k).symm
      · refine Eq.trans ?_ (yonedaEquiv.apply_symm_apply φ.edge)
        exact (yonedaEquiv_comp _ _).symm.trans (congrArg yonedaEquiv
          (lift_snd (const k) (yonedaEquiv.symm φ.edge)))
    · rw [hVk]
    · exact hη.trans (congrArg (fun x ↦ ((freeUnit c hs).component x).edge) hVk.symm)
    · exact congrArg₂ (fun (f : modulesOver A ⟶ X) x ↦ f.app (op ⦋1⦌) x) hV.symm hε
  · have hx : (bareEval A).app _ (s.app _ x) = x := congrArg (fun f ↦ f.app (op ⦋0⦌) x) hs
    have hFx := congrArg (fun f ↦ f.app (op ⦋0⦌) ((s ≫ (freeTensorAdjunction A c).left).app _ x)) hV
    let η := ((freeUnit c hs).component x).ofEq hx.symm hFx
    have hη : η.edge = ((freeUnit c hs).component x).edge := Edge.ofEq_edge _ hx.symm hFx
    exact isIso_homMk_comp_homMk_of_edge_eq (e := η.map (freeFunctor A hq c hs).hom)
      (f := H.component _) (congrArg ((freeFunctor A hq c hs).hom.app _) hη)
      (hc _).symm
      (hHi (s.app _ x) η (hη.trans (freeUnit_component_edge c hs x)))

end SSet.modulesOver
