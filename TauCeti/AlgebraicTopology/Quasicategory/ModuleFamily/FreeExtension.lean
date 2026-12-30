/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeCounit
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.ModuleExtension
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeComparison
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Symmetric monoidal functors out of categories of modules, as extensions of functors from `C`

Let `T : C ⟶ D` be a symmetric monoidal functor which preserves realizations, let `A` be a
commutative algebra in `C`, and let `φ : T A ⟶ u` be a map to a unit algebra of `D`. We show that
there is a symmetric monoidal functor `G : Mod_A(C) ⟶ D` with an equivalence `L : T ≃ G(A ⊗ -)`
such that `φ` is the composite of `L` at `A` and the image under `G` of the canonical map of
algebras `A ⊗ A ⟶ A`. The canonical map is the counit `ε : A ⊗ M ⟶ M` for the module `M = A`. All
identities hold in the homotopy category of functors over the finite pointed sets, hence, after
restriction to the algebra `A`, in the homotopy category of commutative algebras.

## Main definitions and results

* `SSet.modulesOver.freeUnitHom`: the unit `x ⟶ A ⊗ x`.
* `SSet.modulesOver.exists_freeCounitHom`: the counit `A ⊗ M ⟶ M` and the triangle identity.
* `SSet.CoCartesianFunctor.exists_freeExtension`: the functor `G`.

## References

* J. Lurie, *Higher Algebra*, Sections 4.8.4 and 4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory LiftCategory moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} [SymmetricMonoidal q]

namespace modulesOver

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal₄ :
    CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration

variable (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

/-- The unit `x ⟶ A ⊗ x` of the free modules, as a homotopy. -/
noncomputable def freeUnitHomotopy :
    Homotopy (𝟙 X) ((freeFunctor A hq c hs).hom ≫ forgetTensor A) :=
  .mk' (freeUnit c hs).h (freeUnit c hs).h₀
    (by rw [(freeUnit c hs).h₁, freeFunctor_hom, forgetTensor_eq_value])

lemma freeUnitHomotopy_h : (freeUnitHomotopy A hq c hs).h = (freeUnit c hs).h := (rfl)

lemma freeUnitHomotopy_h_comp : (freeUnitHomotopy A hq c hs).h ≫ q = fst _ _ ≫ q :=
  freeUnit_h_comp c hs

/-- The unit `x ⟶ A ⊗ x` of the free modules, as a morphism of functors over the finite pointed
sets. -/
@[expose]
noncomputable def freeUnitHom : of (p := q) (r := q) (𝟙 X) (Category.id_comp q) ⟶
    of ((freeFunctor A hq c hs).hom ≫ forgetTensor A)
      (by rw [Category.assoc, forgetTensor_comp, CoCartesianFunctor.hom_comp]) :=
  homClass (freeUnitHomotopy A hq c hs) (freeUnitHomotopy_h_comp A hq c hs)

/-- **The counit `A ⊗ M ⟶ M`** for modules `M`, and the triangle identity. -/
theorem exists_freeCounitHom :
    ∃ ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
        (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]) ⟶
        of (𝟙 _) (Category.id_comp _),
      (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
        (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
          𝟙 (of (forgetTensor A) (forgetTensor_comp A)) := by
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have hi := hπ.toInnerFibration
  have hi' := hb.toInnerFibration
  obtain ⟨ε, hε⟩ := (freeTensorAdjunction A c).exists_counit (rlp_bareEval A) (bareEval_comp A) hs
    (V := forgetTensor A) (by rw [freeTensorAdjunction_right, forgetTensor_def])
    (forgetTensor_comp A) (freeFunctor A hq c hs).hom_comp
  exact ⟨ε, hε (freeUnitHomotopy A hq c hs) (freeUnitHomotopy_h_comp A hq c hs)
    ((freeUnitHomotopy_h A hq c hs).trans (freeUnit_h c hs))⟩

end modulesOver

open modulesOver

/-- **Symmetric monoidal functors out of `Mod_A(C)`, as extensions of functors from `C`.** The
composite of `L` with `G(ε)` is a transformation `K : T M ⟶ G M` of functors of `M` in `Mod_A(C)`,
which is `φ` for `M = A`. -/
theorem CoCartesianFunctor.exists_freeExtension {X' : SSet.{u}} {q' : X' ⟶ nerve FinPointed.{u}}
    [SymmetricMonoidal q'] {T : CoCartesianFunctor q q'} (hT : T.PreservesFiberwiseRealizations)
    (hq : HasFiberwiseRealizations q) (hq' : HasFiberwiseRealizations q')
    (A : (commAlgebras q : SSet) _⦋0⦌) (c : UnitalCleavage q) {s : X ⟶ bare A}
    (hs : s ≫ bareEval A = 𝟙 X) {u : (commAlgebras q' : SSet) _⦋0⦌} (hu : IsUnit u)
    (φ : Edge (T.mapAlgebras.app _ A) u) :
    ∃ (G : CoCartesianFunctor (π A) q')
      (L : Homotopy T.hom ((freeFunctor A hq c hs).hom ≫ G.hom)) (hL : L.h ≫ q' = fst _ _ ≫ q)
      (K : Homotopy (forgetTensor A ≫ T.hom) G.hom) (hK : K.h ≫ q' = fst _ _ ≫ π A),
      G.PreservesFiberwiseRealizations ∧ (∀ x, (L.component x).IsEquivalence) ∧
      self A ≫ G.hom = algebraSection u ∧
      self A ▷ _ ≫ K.h = CartesianMonoidalCategory.lift (fst _ _)
        (snd _ _ ≫ yonedaEquiv.symm φ.edge) ≫ univAlgebra q' ∧
      ∀ ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
          (by rw [Category.assoc, hom_comp, forgetTensor_comp]) ⟶
          of (𝟙 _) (Category.id_comp _),
        (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
          (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
            𝟙 (of (forgetTensor A) (forgetTensor_comp A)) →
        (precomp (forgetTensor A) q' (forgetTensor_comp A)).map
          (homClass (a := of T.hom T.hom_comp) (b := of ((freeFunctor A hq c hs).hom ≫ G.hom)
            (by rw [Category.assoc, hom_comp, hom_comp])) L hL) ≫
          (push G.hom G.hom_comp (π A)).map ε =
            homClass (a := of (forgetTensor A ≫ T.hom)
              (by rw [Category.assoc, hom_comp, forgetTensor_comp])) (b := of G.hom G.hom_comp)
              K hK := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hc' : CoCartesianFibration q' := SymmetricMonoidal.toCoCartesianFibration
  have hi := hc.toInnerFibration
  have hi' := hc'.toInnerFibration
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hiπ := hπ.toInnerFibration
  have : X'.Quasicategory := quasicategory_of_innerFibration q'
  obtain ⟨G, K, hG, hK, hKs, hKi⟩ := exists_moduleExtension hT hq hq' A hu φ
  let F := freeFunctor A hq c hs
  let α : of (p := q') (r := q) T.hom T.hom_comp ⟶
      of (F.hom ≫ forgetTensor A ≫ T.hom)
        (by rw [Category.assoc, Category.assoc, T.hom_comp, forgetTensor_comp, hom_comp]) :=
    (push T.hom T.hom_comp q).map (freeUnitHom A hq c hs)
  let κ : of (p := q') (r := π A) (forgetTensor A ≫ T.hom)
      (by rw [Category.assoc, hom_comp, forgetTensor_comp]) ⟶ of G.hom G.hom_comp :=
    homClass K hK
  let β : of (p := q') (r := q) (F.hom ≫ forgetTensor A ≫ T.hom)
      (by rw [Category.assoc, Category.assoc, T.hom_comp, forgetTensor_comp, hom_comp]) ⟶
        of (F.hom ≫ G.hom) (by rw [Category.assoc, hom_comp, hom_comp]) :=
    (precomp F.hom q' F.hom_comp).map κ
  obtain ⟨L, hL, hLe⟩ := exists_homClass_eq (α ≫ β)
  refine ⟨G, L, hL, K, hK, hG, fun x ↦ ?_, ?_, hKs, fun ε hε ↦ ?_⟩
  · let η := freeUnitHomotopy A hq c hs
    have h₁ : α = homClass (a := of T.hom T.hom_comp) (b := of (F.hom ≫ forgetTensor A ≫ T.hom)
        (by rw [Category.assoc, Category.assoc, T.hom_comp, forgetTensor_comp, hom_comp]))
          (η.postcomp T.hom) (by
            rw [Homotopy.postcomp_h, Category.assoc, hom_comp, freeUnitHomotopy_h_comp]) :=
      push_map_homClass _ _ _ _
    have h₂ : β = homClass (a := of (F.hom ≫ forgetTensor A ≫ T.hom)
        (by rw [Category.assoc, Category.assoc, T.hom_comp, forgetTensor_comp, hom_comp]))
          (b := of (F.hom ≫ G.hom) (by rw [Category.assoc, hom_comp, hom_comp]))
          (K.precomp F.hom) (by
            rw [Homotopy.precomp_h, Category.assoc, hK, whiskerRight_fst_assoc, hom_comp]) :=
      precomp_map_homClass _ _ _ _
    have h := homMk_component_comp_homMk_component
      ((congrArg₂ (· ≫ ·) h₁ h₂).symm.trans hLe.symm) x
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, ← h]
    have hx : (bareEval A).app _ (s.app _ x) = x := congrArg (fun f ↦ f.app (op ⦋0⦌) x) hs
    let η' : Edge ((bareEval A).app _ (s.app _ x)) ((forgetTensor A).app _
        ((freeTensorAdjunction A c).left.app _ (s.app _ x))) := (η.component x).ofEq hx.symm rfl
    have hη : η'.edge = (η.component x).edge := Edge.ofEq_edge _ hx.symm rfl
    have hη₀ : (η.component x).edge = ((freeUnit c hs).component x).edge := by
      rw [Homotopy.component_edge, Homotopy.component_edge, freeUnitHomotopy_h]
    refine isIso_homMk_comp_homMk_of_edge_eq ?_ ?_
      (hKi c _ η' (hη.trans (hη₀.trans (freeUnit_component_edge c hs x))))
    · rw [Homotopy.component_postcomp, Edge.map_edge, Edge.map_edge, hη]
    · rw [Homotopy.component_precomp]
      rfl
  · have h := congrArg (ι₁ ≫ ·) hKs
    simp only [ι₁_comp_assoc, K.h₁, comp_lift_assoc, ι₁_fst, Edge.ι₁_snd_yonedaEquiv_symm_edge φ]
      at h
    exact h
  · rw [hLe]
    exact precomp_map_transpose_comp F.hom_comp (forgetTensor_comp A) T.hom_comp G.hom_comp
      (freeUnitHom A hq c hs) ε hε κ

end SSet
