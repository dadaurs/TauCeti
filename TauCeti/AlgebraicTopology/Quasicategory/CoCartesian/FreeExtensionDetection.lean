/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyPostcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation

/-!
# Detection of free extensions of functors

Let `i : L ⟶ P` be a functor with a right adjoint `T : P ⟶ L`, and let `η : G ⟶ i^* M` be a map of
functors on `L` with adjunct `φ : F G ⟶ M`. The map `φ` is an equivalence if and only if the
composite maps `G (T x) ⟶ M (i T x) ⟶ M x` are coCartesian for all `x` in `P`. This condition does
not mention the free functor. Hence functors which preserve coCartesian edges preserve the maps `η`
with an invertible adjunct.

## Main results

* `SSet.Coreflection.isEquivalence_adjunct_postcomp`: the preservation of free extensions.

## References

* J. Lurie, *Higher Algebra*, Definition 3.1.3.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.Coreflection

open HomotopyCategory

variable {X X' B P L Z : SSet.{u}} {i : L ⟶ P} (R : Coreflection i) {q : X ⟶ B} {q' : X' ⟶ B}
  (c : UnitalCleavage q) (c' : UnitalCleavage q') (β : P ⊗ Z ⟶ B)
  [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q] [CoCartesianFibration q']

/-- The map `G (T x) ⟶ M (i T x)`. -/
private noncomputable abbrev valueRight {G G' : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌} (η : Edge G G')
    (x : P _⦋0⦌) :=
  ((Edge.id x).tensor η).map (lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β))

/-- The map `M (i T x) ⟶ M x`. -/
private noncomputable def valueCounit (M : (ihomFamily q β) _⦋0⦌) (x : P _⦋0⦌) :
    Edge ((lift (fst _ _ ≫ R.right) (snd _ _) ≫ ihomFamily.ev q (i ▷ Z ≫ β)).app _
      (x, (ihomFamily.restr q i rfl).app _ M)) ((ihomFamily.ev q β).app _ (x, M)) :=
  .mk (((R.counit.component x).tensor (Edge.id M)).map (ihomFamily.ev q β)).edge
    ((Edge.src_eq _).trans (congrArg (fun f ↦ f.app (op ⦋0⦌) (R.right.app _ x, M))
      (ihomFamily.whiskerLeft_restr_ev (q := q) (f := β) i rfl)).symm) (Edge.tgt_eq _)

omit [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q] in
private lemma valueCounit_edge (M : (ihomFamily q β) _⦋0⦌) (x : P _⦋0⦌) :
    (R.valueCounit β M x).edge =
      (((R.counit.component x).tensor (Edge.id M)).map (ihomFamily.ev q β)).edge := rfl

variable {β} {c} {c'}

private lemma isCoCartesian_of_isEquivalence {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌}
    {M : (ihomFamily q β) _⦋0⦌} (η : Edge G ((ihomFamily.restr q i rfl).app _ M))
    (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    (h : φ.IsEquivalence) (x : P _⦋0⦌) :
    ∃ g, g.IsCoCartesian q ∧
      homMk (R.valueRight β η x) ≫ homMk (R.valueCounit β M x) = homMk g := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨g, hg⟩ := homMk_surjective (homMk (R.valueRight β η x) ≫ homMk (R.valueCounit β M x))
  refine ⟨g, ?_, hg.symm⟩
  have hz : (((Edge.id x).tensor φ).map (ihomFamily.ev q β)).IsEquivalence :=
    ((Edge.isEquivalence_tensor_iff ((Edge.id x).tensor φ)).2 ⟨Edge.isEquivalence_id x, h⟩).map _
  exact (R.isCoCartesian_freeHomotopy_component c β _).of_compStruct (hz.isCoCartesian q)
    ((homMk_comp_homMk_eq_iff _ _ _).1 ((R.homMk_freeHomotopy_component_comp_adjunct c β η φ hφ x _
      (R.valueCounit_edge β M x)).trans hg.symm)).some

private lemma isEquivalence_of_isCoCartesian {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌}
    {M : (ihomFamily q β) _⦋0⦌} (η : Edge G ((ihomFamily.restr q i rfl).app _ M))
    (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    (hπ : (φ.map (ihomFamily.π q β)).IsEquivalence) (x : P _⦋0⦌)
    {g : Edge _ _} (hg : g.IsCoCartesian q)
    (hgc : homMk (R.valueRight β η x) ≫ homMk (R.valueCounit β M x) = homMk g) :
    (((Edge.id x).tensor φ).map (ihomFamily.ev q β)).IsEquivalence := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2 ⟨?_, ?_⟩
  · exact (R.isCoCartesian_freeHomotopy_component c β _).right_of_compStruct hg
      ((homMk_comp_homMk_eq_iff _ _ _).1 ((R.homMk_freeHomotopy_component_comp_adjunct c β η φ hφ x
        _ (R.valueCounit_edge β M x)).trans hgc)).some
  · have h : (((Edge.id x).tensor (φ.map (ihomFamily.π q β))).map β).IsEquivalence :=
      ((Edge.isEquivalence_tensor_iff ((Edge.id x).tensor (φ.map (ihomFamily.π q β)))).2
        ⟨Edge.isEquivalence_id x, hπ⟩).map _
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h
    exact (congrArg (fun f ↦ f.app (op ⦋1⦌) ((Edge.id x).edge, φ.edge))
      (ihomFamily.ev_comp q β)).symm

/-- **Free extensions are preserved by functors which preserve coCartesian edges.** Let
`η : G ⟶ i^* M` be a map of functors whose adjunct `F G ⟶ M` is an equivalence, let `T` be a
functor over the base which preserves coCartesian edges, and let `η'` be the image of `η`. Then the
adjunct of `η'` is an equivalence at each object. -/
theorem isEquivalence_adjunct_postcomp (T : CoCartesianFunctor q q')
    {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌}
    {M : (ihomFamily q β) _⦋0⦌} (η : Edge G ((ihomFamily.restr q i rfl).app _ M))
    (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    (h : φ.IsEquivalence)
    (η' : Edge ((ihomFamily.postcomp _ T.hom T.hom_comp).app _ G) ((ihomFamily.restr q' i rfl).app _
      ((ihomFamily.postcomp β T.hom T.hom_comp).app _ M)))
    (hη' : η'.edge = (ihomFamily.postcomp _ T.hom T.hom_comp).app _ η.edge)
    (φ' : Edge ((R.freeFunctor c' β).app _ _) ((ihomFamily.postcomp β T.hom T.hom_comp).app _ M))
    (hφ' : homMk φ' = homMk (η'.map (R.freeFunctor c' β)) ≫
      homMk ((R.freeCounit c' β).component _))
    (hπ : (φ'.map (ihomFamily.π q' β)).IsEquivalence) (x : P _⦋0⦌) :
    (φ'.map (ihomFamily.evalAt q' β x)).IsEquivalence := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : X'.Quasicategory := quasicategory_of_innerFibration q'
  obtain ⟨g, hg, hgc⟩ := R.isCoCartesian_of_isEquivalence η φ hφ h x
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hgc
  have h₁ := ihomFamily.whiskerLeft_postcomp_ev (f := i ▷ Z ≫ β) T.hom T.hom_comp
  have h₂ := ihomFamily.whiskerLeft_postcomp_ev (f := β) T.hom T.hom_comp
  have e₁ : (T.hom.app _ (R.valueRight β η x).edge) = (R.valueRight β η' x).edge := by
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌)
      (R.right.app _ (Edge.id x).edge, η.edge)) h₁).symm.trans ?_
    exact congrArg (fun z ↦ (ihomFamily.ev q' (i ▷ Z ≫ β)).app (op ⦋1⦌)
      (R.right.app _ (Edge.id x).edge, z)) hη'.symm
  have e₂ : (T.hom.app _ (R.valueCounit β M x).edge) = (R.valueCounit β
      ((ihomFamily.postcomp β T.hom T.hom_comp).app _ M) x).edge := by
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌) ((R.counit.component x).edge, (Edge.id M).edge))
      h₂).symm.trans ?_
    exact congrArg (fun z ↦ (ihomFamily.ev q' β).app (op ⦋1⦌) ((R.counit.component x).edge, z))
      (σ_naturality_apply _ 0 M)
  let g' : Edge _ _ := .mk (T.hom.app _ g.edge)
    ((g.map T.hom).src_eq.trans (((R.valueRight β η x).map T.hom).src_eq.symm.trans
      ((congrArg (X'.δ 1) e₁).trans (R.valueRight β η' x).src_eq)))
    ((g.map T.hom).tgt_eq.trans (((R.valueCounit β M x).map T.hom).tgt_eq.symm.trans
      ((congrArg (X'.δ 0) e₂).trans (R.valueCounit β _ x).tgt_eq)))
  have hg' : g'.IsCoCartesian q' := (T.isCoCartesian_map g hg).of_edge_eq rfl
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (R.isEquivalence_of_isCoCartesian η' φ' hφ' hπ x hg' (homMk_comp_homMk
      (.mk (τ.map T.hom).simplex ((Edge.CompStruct.d₂ _).trans e₁)
        ((Edge.CompStruct.d₀ _).trans e₂) (Edge.CompStruct.d₁ _))))
  rw [Edge.map_edge, Edge.map_edge, ihomFamily.evalAt_eq]
  exact (congrArg (fun s ↦ (ihomFamily.ev q' β).app _ (s, φ'.edge)) (const_app_one x φ'.edge)).symm

end SSet.Coreflection
