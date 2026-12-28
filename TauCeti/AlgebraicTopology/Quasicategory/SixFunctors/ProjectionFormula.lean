/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.SixFunctors.Tensor
import TauCeti.AlgebraicTopology.Quasicategory.Tuple.Graph

/-!
# The projection formula

Let `D` be a three-functor formalism on `(C, E)`, let `f : x ⟶ y` be a map in `E` and `N` an object
of `D(y)`. The projection formula `f_! M ⊗ N ≃ f_! (M ⊗ f^* N)`, naturally in `M`, is the
equivalence `(- ⊗ f^* N) ≫ f_! ≃ f_! ≫ (- ⊗ N)`
(`SSet.ThreeFunctorFormalism.nonempty_projectionFormula_iso`).

## Proof

There is a pullback square of tuples with the horizontal maps `(id, f) : x ⟶ (x, y)` and
`y ⟶ (y, y)` and the vertical maps `f` and `(f, id)`. Let `s : D(x) ⟶ D(x, y)` be the functor with
the components `id` and `N`. The Segal condition gives `(id, f)^* ∘ s ≃ (- ⊗ f^* N)`, and base
change for the inclusions of the entries identifies `(f, id)_! ∘ s` with the functor which sends `M`
to `(f_! M, N)`. So the projection formula is base change along the first square.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.1.8.
-/

public section

universe u

open CategoryTheory Opposite Simplicial TauCeti

namespace SSet

variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}

namespace ThreeFunctorFormalism

variable {hE : IsGeometricSetup C E} (D : ThreeFunctorFormalism hE)

/-- Two functors between quasicategories are equivalent. -/
private def Rel {X Y : QCat.{u}} (F G : X ⟶ Y) : Prop := Nonempty (F ≅ G)

private lemma Rel.refl {X Y : QCat.{u}} (F : X ⟶ Y) : Rel F F := ⟨Iso.refl _⟩

private lemma Rel.symm {X Y : QCat.{u}} {F G : X ⟶ Y} (h : Rel F G) : Rel G F := h.map Iso.symm

private lemma Rel.trans {X Y : QCat.{u}} {F G H : X ⟶ Y} (h : Rel F G) (h' : Rel G H) : Rel F H :=
  h.elim fun a ↦ h'.elim fun b ↦ ⟨a ≪≫ b⟩

private lemma Rel.left {X Y Z : QCat.{u}} {F G : X ⟶ Y} (h : Rel F G) (H : Y ⟶ Z) :
    Rel (F ≫ H) (G ≫ H) := h.map fun a ↦ Bicategory.whiskerRightIso a H

private lemma Rel.right {X Y Z : QCat.{u}} (F : X ⟶ Y) {G H : Y ⟶ Z} (h : Rel G H) :
    Rel (F ≫ G) (F ≫ H) := h.map fun a ↦ Bicategory.whiskerLeftIso F a

private lemma Rel.assoc {X Y Z W : QCat.{u}} (F : X ⟶ Y) (G : Y ⟶ Z) (H : Z ⟶ W) :
    Rel ((F ≫ G) ≫ H) (F ≫ G ≫ H) := ⟨Bicategory.associator F G H⟩

private lemma Rel.id_comp {X Y : QCat.{u}} (F : X ⟶ Y) : Rel (𝟙 _ ≫ F) F :=
  ⟨Bicategory.leftUnitor F⟩

private lemma Rel.comp_id {X Y : QCat.{u}} (F : X ⟶ Y) : Rel (F ≫ 𝟙 _) F :=
  ⟨Bicategory.rightUnitor F⟩

private lemma Rel.const_comp {Z W W' : QCat.{u}} (N : W.obj _⦋0⦌) (F : W ⟶ W') :
    Rel (QCat.constFunctor Z N ≫ F) (QCat.constFunctor Z (F.hom.app _ N)) :=
  ⟨eqToIso (QCat.constFunctor_comp N F)⟩

private lemma Rel.comp_const {Z Z' W : QCat.{u}} (F : Z ⟶ Z') (N : W.obj _⦋0⦌) :
    Rel (F ≫ QCat.constFunctor Z' N) (QCat.constFunctor Z N) :=
  ⟨eqToIso (QCat.comp_constFunctor F N)⟩

/-- The formal part of the proof of the projection formula: the tuples `(x, x)`, `(x, y)`, `(y, y)`
and the maps between them. -/
private lemma projectionFormula_aux {x y : C _⦋0⦌} {F : (tuple C).Edge
      ((tuple.single C).app _ x) ((tuple.single C).app _ y)} (hF : F.edge ∈ tuple.edges E)
    {a : (tuple C) _⦋0⦌} {j₁ : (tuple C).Edge ((tuple.single C).app _ x) a}
    {j₂ : (tuple C).Edge ((tuple.single C).app _ y) a}
    (hs : ∀ {Z : QCat.{u}} (F₁ : Z ⟶ D.obj x) (F₂ : Z ⟶ D.obj y), ∃ s : Z ⟶ D.tupleObj a,
      Rel (s ≫ D.tuplePullback j₁) F₁ ∧ Rel (s ≫ D.tuplePullback j₂) F₂)
    {k l : (tuple C).Edge ((tuple.single C).app _ x) a}
    {h : (tuple C).Edge ((tuple.diagonalAt C (ComposableArrows.mk₀ (op (.mk 2)))).app _ x) a}
    {g : (tuple C).Edge a ((tuple.diagonalAt C (ComposableArrows.mk₀ (op (.mk 2)))).app _ y)}
    (hg : g.edge ∈ tuple.edges E)
    (h₁ : Rel (D.tuplePullback h ≫ D.pairFst x) (D.tuplePullback j₁))
    (h₂ : Rel (D.tuplePullback h ≫ D.pairSnd x) (D.tuplePullback l))
    (h₃ : Rel (D.tuplePullback h ≫ D.tensor x) (D.tuplePullback k))
    (h₄ : Rel (D.tuplePullback j₂ ≫ D.tuplePullback F) (D.tuplePullback l))
    (b₁ : Rel (D.tuplePushforward g hg ≫ D.pairFst y)
      (D.tuplePullback j₁ ≫ D.tuplePushforward F hF))
    (b₂ : Rel (D.tuplePushforward g hg ≫ D.pairSnd y) (D.tuplePullback j₂))
    (b₃ : Rel (D.tuplePushforward g hg ≫ D.tensor y)
      (D.tuplePullback k ≫ D.tuplePushforward F hF))
    (N : (D.obj y).obj _⦋0⦌) :
    Rel (D.tensorRight ((D.tuplePullback F).hom.app _ N) ≫ D.tuplePushforward F hF)
      (D.tuplePushforward F hF ≫ D.tensorRight N) := by
  obtain ⟨s, hs₁, hs₂⟩ := hs (𝟙 (D.obj x)) (QCat.constFunctor _ N)
  obtain ⟨t, ht₁, ht₂, ht⟩ := D.isTensorRight_tensorRight N
  -- The functor `M ↦ M ⊗ f^* N` is the pullback of `(M, N)` along `(id, f)`.
  have hx : D.IsTensorRight ((D.tuplePullback F).hom.app _ N) (s ≫ D.tuplePullback k) := by
    refine ⟨s ≫ D.tuplePullback h, ?_, ?_, ?_⟩
    · exact (Rel.assoc _ _ _).trans ((Rel.right s h₁).trans hs₁)
    · exact (Rel.assoc _ _ _).trans ((Rel.right s (h₂.trans h₄.symm)).trans
        ((Rel.assoc _ _ _).symm.trans ((hs₂.left _).trans (.const_comp _ _))))
    · exact (Rel.assoc _ _ _).trans (Rel.right s h₃)
  -- The pushforward of `(M, N)` along `(f, id)` is `(f_! M, N)`.
  have hy : Rel (s ≫ D.tuplePushforward g hg) (D.tuplePushforward F hF ≫ t) := by
    refine D.nonempty_iso_of_pair ?_ ?_
    · exact ((Rel.assoc _ _ _).trans ((Rel.right s b₁).trans ((Rel.assoc _ _ _).symm.trans
        ((hs₁.left _).trans (.id_comp _))))).trans
          ((Rel.assoc _ _ _).trans ((Rel.right _ ht₁).trans (.comp_id _))).symm
    · exact ((Rel.assoc _ _ _).trans ((Rel.right s b₂).trans hs₂)).trans
        ((Rel.assoc _ _ _).trans ((Rel.right _ ht₂).trans (.comp_const _ _))).symm
  have hT : Rel (D.tensorRight ((D.tuplePullback F).hom.app _ N)) (s ≫ D.tuplePullback k) :=
    (D.isTensorRight_tensorRight _).nonempty_iso hx
  exact (hT.left _).trans ((Rel.assoc _ _ _).trans ((Rel.right s b₃.symm).trans
    ((Rel.assoc _ _ _).symm.trans ((hy.left _).trans ((Rel.assoc _ _ _).trans (Rel.right _ ht))))))

open tuple tuple.graph tuple.Labels

/-- **The projection formula**: for a map `f : x ⟶ y` in `E` and an object `N` of `D(y)`, the
functors `M ↦ f_! (M ⊗ f^* N)` and `M ↦ f_! M ⊗ N` are equivalent. -/
theorem nonempty_projectionFormula_iso {x y : C _⦋0⦌} (f : C.Edge x y) (hf : f.edge ∈ E)
    (N : (D.obj y).obj _⦋0⦌) :
    Nonempty (D.tensorRight ((D.pullback f).hom.app _ N) ≫ D.exceptionalPushforward f hf ≅
      D.exceptionalPushforward f hf ≫ D.tensorRight N) := by
  have hE' := tuple.isGeometricSetup_edges hE
  -- The maps of tuples of labels.
  let c (α : FinPointed.mk.{u} 2 ⟶ .mk 1) :
      (⟨.mk 1, zero⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 2, zero⟩ := ⟨α, fun _ _ ↦ le_rfl⟩
  let k (α : FinPointed.mk.{u} 2 ⟶ .mk 1) :
      (⟨.mk 1, zero⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 2, zeroOne⟩ :=
    ⟨α, fun a _ ↦ zeros_le zeroOne a⟩
  let j : (⟨.mk 1, one⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 2, zeroOne⟩ :=
    ⟨FinPointed.ρ (n := .mk 2) 1, fun a h ↦ one_le_zeroOne (act_ρ_one h) 0⟩
  let h : (⟨.mk 2, zero⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 2, zeroOne⟩ :=
    homOfLE (zeros_le zeroOne)
  let g : (⟨.mk 2, zeroOne⟩ : Labels (ULift.{u} (Fin 2))) ⟶ ⟨.mk 2, one⟩ :=
    homOfLE (le_ones zeroOne)
  have hj (b : ℕ) (hb : j.base.act b ≠ 0) : one (j.base.act b) = zeroOne.{u} b := by
    rw [act_ρ_one hb, zeroOne_two]
  have hk (b : ℕ) (hb : (k (FinPointed.ρ (n := .mk 2) 0)).base.act b ≠ 0) :
      zero ((k (FinPointed.ρ (n := .mk 2) 0)).base.act b) = zeroOne.{u} b := by
    rw [act_ρ_zero hb, zeroOne_one]
  -- The corresponding maps of tuples.
  let K (α) := (edge (diagram f) (k α)).ofEq (toTuple_app_zero f _) rfl
  let J := (edge (diagram f) j).ofEq (toTuple_app_one f _) rfl
  let H := (edge (diagram f) h).ofEq (toTuple_app_zero f _) rfl
  let G := (edge (diagram f) g).ofEq rfl (toTuple_app_one f _)
  have hKc (α) : Rel (D.tuplePullback H ≫ D.tuplePullback (constantEdge x α))
      (D.tuplePullback (K α)) := by
    obtain ⟨t⟩ := nonempty_compStruct (diagram f) (c α) h (k α)
      (Labels.hom_ext (Category.id_comp α))
    exact corr.nonempty_pullbackFunctor_comp_iso _ _ (t.ofEq (edge_zero f α) rfl rfl)
  obtain ⟨σ, hσ, h₁, h₂, h₃, h₄⟩ := exists_isPullbackSquare_graph f hE hf
  obtain ⟨σ₁, hσ₁, k₁, k₂, k₃, k₄⟩ := exists_isPullbackSquare_fst f hE hf
  obtain ⟨σ₂, hσ₂, l₁, l₂, l₃, l₄⟩ := exists_isPullbackSquare_snd f hE hf
  have hG : G.edge ∈ tuple.edges E :=
    edge_homOfLE_mem_edges (diagram f) (diagram_app_mem f hE hf) (le_ones zeroOne)
  have hF : (f.map (single C)).edge ∈ tuple.edges E :=
    (tuple.isGeometricSetupHom_single E).mapsTo hf
  refine D.projectionFormula_aux (F := f.map (single C)) hF (j₁ := K (FinPointed.ρ (n := .mk 2) 0))
    (j₂ := J) (k := K (FinPointed.fold _)) (l := K (FinPointed.ρ (n := .mk 2) 1)) (h := H) (g := G)
    ?_ hG (hKc _) (hKc _) (hKc _) ?_ ?_ ?_ ?_ N
  · let e := Entries.pair (K (FinPointed.ρ (n := .mk 2) 0)) J
      (proj_toTuple_app (diagram f) ⟨.mk 2, zeroOne⟩)
      (proj_app_edge _ _) (proj_app_edge _ _) (isEquivalence_component_edge _ _ hk)
      (isEquivalence_component_edge _ _ hj)
    intro Z F₁ F₂
    obtain ⟨s, hs⟩ := D.exists_of_entries e (Z := Z) fun (i : Fin 2) ↦ match i with
      | 0 => F₁
      | 1 => F₂
    exact ⟨s, hs 0, hs 1⟩
  · obtain ⟨t⟩ := nonempty_compStruct (diagram f) (homOfLE (m := .mk 1) (zeros_le one.{u})) j (k _)
      (Labels.hom_ext (Category.comp_id _))
    exact corr.nonempty_pullbackFunctor_comp_iso _ _ (t.ofEq (edge_single f) rfl rfl)
  · exact corr.nonempty_baseChange_iso hE' D.proj (f := G)
      (g := constantEdge y (FinPointed.ρ (n := .mk 2) 0)) (f' := f.map (single C))
      (g' := K (FinPointed.ρ (n := .mk 2) 0)) hσ₁ k₁ (k₂.trans (edge_one f _))
      (k₃.trans (edge_single f)) k₄ hG hF
  · have hid : (Edge.id ((single C).app _ y)).edge ∈ tuple.edges E :=
      hE'.mem_of_isEquivalence _ (Edge.isEquivalence_id _)
    have b := corr.nonempty_baseChange_iso hE' D.proj (f := G)
      (g := constantEdge y (FinPointed.ρ (n := .mk 2) 1)) (f' := Edge.id ((single C).app _ y))
      (g' := J) hσ₂ l₁ (l₂.trans (edge_one f _)) (l₃.trans ?_) l₄ hG hid
    · exact Rel.trans b ((Rel.right _
        (corr.nonempty_pushforwardFunctor_id_iso hE' D.proj _ hid)).trans (.comp_id _))
    · rw [edge_id, Edge.id_edge, Edge.id_edge]
      exact congrArg ((tuple C).σ 0) (toTuple_app_one f _)
  · exact corr.nonempty_baseChange_iso hE' D.proj (f := G)
      (g := constantEdge y (FinPointed.fold (.mk 2))) (f' := f.map (single C))
      (g' := K (FinPointed.fold (.mk 2))) hσ h₁ (h₂.trans (edge_one f _))
      (h₃.trans (edge_single f)) h₄ hG hF

end ThreeFunctorFormalism

end SSet
