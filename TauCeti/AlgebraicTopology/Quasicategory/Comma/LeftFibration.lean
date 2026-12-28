/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Basic
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Representable

/-!
# Initial vertices of base changes of corepresented left fibrations

Let `p : T ⟶ A` be a left fibration with an initial vertex `i` over `a`, and let `G : B ⟶ A` be a
map. The base change `E` of `T` along `G` and the comma simplicial set `B ×_A A_{a/}` are two models
of the left fibration over `B` whose fibre over `b` is the space of maps `a ⟶ G b`. We show that a
vertex `e` of `E` is initial if and only if the corresponding arrow is an initial vertex of the
comma simplicial set, and that this condition depends only on the homotopy class of the arrow.

## Main results

* `SSet.comma.isInitialVertex_iff_of_leg_eq`: invariance under homotopy of arrows.
* `SSet.comma.isInitialVertex_iff_of_isPullback`: comparison with the base change of `T`.
-/

public section

universe u

open CategoryTheory MorphismProperty Simplicial

namespace SSet.comma

open HomotopyCategory

variable {A B : SSet.{u}} {G : B ⟶ A} {a : A _⦋0⦌}

/-- A vertex of a comma simplicial set is determined by its projection and its leg. -/
lemma ext_of_leg_edge_eq {v w : (comma G a) _⦋0⦌} (h : (π G a).app _ v = (π G a).app _ w)
    (h' : (leg v).edge = (leg w).edge) : v = w := by
  apply yonedaEquiv.symm.injective
  apply hom_ext
  · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]
  · rw [map_id_comp_coneMap, map_id_comp_coneMap, h']

/-- Whether an arrow `a ⟶ G b` is an initial vertex of the comma quasicategory depends only on its
homotopy class. -/
theorem isInitialVertex_iff_of_leg_eq [A.Quasicategory] [B.Quasicategory] {b : B _⦋0⦌}
    {v w : (comma G a) _⦋0⦌} (hv : (π G a).app _ v = b) (hw : (π G a).app _ w = b)
    {f g : Edge a (G.app _ b)} (hf : (leg v).edge = f.edge) (hg : (leg w).edge = g.edge)
    (h : homMk f = homMk g) : (comma G a).IsInitialVertex v ↔ (comma G a).IsInitialVertex w := by
  subst hv
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff (leg v) ((Edge.id ((π G a).app _ v)).map G)
    (g.ofEq rfl rfl)).1 (by
      obtain rfl : leg v = f := Edge.ext hf
      rw [Edge.map_id, homMk_id, Category.comp_id]
      exact h)
  obtain ⟨e, he⟩ := exists_edge_of_compStruct (v := v) (w := w)
    ((Edge.id _).ofEq rfl hw.symm) (Edge.CompStruct.mk σ.simplex σ.d₂ (σ.d₀.trans rfl)
      (σ.d₁.trans hg.symm))
  have h' : e.IsEquivalence := by
    rw [← Edge.isEquivalence_map_iff_of_leftFibration (π G a),
      Edge.isEquivalence_iff_of_edge_eq he, Edge.isEquivalence_ofEq_iff]
    exact Edge.isEquivalence_id _
  exact h'.isInitialVertex_iff

variable {T E : SSet.{u}} {p : T ⟶ A}

/-- **Comparison of models.** Let `p : T ⟶ A` be a left fibration with an initial vertex `i` over
`a`, and let `E` be the base change of `T` along `G : B ⟶ A`. A vertex `e` of `E` is initial if and
only if the arrow `a ⟶ G b` which underlies an edge from `i` to the image of `e` is an initial
vertex of `B ×_A A_{a/}`. -/
theorem isInitialVertex_iff_of_isPullback [LeftFibration p] {i : T _⦋0⦌} (hi : T.IsInitialVertex i)
    (ha : p.app _ i = a) {k : E ⟶ T} {q : E ⟶ B} (sq : IsPullback k q p G) {e : E _⦋0⦌}
    (t : Edge i (k.app _ e)) {z : (comma G a) _⦋0⦌} (hz : (π G a).app _ z = q.app _ e)
    (hleg : (leg z).edge = p.app _ t.edge) :
    E.IsInitialVertex e ↔ (comma G a).IsInitialVertex z := by
  subst ha
  have h₀ : 𝟙 Δ[0] ≫ const i ≫ p = const (p.app _ i) := by rw [Category.id_comp, const_comp]
  let v : coslice (const i : Δ[0] ⟶ T) ⟶ coslice (const (p.app _ i) : Δ[0] ⟶ A) :=
    coslice.map (𝟙 _) p h₀
  have hv : (monomorphisms SSet.{u}).rlp v := coslice.rlp_map_of_leftFibration p _ h₀
  have hπ : (monomorphisms SSet.{u}).rlp (coslice.π (const i : Δ[0] ⟶ T)) := by
    have := (isInitialVertex_iff_rlp_monomorphisms_π i).1 hi
    rwa [yonedaEquiv_symm_zero] at this
  let Φ : comma k i ⟶ comma G (p.app _ i) := (isPullback G _).lift (π k i ≫ q) (toCoslice k i ≫ v)
    (by rw [Category.assoc, ← sq.w, Category.assoc, coslice.map_π, (isPullback k i).w_assoc])
  have hΦπ : Φ ≫ π G _ = π k i ≫ q := (isPullback G _).lift_fst _ _ _
  have hΦv : Φ ≫ toCoslice G _ = toCoslice k i ≫ v := (isPullback G _).lift_snd _ _ _
  have hΦ : (monomorphisms SSet.{u}).rlp Φ := by
    have h₁ : IsPullback (toCoslice k i) (π k i ≫ q) (coslice.π (const i) ≫ p) G :=
      (isPullback k i).flip.paste_vert sq
    have h₂ : IsPullback (toCoslice k i) Φ v (toCoslice G _) := by
      refine IsPullback.of_bot (h₂₁ := toCoslice G _) (h₃₁ := G) (v₂₁ := π G _)
        (v₂₂ := coslice.π _) ?_ hΦv.symm (isPullback G _).flip
      rw [hΦπ, coslice.map_π]
      exact h₁
    exact MorphismProperty.of_isPullback h₂ hv
  have hπ' : (monomorphisms SSet.{u}).rlp (π k i) :=
    MorphismProperty.of_isPullback (isPullback k i).flip hπ
  obtain ⟨ζ, hζ, hζ'⟩ := exists_leg_edge_eq e t
  have hc : join.map (𝟙 _) Φ ≫ coneMap G _ = coneMap k i ≫ p := by
    have h₁ : (coslice.homEquiv (toCoslice G (p.app _ i))).val = coneMap G _ :=
      congrArg Subtype.val (homEquiv_toCoslice _ _)
    have h₂ : (coslice.homEquiv (toCoslice k i)).val = coneMap k i :=
      congrArg Subtype.val (homEquiv_toCoslice _ _)
    rw [← h₁, ← h₂, ← coslice.homEquiv_comp_coe, hΦv, coslice.homEquiv_comp_map_id_coe]
  have : Φ.app _ ζ = z := by
    refine ext_of_leg_edge_eq ?_ ?_
    · rw [hz, ← hζ, ← NatTrans.comp_app_apply, hΦπ, NatTrans.comp_app_apply]
    · rw [hleg, ← hζ', leg_edge, leg_edge, ← yonedaEquiv_symm_comp, ← yonedaEquiv_comp]
      refine congrArg yonedaEquiv ?_
      rw [Category.assoc, Category.assoc, ← hc, ← join.map_comp_assoc, Category.id_comp]
  rw [← this, isInitialVertex_app_iff_of_rlp_monomorphisms hΦ, ← hζ,
    isInitialVertex_app_iff_of_rlp_monomorphisms hπ']

end SSet.comma
