/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Core
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Arrow
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Quasi-inverses over a base

Let `p : Y ⟶ S` be an inner fibration of quasicategories, and let `r : X ⟶ Y` be a map which has
the right lifting property against the inclusions `∂Δ[n + 1] ⟶ Δ[n + 1]`, that is, a trivial
fibration onto a full subcategory of `Y`. If every vertex of `Y` is equivalent, in its fibre over
`S`, to a vertex in the image of `r`, then `r` has a quasi-inverse over `S`: a map `s : Y ⟶ X` and a
homotopy over `S` from the identity to `s ≫ r`, all of whose components are equivalences.

For the proof, the identity of `Y` is moved along the given equivalences on vertices. More
generally, a map `f : K ⟶ Y` can be moved along any homotopy in the base, such that its values on
vertices move along prescribed coCartesian edges up to equivalence.

## Main results

* `SSet.exists_lift_homotopy_of_forall_vertex`
* `SSet.exists_quasiInverse_over`

## References

* J. Lurie, *Higher Topos Theory*, §2.4.1 and Proposition 3.1.2.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {X Y S : SSet.{u}}

/-- **Lifting homotopies with prescribed values.** Let `p : Y ⟶ S` be an inner fibration and let
`h : K × Δ[1] ⟶ S` be a homotopy whose initial map lifts to `f : K ⟶ Y`. Let `P` be a property of
vertices of `Y`, such that for each vertex `x` of `K` the edge `h x` has a coCartesian lift
starting at `f x` and ending at a vertex with property `P`. Then `h` lifts to a homotopy starting
at `f`, all of whose components are coCartesian, and whose final map takes values with
property `P` on vertices. -/
theorem exists_lift_homotopy_of_forall_vertex (p : Y ⟶ S) [InnerFibration p] {K : SSet.{u}}
    (f : K ⟶ Y) (h : K ⊗ Δ[1] ⟶ S) (hf : ι₀ ≫ h = f ≫ p) (P : Y _⦋0⦌ → Prop)
    (hP : ∀ x : K _⦋0⦌, ∃ (y : Y _⦋0⦌) (g : Edge (f.app _ x) y), g.IsCoCartesian p ∧ P y ∧
      p.app _ g.edge = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h)) :
    ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ H ≫ p = h ∧
      ∀ x, (Edge.mk' (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))).IsCoCartesian p ∧
        P (Y.δ 0 (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H))) := by
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let ρ := arrowRestriction p
  have hρ₁ : ρ ≫ pullback.fst _ _ = evalAt z Y := arrowRestriction_fst p
  have hρ₂ : ρ ≫ pullback.snd _ _ = (ihom Δ[1]).map p := arrowRestriction_snd p
  let Q (x : ((ihom Δ[1]).obj Y) _⦋0⦌) : Prop :=
    (Edge.mk' (yonedaEquiv (ihomObj₀Equiv _ _ x))).IsCoCartesian p ∧
      P (Y.δ 0 (yonedaEquiv (ihomObj₀Equiv _ _ x)))
  let b : K ⟶ pullback p (evalAt z S) := pullback.lift f (curry ((β_ _ _).hom ≫ h)) (by
    rw [curry_evalAt, ← hf, ← Category.assoc]
    congr 1)
  have hρ (n : ℕ) (t : (∂Δ[n + 1] : SSet) ⟶ (ihom Δ[1]).obj Y)
      (b : Δ[n + 1] ⟶ pullback p (evalAt z S)) (hw : t ≫ ρ = ∂Δ[n + 1].ι ≫ b)
      (ht : ∀ v, Q (t.app _ v)) : ∃ l, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ ρ = b := by
    obtain ⟨⟨⟨l, hl, hl'⟩⟩⟩ := (isInitialVertexOver_iff _ _).1
      (Edge.IsCoCartesian.isInitialVertexOver_arrowRestriction (ht _).1) ⟨hw⟩ rfl
    exact ⟨l, hl, hl'⟩
  have hb (x : K _⦋0⦌) : ∃ a, Q a ∧ ρ.app _ a = b.app _ x := by
    obtain ⟨y, g, hg, hy, hge⟩ := hP x
    refine ⟨(ihomObj₀Equiv _ _).symm (yonedaEquiv.symm g.edge), ⟨?_, ?_⟩, ?_⟩
    · refine hg.of_edge_eq ?_
      rw [Edge.mk'_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply, g.tgt_eq]
    · refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
      · rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
          hρ₁, pullback.lift_fst, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp,
          evalAt_app_ihomObj₀Equiv_symm]
        exact congrArg _ g.yonedaEquiv_symm_edge_app_zero
      · rw [← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp, Category.assoc, Category.assoc,
          hρ₂, pullback.lift_snd, yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
        refine congrArg _ ((ihomObj₀Equiv _ _).injective ?_)
        rw [ihomObj₀Equiv_ihom_map_app, ihomObj₀Equiv_app, uncurry_curry, Equiv.apply_symm_apply]
        have h₁ := congrArg yonedaEquiv.symm hge
        rw [← yonedaEquiv_symm_comp] at h₁
        refine h₁.trans ((Equiv.symm_apply_apply _ _).trans ?_)
        rw [← Category.assoc]
        congr 1
  have hQ {T : SSet.{u}} (l : T ⟶ (ihom Δ[1]).obj Y) (x : T _⦋0⦌) :
      yonedaEquiv (ihomObj₀Equiv _ _ (l.app _ x)) =
        yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ uncurry l) := by
    rw [ihomObj₀Equiv_app, ← Category.assoc (lift _ _)]
    congr 2
  have h₀ {n} (y : ((⊥ : K.Subcomplex) : SSet).obj n) : False := y.property
  obtain ⟨l, -, hl, hl'⟩ := exists_lift_of_forall_boundary_succ ρ Q hρ (⊥ : K.Subcomplex).ι
    { app _ := ↾fun y ↦ (h₀ y).elim, naturality _ _ _ := by ext y; exact (h₀ y).elim } b
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (h₀ y).elim))
    (fun y ↦ (h₀ y).elim) hb
  have h₁ : l ≫ evalAt z Y = f := by
    have := congrArg (· ≫ pullback.fst _ _) hl
    rwa [Category.assoc, hρ₁, pullback.lift_fst] at this
  have h₂ : l ≫ (ihom Δ[1]).map p = curry ((β_ _ _).hom ≫ h) := by
    have := congrArg (· ≫ pullback.snd _ _) hl
    rwa [Category.assoc, hρ₂, pullback.lift_snd] at this
  refine ⟨(β_ _ _).hom ≫ uncurry l, ?_, ?_, fun x ↦ ⟨(hl' x).1.of_edge_eq (hQ l x), ?_⟩⟩
  · rw [← h₁, ← curry_uncurry l, curry_evalAt, uncurry_curry, ← Category.assoc]
    congr 1
  · rw [Category.assoc, ← uncurry_natural_right, h₂, uncurry_curry,
      SymmetricCategory.symmetry_assoc]
  · rw [← hQ]
    exact (hl' x).2

/-- **Quasi-inverses over a base.** Let `p : Y ⟶ S` be an inner fibration of quasicategories, and
let `r : X ⟶ Y` be a map with the right lifting property against the inclusions
`∂Δ[n + 1] ⟶ Δ[n + 1]`, such that every vertex of `Y` is equivalent in its fibre to a vertex in the
image of `r`. Then there are a map `s : Y ⟶ X` and a homotopy over `S` from the identity to `s ≫ r`
whose components are equivalences. -/
theorem exists_quasiInverse_over (p : Y ⟶ S) [InnerFibration p] [S.Quasicategory] (r : X ⟶ Y)
    (hr : ∀ (n : ℕ) (t : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (b : Δ[n + 1] ⟶ Y),
      t ≫ r = ∂Δ[n + 1].ι ≫ b → ∃ l : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ r = b)
    (hs : ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (g : Edge y (r.app _ x)), g.IsEquivalence ∧
      p.app _ g.edge = S.σ 0 (p.app _ y)) :
    ∃ (s : Y ⟶ X) (H : Homotopy (𝟙 Y) (s ≫ r)), H.h ≫ p = fst _ _ ≫ p ∧
      ∀ y, (H.component y).IsEquivalence := by
  obtain ⟨H, h₀, hp, hH⟩ := exists_lift_homotopy_of_forall_vertex p (𝟙 Y) (fst _ _ ≫ p)
    (by simp) (fun y ↦ ∃ x, r.app _ x = y) fun y ↦ by
      obtain ⟨x, g, hg, hgp⟩ := hs y
      refine ⟨_, g, hg.isCoCartesian p, ⟨x, rfl⟩, hgp.trans ?_⟩
      rw [lift_fst_assoc, const_comp, σ_zero_eq_yonedaEquiv_const]
  have h' {n} (y : ((⊥ : Y.Subcomplex) : SSet).obj n) : False := y.property
  obtain ⟨s, -, hs, -⟩ := exists_lift_of_forall_boundary_succ r (fun _ ↦ True)
    (fun n t b w _ ↦ hr n t b w) (⊥ : Y.Subcomplex).ι
    { app _ := ↾fun y ↦ (h' y).elim, naturality _ _ _ := by ext y; exact (h' y).elim } (ι₁ ≫ H)
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ (h' y).elim))
    (fun _ ↦ trivial) fun y ↦ by
      obtain ⟨x, hx⟩ := (hH y).2
      refine ⟨x, trivial, hx.trans ?_⟩
      have := ((Homotopy.mk' H h₀ rfl : Homotopy (𝟙 Y) (ι₁ ≫ H)).component y).tgt_eq
      rwa [Homotopy.component_edge] at this
  have := quasicategory_of_innerFibration p
  refine ⟨s, .mk' H h₀ hs.symm, by simpa using hp, fun y ↦ ?_⟩
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ p).2 ⟨?_, ?_⟩
  · exact (hH y).1.of_edge_eq (Homotopy.component_edge (Homotopy.mk' H h₀ hs.symm) y).symm
  · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (p.app _ y))
    rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
      Homotopy.mk'_h, hp, lift_fst_assoc, const_comp, Edge.id_edge, σ_zero_eq_yonedaEquiv_const]

end SSet
