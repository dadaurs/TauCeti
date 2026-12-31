/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.CommAlgebras
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.HigherPresentable
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactExtension

/-!
# Stefanich rings

Let `κ` be an uncountable regular cardinal. The functors `End(1) : CAlg((n + 1)Pr) ⟶ CAlg(nPr)` form
a tower of quasicategories. Its homotopy limit is the quasicategory of *Stefanich rings*:

`StRing = lim (CAlg(1Pr) ⟵ CAlg(2Pr) ⟵ ⋯)`.

An object is a sequence of commutative algebras `A n` of `nPr` with equivalences between `A n` and
the endomorphism algebra of the unit of `A (n + 1)`.

## Main definitions and results

* `SSet.nPr.unitEnd`: the functors `End(1)` between the levels.
* `SSet.stefanichRing`: the quasicategory of Stefanich rings.
* `SSet.stefanichRing.level`: the projections to `CAlg(nPr)`.
* `SSet.stefanichRing.exists_lift_iff`: functors to the quasicategory of Stefanich rings.
* `SSet.stefanichRing.exists_vertex_iff`: the objects.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Definition 3.13.
-/

public section

universe u w

open CategoryTheory Simplicial Opposite TauCeti SSet.InfinityOperad

namespace SSet

open HomotopyCategory

private lemma const_app_point {Y : SSet.{u}} (y : Y _⦋0⦌) (x : Δ[0] _⦋0⦌) :
    (const y : Δ[0] ⟶ Y).app _ x = y := by simp

/-- The constant functors at two vertices of a quasicategory are equivalent if and only if the
vertices are equivalent. -/
lemma equivalentFunctors_const_iff {Y : SSet.{u}} [Y.Quasicategory] (a b : Y _⦋0⦌) :
    EquivalentFunctors (const a : Δ[0] ⟶ Y) (const b) ↔ ∃ e : Edge a b, e.IsEquivalence := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have := h.nonempty_iso_app (stdSimplex.objEquiv.symm (𝟙 _))
    rw [const_app_point, const_app_point] at this
    exact nonempty_iso_mk_iff.1 this
  · have h (y : Y _⦋0⦌) : (constMaps Δ[0] Y).app _ y = (ihomObj₀Equiv _ _).symm (const y) :=
      (Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_constMaps_app _ _)
    have := nonempty_iso_mk_iff.2 ⟨_, he.map (constMaps Δ[0] Y)⟩
    rwa [h, h] at this

variable {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)

instance innerFibration_nPr_proj (n : ℕ) : InnerFibration (nPr hκ hκ' n).proj :=
  (nPr hκ hκ' n).isCardinalPresentablyMonoidal.innerFibration

/-- The functor `End(1) : CAlg((n + 2)Pr) ⟶ CAlg((n + 1)Pr)`, which sends a commutative algebra `D`
to the endomorphism algebra of the unit of `D`. -/
noncomputable def nPr.unitEnd (n : ℕ) :
    (commAlgebras (nPr hκ hκ' (n + 1)).proj : SSet) ⟶ commAlgebras (nPr hκ hκ' n).proj :=
  (nPr hκ hκ' n).unitEnd hκ hκ'

lemma nPr.unitEnd_def (n : ℕ) : nPr.unitEnd hκ hκ' n = (nPr hκ hκ' n).unitEnd hκ hκ' := (rfl)

/-- **Stefanich rings.** The homotopy limit of the quasicategories `CAlg(nPr)` along the functors
`End(1)`. The level `n` is `CAlg((n + 1)Pr)`. -/
@[expose]
noncomputable def stefanichRing : SSet.{w + 2} :=
  (commAlgebraSequence (fun n ↦ (nPr hκ hκ' n).proj) fun n ↦
    nPr.unitEnd hκ hκ' n).sections

instance quasicategory_stefanichRing : Quasicategory (stefanichRing hκ hκ') :=
  commAlgebraSequence.quasicategory (fun n ↦ (nPr hκ hκ' n).proj) fun n ↦
    nPr.unitEnd hκ hκ' n

namespace stefanichRing

/-- The projection from Stefanich rings to the commutative algebras of `(n + 1)Pr`. -/
@[expose]
noncomputable def level (n : ℕ) :
    stefanichRing hκ hκ' ⟶ commAlgebras (nPr hκ hκ' n).proj :=
  (commAlgebraSequence (fun n ↦ (nPr hκ hκ' n).proj) fun n ↦
    nPr.unitEnd hκ hκ' n).ev n

/-- **Functors to Stefanich rings.** A sequence of functors `x n` to `CAlg(nPr)` lifts to a functor
to Stefanich rings if and only if `x n` is equivalent to the composite of `x (n + 1)` with `End(1)`
for each `n`. -/
theorem exists_lift_iff {K : SSet.{w + 2}}
    (x : ∀ n, K ⟶ (commAlgebras (nPr hκ hκ' n).proj : SSet)) :
    (∃ f : K ⟶ stefanichRing hκ hκ', ∀ n, f ≫ level hκ hκ' n = x n) ↔
      ∀ n, EquivalentFunctors (x n) (x (n + 1) ≫ nPr.unitEnd hκ hκ' n) :=
  (commAlgebraSequence.exists_lift_iff _ _ x).trans
    (forall_congr' fun _ ↦ EquivalentFunctors.iff_exists_edge.symm)

/-- **Objects of Stefanich rings.** A sequence of commutative algebras `A n` of `(n + 1)Pr`
underlies a Stefanich ring if and only if `A n` is equivalent to the endomorphism algebra of the
unit of `A (n + 1)` for each `n`. -/
theorem exists_vertex_iff (A : ∀ n, (commAlgebras (nPr hκ hκ' n).proj : SSet) _⦋0⦌) :
    (∃ R : (stefanichRing hκ hκ') _⦋0⦌, ∀ n, (level hκ hκ' n).app _ R = A n) ↔
      ∀ n, ∃ e : Edge (A n) ((nPr.unitEnd hκ hκ' n).app _ (A (n + 1))),
        e.IsEquivalence := by
  have key := exists_lift_iff hκ hκ' (K := Δ[0]) fun n ↦ const (A n)
  simp only [const_comp, equivalentFunctors_const_iff] at key
  rw [← key]
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨const R, fun n ↦ by rw [const_comp, hR]⟩, fun ⟨f, hf⟩ ↦
    ⟨f.app _ (stdSimplex.objEquiv.symm (𝟙 _)), fun n ↦ ?_⟩⟩
  exact (congrArg (fun g ↦ g.app _ (stdSimplex.objEquiv.symm (𝟙 _))) (hf n)).trans
    (const_app_point _ _)

end stefanichRing

end SSet

end
