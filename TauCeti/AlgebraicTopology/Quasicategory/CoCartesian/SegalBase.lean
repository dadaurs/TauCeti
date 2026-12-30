/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverBase
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
public import TauCeti.CategoryTheory.Category.Pointed.SegalAction
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalConservative
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# The Segal condition in the homotopy category

Let `q : X ⟶ N(Fin_*)` satisfy the Segal condition. We show that the homotopy category of `X`, as a
category over `Fin_*`, satisfies the Segal condition: an object over `⟨n⟩` with its coCartesian
projections over inert maps which form a bijection on `{1, …, n}` is a Segal cone. We also show that
a morphism to such an object is coCartesian if its components are.

## Main results

* `SSet.IsSegalAlong.isCoCartesian_of_forall_comp`: coCartesian edges are detected on components.
* `SSet.IsSegal.isSegalCone_homMk`: coCartesian projections form a Segal cone in the homotopy
  category.
* `SSet.IsSegal.isEquivalence_of_map_eq_id`: edges over the identity of `⟨0⟩` are equivalences.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10 and Remark 2.1.1.14.
-/

public section

universe u v

open CategoryTheory Limits Simplicial Opposite TauCeti TauCeti.MarkedFinPointed

namespace SSet

open HomotopyCategory

/-- **CoCartesian edges are detected on Segal components.** An edge `f : x ⟶ y` is coCartesian if
its composites with coCartesian projections of `y` are coCartesian. -/
theorem IsSegalAlong.isCoCartesian_of_forall_comp {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} [CoCartesianFibration p] {ι : Type v} {s : S _⦋0⦌} {r : ι → S _⦋0⦌}
    {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)] (hp : IsSegalAlong p e)
    {x y : X _⦋0⦌} (hy : p.app _ y = s) (f : Edge x y) {y' : ι → X _⦋0⦌}
    (c : ∀ i, Edge y (y' i)) (hc : ∀ i, (c i).IsCoCartesian p)
    (hce : ∀ i, ((c i).map p).edge = (e i).edge) (k : ∀ i, Edge x (y' i))
    (hk : ∀ i, (k i).IsCoCartesian p) (h : ∀ i, homMk f ≫ homMk (c i) = homMk (k i)) :
    f.IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  subst hy
  obtain ⟨z, j, hj, hje⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) (f.map p)
  obtain ⟨t, a, ha⟩ := hj.exists_compStruct f hje.symm
  have ht : (t.map p).edge = S.σ 0 (p.app _ y) := by
    refine Eq.trans ?_ ((congrArg (S.δ 0) ha).trans ?_)
    · rw [← δ_naturality_apply, a.d₀]
      rfl
    · refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans (congrArg _ ?_)
      exact (congrArg (S.δ 0) hje).trans (f.map p).tgt_eq
  have hjt : homMk j ≫ homMk t = homMk f := homMk_comp_homMk a
  refine hj.of_compStruct ((hp.isEquivalence_of_forall_square_of_map_eq t ht fun i ↦ ?_)
    |>.isCoCartesian p) a
  obtain ⟨m, hm⟩ := homMk_surjective (homMk t ≫ homMk (c i))
  have hjm : homMk j ≫ homMk m = homMk (k i) := by
    rw [hm, ← h i, ← hjt, Category.assoc]
  obtain ⟨b⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hjm
  refine ⟨_, _, m, c i, .id _, hj.right_of_compStruct (hk i) b, hc i, hce i,
    Edge.isEquivalence_id _, ?_⟩
  rw [homMk_id, Category.comp_id, hm]

/-- **The Segal condition in the homotopy category.** Let `y` be an object over `c`, let
`f j : c ⟶ m j` be inert maps such that every element of `c` other than the basepoint is sent to an
element other than the basepoint by exactly one of them, and let `r j` be coCartesian edges out of
`y` over `f j`. Then the classes of the edges `r j` form a Segal cone. -/
theorem IsSegal.isSegalCone_homMk {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    [CoCartesianFibration q] (hq : IsSegal q) {J : Type u} {c : FinPointed.{u}}
    {m : J → FinPointed.{u}} (f : ∀ j, c ⟶ m j) (hf : ∀ j, (f j).IsInert)
    (h : ∀ i : Fin c.len, ∃! j, (f j).toFun i.succ ≠ 0) {y : X _⦋0⦌} (hy : q.app _ y = c.vertex)
    {z : J → X _⦋0⦌} (r : ∀ j, Edge y (z j)) (hr : ∀ j, (r j).IsCoCartesian q)
    (hrf : ∀ j, ((r j).map q).edge = (nerve.edgeMk (f j)).edge) :
    IsSegalCone (toBase q) fun j ↦ homMk (r j) := by
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hS := hq.isSegalAlong_of_isInert f hf h
  have hr' (j) : (toBase q).IsHomLift (f j) (homMk (r j)) := isHomLift_homMk_iff.2 (hrf j)
  refine .of_isHomLift f (congrArg nerveEquiv hy) fun x φ g hg ↦ ?_
  induction x with
  | mk x =>
  obtain ⟨x', k, hk, hkφ, hx'⟩ := nerve.exists_isCoCartesian_lift_edgeMk (q := q) (y := x)
    (nerveEquiv.symm_apply_apply _).symm φ
  have hkc : (toBase q).IsStronglyCocartesian φ (homMk k) :=
    hk.isStronglyCocartesian_homMk hkφ
  have hid : (nerve.edgeMk (𝟙 c)).edge = (nerve FinPointed.{u}).σ 0 c.vertex :=
    (nerve.σ_zero_nerveEquiv_symm c).symm
  have hg' (j) : ∃ g' : Edge x' (z j), (g'.map q).edge = (nerve.edgeMk (f j)).edge ∧
      homMk k ≫ homMk g' = g j := by
    obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ :=
      Functor.IsStronglyCocartesian.universal_property (toBase q) φ (homMk k) (f j) _ rfl (g j)
    obtain ⟨g', rfl⟩ := homMk_surjective χ
    exact ⟨g', isHomLift_homMk_iff.1 h₁, h₂⟩
  choose g' hg' hkg' using hg'
  obtain ⟨u, hu, hur⟩ := hS.exists_homMk_comp_eq hx' hy r hr hrf g' hg'
  refine ⟨homMk k ≫ homMk u, ⟨?_, fun j ↦ ?_⟩, fun v hv ↦ ?_⟩
  · have : (toBase q).IsHomLift (𝟙 c) (homMk u) := isHomLift_homMk_iff.2 (hu.trans hid.symm)
    exact IsHomLift.comp_lift_id_right (toBase q) φ (homMk k) (homMk u)
  · rw [Category.assoc, hur, hkg']
  · have hv₁ : (toBase q).IsHomLift (φ ≫ 𝟙 c) v := by
      rw [Category.comp_id]
      exact hv.1
    obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ :=
      Functor.IsStronglyCocartesian.universal_property (toBase q) φ (homMk k) (𝟙 c) _ rfl v
    obtain ⟨u', rfl⟩ := homMk_surjective χ
    have hu' := (isHomLift_homMk_iff.1 h₁).trans hid
    rw [← h₂]
    refine congrArg (homMk k ≫ ·) (hS.homMk_eq_of_comp_eq hu' hu r hr hrf fun j ↦ ?_)
    rw [hur]
    have : (toBase q).IsHomLift (f j) (homMk (g' j)) := isHomLift_homMk_iff.2 (hg' j)
    refine Functor.IsStronglyCocartesian.ext (toBase q) φ (homMk k) (f j) ?_
    rw [hkg', ← hv.2 j, ← h₂, Category.assoc]

/-- The projections of an object over `⟨2⟩` satisfy the Segal condition in the homotopy category. -/
theorem IsSegal.isSegalCone_homMk_projTwo {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    [CoCartesianFibration q] (hq : IsSegal q) {y : X _⦋0⦌}
    (hy : q.app _ y = (FinPointed.mk 2).vertex) {z : Fin 2 → X _⦋0⦌} (r : ∀ j, Edge y (z j))
    (hr : ∀ j, (r j).IsCoCartesian q)
    (hrf : ∀ j, ((r j).map q).edge = (nerve.edgeMk (projTwo.{u} j)).edge) :
    IsSegalCone (toBase q) fun j ↦ homMk (r j) :=
  .of_equiv Equiv.ulift.{u} (hq.isSegalCone_homMk (fun j : ULift.{u} (Fin 2) ↦ projTwo j.down)
    (fun j ↦ isInert_projTwo j.down) (fun i ↦ (Equiv.ulift.existsUnique_congr fun {_} ↦ Iff.rfl).2
      (existsUnique_projTwo i)) hy _ (fun j ↦ hr j.down) fun j ↦ hrf j.down)

/-- CoCartesian edges with target over `⟨2⟩` are detected on the two projections. -/
theorem IsSegal.isCoCartesian_of_projTwo {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    [CoCartesianFibration q] (hq : IsSegal q) {x y : X _⦋0⦌}
    (hy : q.app _ y = (FinPointed.mk 2).vertex) (f : Edge x y) {z : Fin 2 → X _⦋0⦌}
    (c : ∀ j, Edge y (z j)) (hc : ∀ j, (c j).IsCoCartesian q)
    (hcf : ∀ j, ((c j).map q).edge = (nerve.edgeMk (projTwo.{u} j)).edge) (k : ∀ j, Edge x (z j))
    (hk : ∀ j, (k j).IsCoCartesian q) (h : ∀ j, homMk f ≫ homMk (c j) = homMk (k j)) :
    f.IsCoCartesian q :=
  (hq.isSegalAlong_of_isInert (fun j : ULift.{u} (Fin 2) ↦ projTwo j.down)
    (fun j ↦ isInert_projTwo j.down) (fun i ↦ (Equiv.ulift.existsUnique_congr fun {_} ↦ Iff.rfl).2
      (existsUnique_projTwo i))).isCoCartesian_of_forall_comp hy f (fun j ↦ c j.down)
    (fun j ↦ hc j.down) (fun j ↦ hcf j.down) (fun j ↦ k j.down) (fun j ↦ hk j.down)
    fun j ↦ h j.down

/-- Edges over the identity of `⟨0⟩` are equivalences. -/
theorem IsSegal.isEquivalence_of_map_eq_id {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}
    [CoCartesianFibration q] (hq : IsSegal q) {x y : X _⦋0⦌} (g : Edge x y)
    (hg : (g.map q).edge = (nerve FinPointed.{u}).σ 0 (FinPointed.mk 0).vertex) :
    g.IsEquivalence :=
  (hq.isSegalAlong_of_isInert (J := PEmpty.{u + 1}) (c := .mk 0) (m := fun a ↦ a.elim)
    (fun a ↦ a.elim) (fun a ↦ a.elim) fun i ↦ i.elim0).isEquivalence_of_forall_square_of_map_eq g hg
      fun a ↦ a.elim

end SSet
