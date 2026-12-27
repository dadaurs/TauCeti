/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Topology.Category.LightProfinite.Limits

/-!
# Hypercovers by light profinite sets

A *hypercover* of a light profinite set `S` is an augmented simplicial light profinite set `X` with
augmentation object `S` such that all the matching maps `X n ⟶ (cosk_{n - 1} X) n`, formed over `S`,
are surjective. Since the forgetful functor to sets preserves limits, this says that the map of
simplicial sets underlying the augmentation has the right lifting property against the inclusions
`∂Δ[n] ⟶ Δ[n]`, that is, against all monomorphisms.

## Main definitions and results

* `LightProfinite.IsHypercover`: hypercovers by light profinite sets.
* `LightProfinite.isHypercover_iff`: the description by the inclusions `∂Δ[n] ⟶ Δ[n]`.
* `LightProfinite.isHypercover_augmentedCechNerve`: the Čech nerve of a surjection is a hypercover.

## References

* D. Clausen and P. Scholze, *Analytic stacks*, lecture series, 2023/24, Lectures 2 and 3.
* J. Lurie, *Higher Topos Theory*, Section 6.5.3.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite SSet

namespace LightProfinite

/-- An augmented simplicial light profinite set `X` is a *hypercover* of its augmentation object if
the underlying map of simplicial sets, from `X` to the constant simplicial set at the augmentation
object, has the right lifting property against all monomorphisms. -/
def IsHypercover (X : SimplicialObject.Augmented LightProfinite.{u}) : Prop :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp
    ((((SimplicialObject.Augmented.whiskering _ _).obj (forget LightProfinite.{u})).obj X).hom)

/-- An augmented simplicial light profinite set is a hypercover if and only if the underlying map of
simplicial sets has the right lifting property against the inclusions `∂Δ[n] ⟶ Δ[n]`. -/
lemma isHypercover_iff (X : SimplicialObject.Augmented LightProfinite.{u}) :
    IsHypercover X ↔ ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (((SimplicialObject.Augmented.whiskering _ _).obj
        (forget LightProfinite.{u})).obj X).hom := by
  rw [IsHypercover, SSet.rlp_monomorphisms]
  exact ⟨fun h n ↦ h _ ⟨n⟩, fun h _ _ _ ⟨n⟩ ↦ h n⟩

section CechNerve

variable (f : Arrow LightProfinite.{u})

/-- Points of a term of the Čech nerve are determined by their coordinates. -/
private lemma cechNerve_ext {n : SimplexCategoryᵒᵖ} {x y : f.cechNerve.obj n}
    (h : ∀ i, WidePullback.π (fun _ ↦ f.hom) i x = WidePullback.π (fun _ ↦ f.hom) i y) : x = y := by
  let p (z : f.cechNerve.obj n) : LightProfinite.of PUnit.{u + 1} ⟶ f.cechNerve.obj n :=
    CompHausLike.ofHom _ (.const _ z)
  suffices p x = p y from congrArg (fun q ↦ q PUnit.unit) this
  have key (i) : p x ≫ WidePullback.π (fun _ ↦ f.hom) i = p y ≫ WidePullback.π (fun _ ↦ f.hom) i :=
    ConcreteCategory.hom_ext _ _ fun _ ↦ h i
  refine WidePullback.hom_ext _ _ _ key ?_
  rw [← WidePullback.π_arrow (fun _ ↦ f.hom) 0, reassoc_of% key]

/-- Families of points with the same image are points of the Čech nerve. -/
private lemma exists_cechNerve (n : SimplexCategoryᵒᵖ) (t : Fin (n.unop.len + 1) → f.left)
    (s : f.right) (h : ∀ i, f.hom (t i) = s) :
    ∃ x : f.cechNerve.obj n, ∀ i, WidePullback.π (fun _ ↦ f.hom) i x = t i := by
  let l : LightProfinite.of PUnit.{u + 1} ⟶ f.cechNerve.obj n :=
    WidePullback.lift (CompHausLike.ofHom _ (.const _ s))
      (fun i ↦ CompHausLike.ofHom _ (.const _ (t i)))
      fun i ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ h i
  refine ⟨l PUnit.unit, fun i ↦ ?_⟩
  have hl : l ≫ WidePullback.π (fun _ ↦ f.hom) i = CompHausLike.ofHom _ (.const _ (t i)) :=
    WidePullback.lift_π _ _ _ _ _
  exact ConcreteCategory.congr_hom hl PUnit.unit

/-- The coordinates of the image of a point under a simplicial operator. -/
private lemma π_cechNerve_map {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (x : f.cechNerve.obj n) (i) :
    WidePullback.π (fun _ ↦ f.hom) i (f.cechNerve.map g x) =
      WidePullback.π (fun _ ↦ f.hom) (g.unop.toOrderHom i) x :=
  ConcreteCategory.congr_hom (WidePullback.lift_π (fun _ ↦ f.hom) _ _ _ i) x

/-- The coordinates of a point have the same image in the base. -/
private lemma hom_π_cechNerve {n : SimplexCategoryᵒᵖ} (x : f.cechNerve.obj n) (i) :
    f.hom (WidePullback.π (fun _ ↦ f.hom) i x) = WidePullback.base (fun _ ↦ f.hom) x :=
  ConcreteCategory.congr_hom (WidePullback.π_arrow (fun _ ↦ f.hom) i) x

/-- **The Čech nerve of a surjection of light profinite sets is a hypercover.** -/
theorem isHypercover_augmentedCechNerve (hf : Function.Surjective f.hom) :
    IsHypercover f.augmentedCechNerve := by
  intro A B i (_ : Mono i)
  refine ⟨fun {t y} sq ↦ ?_⟩
  -- The common image in `S` of the vertices of a simplex.
  have hy {n : SimplexCategoryᵒᵖ} (b : B.obj n) (g : n ⟶ op ⦋0⦌) :
      y.app _ (B.map g b) = y.app n b := by
    rw [NatTrans.naturality_apply]
    rfl
  -- The images of the vertices of `B`, prescribed on `A`.
  have hτ (b : B _⦋0⦌) : ∃ x : f.left, f.hom x = y.app _ b ∧
      ∀ a, i.app _ a = b → WidePullback.π (fun _ ↦ f.hom) 0 (t.app _ a) = x := by
    by_cases h : ∃ a, i.app _ a = b
    · obtain ⟨a, rfl⟩ := h
      refine ⟨WidePullback.π (fun _ ↦ f.hom) 0 (t.app _ a), ?_, fun a' ha ↦ ?_⟩
      · exact (hom_π_cechNerve f _ 0).trans (ConcreteCategory.congr_hom (congr_app sq.w _) a)
      · rw [(mono_iff_injective _).1 (inferInstanceAs (Mono (i.app _))) ha]
    · obtain ⟨x, hx⟩ := hf (y.app _ b)
      exact ⟨x, hx, fun a ha ↦ (h ⟨a, ha⟩).elim⟩
  choose τ hτ hτ' using hτ
  let v (n : SimplexCategoryᵒᵖ) (k : Fin (n.unop.len + 1)) : n ⟶ op ⦋0⦌ :=
    (SimplexCategory.const ⦋0⦌ n.unop k).op
  choose L hL using fun (n : SimplexCategoryᵒᵖ) (b : B.obj n) ↦
    exists_cechNerve f n (fun k ↦ τ (B.map (v n k) b)) (y.app n b) fun k ↦ by rw [hτ, hy]
  refine ⟨⟨⟨{ app := fun n ↦ ↾(L n), naturality := fun n m g ↦ ?_ }, ?_, ?_⟩⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun b ↦ cechNerve_ext f fun k ↦ ?_
    refine (hL m _ k).trans (.trans ?_ (π_cechNerve_map f g (L n b) k).symm)
    exact (congrArg τ (ConcreteCategory.congr_hom (B.map_comp g (v m k)) b)).symm.trans
      (hL n b (g.unop.toOrderHom k)).symm
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      cechNerve_ext f fun k ↦ ?_)
    refine (hL n _ k).trans ?_
    refine (hτ' _ (A.map (v n k) a) (NatTrans.naturality_apply i _ _)).symm.trans ?_
    exact (congrArg _ (NatTrans.naturality_apply t _ _)).trans
      (π_cechNerve_map f (v n k) (t.app n a) 0)
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_)
    refine (hom_π_cechNerve f (L n b) 0).symm.trans ?_
    rw [hL, hτ, hy]

end CechNerve

end LightProfinite
