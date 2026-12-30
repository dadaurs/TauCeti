/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyFiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalFamily

/-!
# The Segal condition for families of functors

Let `q : X ⟶ B` be a coCartesian fibration, and let `f : K × Z ⟶ B` be a family of maps with
parameters in the nerve `Z` of a category. We show that the family of the lifts of these maps to
`X`, which send a given set of edges to coCartesian edges, satisfies the Segal condition along maps
`g j` of `Z` if `q` satisfies it along the edges `f(k, g j)` for all vertices `k` of `K`.

## Main results

* `SSet.markedFamily.isSegalAlong_π`.

## References

* J. Lurie, *Higher Algebra*, §3.3.3.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet.markedFamily

variable {X B K : SSet.{u}} {q : X ⟶ B}

/-- The Segal condition along equal families of edges. -/
private lemma _root_.SSet.IsSegalAlong.congr_edge {S : SSet.{u}} {p : X ⟶ S} [InnerFibration p]
    {J : Type u} {s s' : S _⦋0⦌} {r r' : J → S _⦋0⦌} {e : ∀ i, Edge s (r i)}
    {e' : ∀ i, Edge s' (r' i)} (h : IsSegalAlong p e) (hs : s = s')
    (he : ∀ i, (e i).edge = (e' i).edge) : IsSegalAlong p e' := by
  subst hs
  exact h.of_edge_eq he

section bot

variable {Z : SSet.{u}} (f : ((⊥ : K.Subcomplex) : SSet) ⊗ Z ⟶ B)

private def botDesc (W Y : SSet.{u}) : ((⊥ : K.Subcomplex) : SSet) ⊗ W ⟶ Y where
  app n := ↾fun x ↦ x.1.property.elim
  naturality _ _ _ := by
    ext x
    exact x.1.property.elim

private lemma bot_hom_ext {W Y : SSet.{u}} (g g' : ((⊥ : K.Subcomplex) : SSet) ⊗ W ⟶ Y) :
    g = g' :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.property.elim)

/-- There is a unique functor on the empty simplicial set. -/
private lemma isIso_bot (q : X ⟶ B) : IsIso (ι q f ∅ ≫ ihomFamily.π q f) := by
  refine ⟨lift (𝟙 Z) (botDesc _ _) (bot_hom_ext _ _) fun _ _ _ _ h ↦ h.elim, ?_, ?_⟩
  · refine hom_ext ?_ (bot_hom_ext _ _)
    rw [Category.assoc, lift_ι_assoc, ihomFamily.lift_π, Category.comp_id, Category.id_comp]
  · rw [lift_ι_assoc, ihomFamily.lift_π]

end bot

variable {Z : Type u} [SmallCategory Z] {f : K ⊗ nerve Z ⟶ B} {M : Set (K _⦋1⦌)}
  [B.Quasicategory] [K.Quasicategory] [CoCartesianFibration q]

private abbrev cone {J : Type u} {z : Z} {w : J → Z} (g : ∀ j, z ⟶ w j) :
    WithInitial (Discrete J) ⥤ Z :=
  WithInitial.lift (Discrete.functor w) (fun j ↦ g j.as) (by
    rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
    exact Category.comp_id _)

/-- **The Segal condition for a family of functors.** If `q` satisfies the Segal condition along the
edges `f(k, g j)` for all vertices `k` of `K`, then the family of the lifts of `f` satisfies it
along the edges `g j`. -/
theorem isSegalAlong_π {J : Type u} {z : Z} {w : J → Z} (g : ∀ j, z ⟶ w j)
    (h : ∀ k : K _⦋0⦌, IsSegalAlong q fun j ↦ ((Edge.id k).tensor (nerve.edgeMk (g j))).map f) :
    IsSegalAlong (ι q f M ≫ ihomFamily.π q f) fun j ↦ nerve.edgeMk (g j) := by
  let a : ((⊥ : K.Subcomplex) : SSet) ⟶ K := (⊥ : K.Subcomplex).ι
  let π₀ := ι q (a ▷ nerve Z ≫ f) ∅ ≫ ihomFamily.π q (a ▷ nerve Z ≫ f)
  let r : markedFamily q f M ⟶ markedFamily q (a ▷ nerve Z ≫ f) ∅ :=
    restr q a rfl fun _ h ↦ h.elim
  have : IsIso π₀ := isIso_bot _ q
  have hr : r ≫ π₀ = ι q f M ≫ ihomFamily.π q f := by
    rw [restr_ι_assoc, ihomFamily.restr_π]
  have : CoCartesianFibration r :=
    .of_isPullback (.of_horiz_isIso ⟨show 𝟙 _ ≫ _ = r ≫ π₀ by rw [hr, Category.id_comp]⟩)
  let hx := WithInitial.starInitial (C := Discrete J)
  have hj : Function.Injective fun j : J ↦ (.of ⟨j⟩ : WithInitial (Discrete J)) := fun i j h ↦ by
    cases h
    rfl
  let φ : nerve (WithInitial (Discrete J)) ⟶ markedFamily q (a ▷ nerve Z ≫ f) ∅ :=
    nerveMap (cone g) ≫ inv π₀
  have hφ : φ ≫ 𝟙 _ ≫ π₀ = nerveMap (cone g) := by simp [φ]
  have hc (j : J) : (nerveMap (cone g)).app (op ⦋1⦌)
      (nerve.edgeMk (hx.to (.of ⟨j⟩ : WithInitial (Discrete J)))).edge =
        (nerve.edgeMk (g j)).edge :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₁ : IsSegalAlong r fun j ↦
      (nerve.edgeMk (hx.to (.of ⟨j⟩ : WithInitial (Discrete J)))).map φ := by
    refine isSegalAlong_of_isPullback_restr (q := q) (f := f) (M := M) (M₀ := ∅) a rfl
      (fun _ h ↦ h.elim) (.of_horiz_isIso (snd := r) ⟨show 𝟙 _ ≫ r = r ≫ 𝟙 _ by simp⟩)
      hx.nerveContraction.h hx.nerveContraction.h₀ hx.nerveContraction.h₁
      hx.lift_const_nerveContraction_h (nerveEquiv.symm.injective.comp hj)
      (fun j ↦ nerve.edgeMk (hx.to (.of ⟨j⟩))) φ
      (fun x y ε ↦ Edge.isCoCartesian_of_isIso _ π₀) fun k ↦ ?_
    refine (h k).congr_edge ?_ fun j ↦ ?_
    · refine congrArg (fun z ↦ f.app (op ⦋0⦌) (k, z)) ?_
      exact (congrArg (fun k ↦ k.app (op ⦋0⦌) (nerveEquiv.symm (.star))) hφ).symm
    · refine congrArg (fun z ↦ f.app (op ⦋1⦌) ((Edge.id k).edge, z)) ?_
      exact ((congrArg (fun k ↦ k.app (op ⦋1⦌) (nerve.edgeMk (hx.to (.of ⟨j⟩))).edge) hφ).trans
        (hc j)).symm
  have h₂ : IsPullback (𝟙 _) (ι q f M ≫ ihomFamily.π q f) r (inv π₀) :=
    .of_horiz_isIso ⟨by rw [← hr, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp]⟩
  refine IsSegalAlong.of_isPullback h₂ (h₁.congr_edge ?_ fun j ↦ ?_)
  · rfl
  · exact congrArg ((inv π₀).app (op ⦋1⦌)) (hc j)

end SSet.markedFamily
