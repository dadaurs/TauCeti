/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Diagram
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Functors
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.AdjointFunctor
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Extension

/-!
# Functors between accessible quasicategories and functors between their compact objects

Let `C` and `D` be `κ`-accessible quasicategories with `κ`-small colimits, and write `C^κ` for the
full subcategory of `κ`-compact objects of `C`. Consider the quasicategory `Fun^{L,κ}(C, D)` of
functors that preserve small colimits and `κ`-compact objects, and the quasicategory
`Fun^{κ-colim}(C^κ, D^κ)` of functors that preserve `κ`-small colimits. We show that restriction to
`κ`-compact objects is a trivial fibration `Fun^{L,κ}(C, D) ⟶ Fun^{κ-colim}(C^κ, D^κ)`
(`SSet.QCat.rlp_restrictToCompact`). This is the statement of Gabriel–Ulmer duality on
quasicategories of functors.

The square with the restriction `Fun^{κ-filt}(C, D) ⟶ Fun(C^κ, D)` of functors preserving
`κ`-filtered colimits is a pullback, because a functor preserving `κ`-filtered colimits preserves
all small colimits as soon as its restriction to `C^κ` preserves `κ`-small ones. That restriction
is a trivial fibration by the universal property of `C ≃ Ind_κ(C^κ)`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10 and 5.5.7.10.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
  SimplicialCategory Simplicial

universe w u

namespace SSet.QCat

variable (κ : Cardinal.{w})

/-- The class of functors that preserve `κ`-small colimits. -/
@[expose] def preservesCardinalSmallColimits : FunctorProperty.{u} :=
  fun _ _ F ↦ PreservesCardinalSmallColimits F.hom κ

/-- The class of functors that preserve small colimits and `κ`-compact objects. -/
@[expose] def preservesColimitsAndCompactObjects : FunctorProperty.{u} :=
  fun _ _ F ↦ preservesSmallColimits.{w} F ∧ PreservesCompactObjects F κ

instance : MorphismProperty.IsMultiplicative (preservesCardinalSmallColimits.{w, u} κ) where
  id_mem _ := PreservesCardinalSmallColimits.id
  comp_mem F G (_ : PreservesCardinalSmallColimits _ κ) (_ : PreservesCardinalSmallColimits _ κ) :=
    PreservesCardinalSmallColimits.comp F.hom G.hom

instance : MorphismProperty.IsMultiplicative (preservesColimitsAndCompactObjects.{w, u} κ) where
  id_mem _ := ⟨preservesSmallColimits.id_mem _, fun _ h ↦ h⟩
  comp_mem F G hF hG :=
    ⟨preservesSmallColimits.comp_mem F G hF.1 hG.1, fun x h ↦ hG.2 _ (hF.2 x h)⟩

lemma homEquiv'_symm_hom {A B : QCat.{u}} (x : ((ihom A.obj).obj B.obj) _⦋0⦌) :
    ((homEquiv' A B).symm x).hom = ihomObj₀Equiv A.obj B.obj x := by
  obtain ⟨F, rfl⟩ := (homEquiv' A B).surjective x
  rw [Equiv.symm_apply_apply, homEquiv'_eq, Equiv.apply_symm_apply]

section Restrict

variable {A : SSet.{u}} (C D : QCat.{u})

variable {D κ} in
/-- A family of functors with values in `κ`-compact objects, as a family of functors to the
quasicategory of `κ`-compact objects. -/
noncomputable def liftToCompact {K : SSet.{u}} (f : K ⟶ (ihom A).obj D.obj)
    (h : ∀ k a, IsCardinalCompact ((ihomObj₀Equiv _ _ (f.app _ k)).app _ a) κ) :
    K ⟶ (ihom A).obj (compactPart D κ).obj :=
  curry (Subcomplex.lift (uncurry f) (by
    rw [compactObjects_eq]
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun ⟨a, k⟩ ↦ ?_
    rw [← ihomObj₀Equiv_app_vertex]
    exact h k a))

variable {D κ} in
@[reassoc (attr := simp)]
lemma liftToCompact_map_ι {K : SSet.{u}} (f : K ⟶ (ihom A).obj D.obj)
    (h : ∀ k a, IsCardinalCompact ((ihomObj₀Equiv _ _ (f.app _ k)).app _ a) κ) :
    liftToCompact f h ≫ (ihom A).map (compactPartι D κ).hom = f := by
  rw [liftToCompact, ← curry_natural_right]
  exact (congrArg curry (Subcomplex.lift_ι _ _)).trans (curry_uncurry f)

instance (A : SSet.{u}) : Mono ((ihom A).map (compactPartι D κ).hom) := by
  have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction A)
  have : Mono (compactPartι D κ).hom := inferInstanceAs (Mono (D.obj.compactObjects κ).ι)
  infer_instance

variable {C D κ} in
/-- If a family of functors `C ⟶ D` restricts to a family of functors `C^κ ⟶ D^κ`, then so does
each of its members. -/
lemma homEquiv'_symm_comp_compactPartι {K : SSet.{u}} {F : K ⟶ (ihom C.obj).obj D.obj}
    {G : K ⟶ (ihom (compactPart C κ).obj).obj (compactPart D κ).obj}
    (h : G ≫ (ihom _).map (compactPartι D κ).hom = F ≫ (pre (compactPartι C κ).hom).app _)
    (k : K _⦋0⦌) :
    (homEquiv' _ _).symm (G.app _ k) ≫ compactPartι D κ =
      compactPartι C κ ≫ (homEquiv' _ _).symm (F.app _ k) := by
  ext1
  have h' := congr($(h).app _ k)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h'
  have h'' := congr(ihomObj₀Equiv _ _ $h')
  rw [ihomObj₀Equiv_ihom_map_app, ← (ihomObj₀Equiv _ _).symm_apply_apply (F.app _ k),
    pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply] at h''
  exact (congrArg (· ≫ _) (homEquiv'_symm_hom _)).trans
    (h''.trans (congrArg (_ ≫ ·) (homEquiv'_symm_hom _).symm))

end Restrict

section Accessible

variable {κ} {C D : QCat.{max w u}} [IsCardinalAccessible C.obj κ]
  [C.obj.HasCardinalSmallColimits κ] [IsCardinalAccessible D.obj κ]
  [D.obj.HasCardinalSmallColimits κ]

/-- A functor `G : C ⟶ D` that preserves `κ`-filtered colimits and restricts to
`g : C^κ ⟶ D^κ` preserves small colimits and `κ`-compact objects if and only if `g` preserves
`κ`-small colimits. -/
theorem preservesColimitsAndCompactObjects_iff (G : C ⟶ D)
    [PreservesCardinalFilteredColimits G.hom κ] (g : compactPart C κ ⟶ compactPart D κ)
    (h : g ≫ compactPartι D κ = compactPartι C κ ≫ G) :
    preservesColimitsAndCompactObjects.{w} κ G ↔ preservesCardinalSmallColimits.{w} κ g := by
  have h' : g.hom ≫ (D.obj.compactObjects κ).ι = (C.obj.compactObjects κ).ι ≫ G.hom :=
    congr($(h).hom)
  rw [preservesCardinalSmallColimits,
    ← IsCardinalAccessible.preservesCardinalSmallColimits_comp_compactObjects_ι_iff, h']
  constructor
  · rintro ⟨h₁, -⟩
    have := (preservesSmallColimits_iff.{w, u} G).1 h₁
    infer_instance
  · intro _
    have := IsCardinalAccessible.isLocallySmall (C := D.obj) (κ := κ)
    refine ⟨(preservesSmallColimits_iff.{w, u} G).2
      (preservesColimitsOfSize_of_preservesCardinalSmallColimits (κ := κ) G), fun x hx ↦ ?_⟩
    have hx' := congr($(h').app _ ⟨x, (mem_compactObjects_obj_zero_iff _).2 hx⟩)
    exact hx' ▸ (mem_compactObjects_obj_zero_iff _).1 (g.hom.app _ _).property

variable (κ C D) in
/-- Restriction to `κ`-compact objects, as a functor from the quasicategory of functors `C ⟶ D`
that preserve small colimits and `κ`-compact objects to the quasicategory of functors `C^κ ⟶ D^κ`
that preserve `κ`-small colimits. -/
noncomputable def restrictToCompact :
    (functorsOfProperty (preservesColimitsAndCompactObjects.{w} κ) C D : SSet) ⟶
      functorsOfProperty (preservesCardinalSmallColimits.{w} κ) (compactPart C κ)
        (compactPart D κ) :=
  Subcomplex.lift (liftToCompact
    ((functorsOfProperty (preservesColimitsAndCompactObjects.{w} κ) C D).ι ≫
      (pre (compactPartι C κ).hom).app _) fun F a ↦ by
        have hF := ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 F.property).2 a.val
          ((mem_compactObjects_obj_zero_iff _).1 a.property)
        rw [homEquiv'_symm_hom] at hF
        rw [NatTrans.comp_app_apply,
          ← (ihomObj₀Equiv _ _).symm_apply_apply (Subfunctor.ι _ |>.app _ F),
          pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
        exact hF) (by
    refine (range_le_functorsOfProperty_iff _ _).2 fun F ↦ ?_
    have hF := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 F.property
    have := (preservesSmallColimits_iff.{w, u} _).1 hF.1
    have : PreservesCardinalFilteredColimits ((homEquiv' C D).symm F.val).hom κ :=
      PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, u} _ κ
    exact (preservesColimitsAndCompactObjects_iff ((homEquiv' C D).symm F.val) _
      (homEquiv'_symm_comp_compactPartι (liftToCompact_map_ι _ _) F)).1 hF)

/-- The restriction to `κ`-compact objects is characterized by its composite with the inclusion of
the `κ`-compact objects of `D`. -/
@[reassoc]
lemma restrictToCompact_ι : restrictToCompact κ C D ≫ (functorsOfProperty _ _ _).ι ≫
    (ihom _).map (compactPartι D κ).hom =
      (functorsOfProperty _ C D).ι ≫ (pre (compactPartι C κ).hom).app _ := by
  rw [restrictToCompact, Subcomplex.lift_ι_assoc, liftToCompact_map_ι]

/-- **Gabriel–Ulmer duality on functors.** Restriction to `κ`-compact objects is a trivial fibration
from the quasicategory of functors `C ⟶ D` that preserve small colimits and `κ`-compact objects to
the quasicategory of functors `C^κ ⟶ D^κ` that preserve `κ`-small colimits. -/
theorem rlp_restrictToCompact :
    (monomorphisms SSet).rlp (restrictToCompact κ C D) := by
  have := IsCardinalAccessible.hasCardinalFilteredColimits (C := D.obj) (κ := κ)
  have hle : functorsOfProperty (preservesColimitsAndCompactObjects.{w} κ) C D ≤
      cardinalFilteredColimitFunctors C.obj D.obj κ := by
    rw [cardinalFilteredColimitFunctors_def, le_fullEnhancedSubcategory_iff]
    intro F hF
    have := (preservesSmallColimits_iff.{w, u} _).1
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 hF).1
    rw [← homEquiv'_symm_hom]
    exact PreservesColimitsOfSize.preservesCardinalFilteredColimits.{w, u} _ κ
  refine MorphismProperty.of_isPullback (P := (monomorphisms SSet).rlp)
    (f' := Subcomplex.homOfLE hle) (f := (functorsOfProperty _ _ _).ι ≫
      (ihom _).map (compactPartι D κ).hom) (g := restrictCompactObjects C.obj D.obj κ) ?_
    (IsCardinalAccessible.rlp_restrictCompactObjects _ _ _)
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift (s.fst ≫ Subcomplex.ι _) ?_)
    ?_ ?_ ?_⟩⟩
  · rw [restrictToCompact_ι, restrictCompactObjects_def]
    rfl
  · refine (range_le_functorsOfProperty_iff _ _).2 fun k ↦ ?_
    have hs : (s.snd ≫ (functorsOfProperty _ _ _).ι) ≫ (ihom _).map (compactPartι D κ).hom =
        (s.fst ≫ (cardinalFilteredColimitFunctors C.obj D.obj κ).ι) ≫
          (pre (compactPartι C κ).hom).app _ := by
      refine (Category.assoc _ _ _).trans (s.condition.symm.trans ?_)
      rw [Category.assoc]
      exact congrArg (s.fst ≫ ·) (restrictCompactObjects_def _ _ _)
    have : PreservesCardinalFilteredColimits ((homEquiv' C D).symm
        ((s.fst ≫ (cardinalFilteredColimitFunctors C.obj D.obj κ).ι).app _ k)).hom κ := by
      rw [homEquiv'_symm_hom, ← mem_cardinalFilteredColimitFunctors_iff, Equiv.symm_apply_apply]
      exact (s.fst.app _ k).property
    exact (preservesColimitsAndCompactObjects_iff _ _ (homEquiv'_symm_comp_compactPartι hs k)).2
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (s.snd.app _ k).property)
  · intro s
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
    exact Subcomplex.lift_ι _ _
  · intro s
    rw [← cancel_mono ((functorsOfProperty _ _ _).ι ≫ (ihom _).map (compactPartι D κ).hom),
      Category.assoc, restrictToCompact_ι, Subcomplex.lift_ι_assoc, Category.assoc]
    exact (congrArg (s.fst ≫ ·) (restrictCompactObjects_def _ _ _).symm).trans s.condition
  · intro s m h₁ _
    rw [← cancel_mono (Subcomplex.ι _), Subcomplex.lift_ι, ← h₁, Category.assoc]
    rfl

end Accessible

end SSet.QCat
