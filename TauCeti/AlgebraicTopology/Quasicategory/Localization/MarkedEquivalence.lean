/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Localization.Functorial
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# Maps which induce equivalences of localizations

Let `W` and `V` be sets of edges of simplicial sets `A` and `B`. A map `i : A ⟶ B` that sends `W`
into `V` is a *marked equivalence* if the localization of `B` at `V` is, by composition with `i`, a
localization of `A` at `W`. Equivalently, `i` induces a categorical equivalence of localizations.
These are the weak equivalences between marked simplicial sets.

Marked equivalences satisfy the two-out-of-three property, and those which are monomorphisms are
stable under cobase change.

## Main definitions

* `SSet.IsMarkedEquivalence i W V`: the map `i` is a marked equivalence from `(A, W)` to `(B, V)`.

## Main results

* `SSet.IsMarkedEquivalence.comp`, `SSet.IsMarkedEquivalence.of_comp_left`: two out of three.
* `SSet.IsMarkedEquivalence.of_isPushout`: stability under cobase change.

## References

* J. Lurie, *Higher Topos Theory*, §3.1.3.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {A B C D : SSet.{u}}

/-- A map `i : A ⟶ B` sending the set of edges `W` into `V` is a *marked equivalence* if the
composite of `i` with the localization of `B` at `V` is a localization of `A` at `W`. -/
structure IsMarkedEquivalence (i : A ⟶ B) (W : Set (A _⦋1⦌)) (V : Set (B _⦋1⦌)) : Prop where
  mem : ∀ w ∈ W, i.app _ w ∈ V
  isLocalization : IsLocalization (i ≫ localization.ι V) W

namespace IsMarkedEquivalence

variable {i : A ⟶ B} {W : Set (A _⦋1⦌)} {V : Set (B _⦋1⦌)} {U : Set (C _⦋1⦌)}

/-- A marked equivalence composes with every localization of its target to a localization. -/
lemma isLocalization_comp (hi : IsMarkedEquivalence i W V) {L : SSet.{u}} [Quasicategory L]
    {l : B ⟶ L} (hl : IsLocalization l V) : IsLocalization (i ≫ l) W := by
  obtain ⟨g, hg, rfl⟩ :=
    (localization.isLocalization_ι V).exists_isCategoricalEquivalence_comp_eq hl
  rw [← Category.assoc]
  exact (IsLocalization.comp_iff hg).2 hi.isLocalization

/-- A marked equivalence can be tested with any localization of its target. -/
lemma of_isLocalization (hi : ∀ w ∈ W, i.app _ w ∈ V) {L : SSet.{u}} [Quasicategory L]
    {l : B ⟶ L} (hl : IsLocalization l V) (h : IsLocalization (i ≫ l) W) :
    IsMarkedEquivalence i W V := by
  obtain ⟨g, hg, rfl⟩ :=
    (localization.isLocalization_ι V).exists_isCategoricalEquivalence_comp_eq hl
  rw [← Category.assoc] at h
  exact ⟨hi, (IsLocalization.comp_iff hg).1 h⟩

/-- Marked equivalences are invariant under isomorphisms which identify the marked edges. -/
lemma of_iso (hi : IsMarkedEquivalence i W V) {A' B' : SSet.{u}} {i' : A' ⟶ B'} (a : A' ≅ A)
    (b : B' ≅ B) (h : i' ≫ b.hom = a.hom ≫ i) :
    IsMarkedEquivalence i' (a.hom.app _ ⁻¹' W) (b.hom.app _ ⁻¹' V) := by
  refine of_isLocalization (fun w hw ↦ ?_) (l := b.hom ≫ localization.ι V)
    ((localization.isLocalization_ι V).of_iso_preimage b.symm (Iso.refl _) (by simp))
    (hi.isLocalization.of_iso_preimage a.symm (Iso.refl _) (by simp [reassoc_of% h]))
  have h' : b.hom.app _ (i'.app _ w) = i.app _ (a.hom.app _ w) := congr($(h).app _ w)
  rw [Set.mem_preimage, h']
  exact hi.mem _ hw

/-- A marked equivalence induces a categorical equivalence of localizations. -/
lemma isCategoricalEquivalence_map (hi : IsMarkedEquivalence i W V) :
    QCat.IsCategoricalEquivalence (X := ⟨A.localization W, inferInstance⟩)
      (Y := ⟨B.localization V, inferInstance⟩)
      (ObjectProperty.homMk (localization.map i hi.mem)) :=
  (localization.isCategoricalEquivalence_map_iff i hi.mem).2 hi.isLocalization

/-- Marked equivalences are stable under composition. -/
lemma comp (hi : IsMarkedEquivalence i W V) {j : B ⟶ C} (hj : IsMarkedEquivalence j V U) :
    IsMarkedEquivalence (i ≫ j) W U where
  mem w hw := by
    rw [NatTrans.comp_app_apply]
    exact hj.mem _ (hi.mem w hw)
  isLocalization := by
    rw [Category.assoc]
    exact hi.isLocalization_comp hj.isLocalization

/-- **Two out of three** for marked equivalences: if `i` and `i ≫ j` are marked equivalences and `j`
preserves the marked edges, then `j` is a marked equivalence. -/
lemma of_comp_left (hi : IsMarkedEquivalence i W V) {j : B ⟶ C}
    (hj : ∀ v ∈ V, j.app _ v ∈ U) (hij : IsMarkedEquivalence (i ≫ j) W U) :
    IsMarkedEquivalence j V U := by
  refine ⟨hj, (localization.isCategoricalEquivalence_map_iff j hj).1 ?_⟩
  refine hi.isCategoricalEquivalence_map.of_comp_left ?_
  have h := hij.isCategoricalEquivalence_map
  have h' : localization.map (i ≫ j) hij.mem =
      localization.map i hi.mem ≫ localization.map j hj := localization.map_comp i j hi.mem hj
  exact (congrArg (fun k ↦ QCat.IsCategoricalEquivalence (X := ⟨A.localization W, inferInstance⟩)
    (Y := ⟨C.localization U, inferInstance⟩) (ObjectProperty.homMk k)) h').mp h

/-- **Cobase change of marked equivalences.** If the monomorphism `t : A ⟶ B` is a marked
equivalence, then so is its pushout `b : C ⟶ D` along a map `l : A ⟶ C` which preserves the marked
edges, where the marked edges of `D` are the images of those of `B` and `C`. -/
theorem of_isPushout {t : A ⟶ B} [Mono t] {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (h : IsPushout t l r b) (ht : IsMarkedEquivalence t W V) (hl : ∀ w ∈ W, l.app _ w ∈ U) :
    IsMarkedEquivalence b U (r.app _ '' V ∪ b.app _ '' U) := by
  -- Replace the induced map of localizations of `A` and `B` by a monomorphism `j`.
  let F := factorizationData (monomorphisms SSet.{u}) modelCategoryQuillen.I.rlp
    (localization.map t ht.mem)
  have : Mono F.i := F.hi
  have hp : (monomorphisms SSet.{u}).rlp F.p :=
    (congrArg (fun P : MorphismProperty SSet.{u} ↦ P F.p) rlp_monomorphisms).mpr F.hp
  have hq := (rlp_monomorphisms_iff.1 hp).1
  have : Quasicategory F.Z := quasicategory_of_innerFibration F.p
  have hq' : QCat.IsCategoricalEquivalence (X := ⟨F.Z, inferInstance⟩)
      (Y := ⟨B.localization V, inferInstance⟩) (ObjectProperty.homMk F.p) :=
    .of_rlp_monomorphisms hp
  have sq : CommSq (localization.ι W ≫ F.i) t F.p (localization.ι V) :=
    ⟨by rw [Category.assoc, F.fac, localization.ι_map]⟩
  have := hp _ (monomorphisms.infer_property t)
  let f : B ⟶ F.Z := sq.lift
  have hf₁ : t ≫ f = localization.ι W ≫ F.i := sq.fac_left
  have hf₂ : f ≫ F.p = localization.ι V := sq.fac_right
  have hf : IsLocalization f V :=
    (IsLocalization.comp_iff hq').1 (hf₂ ▸ localization.isLocalization_ι V)
  have htf : IsLocalization (t ≫ f) W := by
    refine (IsLocalization.comp_iff hq').1 ?_
    rw [Category.assoc, hf₂]
    exact ht.isLocalization
  -- The localizations of `B` and `C` glue to one of `D`, and also to one of `C`.
  let l' := localization.map l hl
  let e : D ⟶ pushout F.i l' := h.desc (f ≫ pushout.inl _ _) (localization.ι U ≫ pushout.inr _ _)
    (by rw [reassoc_of% hf₁, pushout.condition, localization.ι_map_assoc])
  have he₁ : r ≫ e = f ≫ pushout.inl _ _ := h.inl_desc _ _ _
  have he₂ : b ≫ e = localization.ι U ≫ pushout.inr _ _ := h.inr_desc _ _ _
  have hY : IsPushout F.i l' (pushout.inl _ _) (pushout.inr _ _) := .of_hasPushout _ _
  have h₁ := IsLocalization.of_isPushout h hY hf₁ he₁ he₂ (localization.isLocalization_ι W) hf
    (localization.isLocalization_ι U)
  have hX : IsPushout (𝟙 A) l l (𝟙 C) := .of_horiz_isIso ⟨by simp⟩
  have h₂ := IsLocalization.of_isPushout hX hY (f := b ≫ e) (f₁ := t ≫ f)
    (by rw [Category.id_comp, hf₁]) (by rw [← reassoc_of% h.w, he₁, Category.assoc])
    (by rw [Category.id_comp, he₂]) (localization.isLocalization_ι W) htf
    (localization.isLocalization_ι U)
  have hU : l.app _ '' W ∪ (𝟙 C : C ⟶ C).app _ '' U = U := by
    rw [show (𝟙 C : C ⟶ C).app _ '' U = U from Set.image_id U, Set.union_eq_right]
    rintro _ ⟨w, hw, rfl⟩
    exact hl w hw
  rw [hU] at h₂
  have hk := innerAnodyneExtensions_innerFibrantReplacementι_app (pushout F.i l')
  refine of_isLocalization (fun u hu ↦ Or.inr ⟨u, hu, rfl⟩)
    (h₁.comp_innerAnodyneExtensions hk) ?_
  rw [← Category.assoc]
  exact h₂.comp_innerAnodyneExtensions hk

end IsMarkedEquivalence

end SSet
