/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Product
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Postcomposition
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Currying continuous functors of two variables

Let `Z` and `X` be simplicial sets with distinguished cocones, and let `D` be a quasicategory with
colimits of the given shapes. The isomorphism `Fun(Z ⊗ X, D) ≅ Fun(X, Fun(Z, D))` restricts to an
isomorphism from the functors which are continuous in each variable to the continuous functors from
`X` to the quasicategory of continuous functors `Z ⟶ D`.

## Main definitions

* `SSet.ColimitSketch.curryIso`: the isomorphism.

## Main results

* `SSet.ColimitSketch.restrictFunctors_whiskerLeft_curryIso_hom`: it is natural in `X`.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}} (Z X : ColimitSketch K) (D : SSet.{u}) [D.Quasicategory]

/-- The inclusion of the continuous functors from `X` to continuous functors on `Z` in all functors
from `X` to functors on `Z`. -/
abbrev curriedι : (X.functors (Z.functors D : SSet) : SSet) ⟶
    (ihom X.carrier).obj ((ihom Z.carrier).obj D) :=
  (X.functors (Z.functors D : SSet)).ι ≫ (ihom X.carrier).map (Z.functors D).ι

variable {Z X D} in
omit [D.Quasicategory] in
/-- A functor of two variables is continuous in each variable if and only if its curried form has
continuous values and is continuous in the second variable at each vertex. -/
private lemma isContinuous_prod_iff_curry (g : Z.carrier ⊗ X.carrier ⟶ D) :
    (Z.prod X).IsContinuous g ↔
      (∀ x, Z.IsContinuous (ihomObj₀Equiv Z.carrier D ((curry g).app _ x))) ∧
        ∀ z, X.IsContinuous (curry g ≫ evalAt z D) := by
  refine (isContinuous_prod_iff _).trans (and_congr (forall_congr' fun x ↦ ?_)
    (forall_congr' fun z ↦ ?_))
  · rw [ihomObj₀Equiv_app, uncurry_curry]
  · rw [curry_evalAt]

variable {D} (hD : HasColimitsOfShapes K D)
include hD

variable {Z X} in
private lemma isContinuous_iff_evalAt (f : X.carrier ⟶ (Z.functors D : SSet)) :
    X.IsContinuous f ↔ ∀ z, X.IsContinuous (f ≫ (Z.functors D).ι ≫ evalAt z D) := by
  refine ⟨fun h z i φ hφ ↦ ?_, fun h i φ hφ ↦ (isColimitCocone_iff_forall_evalAt hD _).2 fun z ↦ ?_⟩
  · rw [← Category.assoc]
    exact (isColimitCocone_iff_forall_evalAt hD _).1 (h i φ hφ) z
  · rw [Category.assoc]
    exact h z i φ hφ

private lemma exists_curry : ∃ G : ((Z.prod X).functors D : SSet) ⟶
    X.functors (Z.functors D : SSet),
      G ≫ curriedι Z X D = Subcomplex.ι _ ≫ (ihomCurryIso Z.carrier X.carrier D).hom := by
  have h (v : ((Z.prod X).functors D : SSet) _⦋0⦌) :=
    (isContinuous_prod_iff_curry _).1 (isContinuous_functors v)
  have hv (v : ((Z.prod X).functors D : SSet) _⦋0⦌) :
      ihomObj₀Equiv _ _ (((Subcomplex.ι _ ≫ (ihomCurryIso Z.carrier X.carrier D).hom).app _ v)) =
        curry (ihomObj₀Equiv _ _ v.val) := ihomObj₀Equiv_ihomCurry_app Z.carrier v.val
  obtain ⟨m, hm⟩ := exists_lift_ihom_fullEnhancedSubcategory
    (P := fun F ↦ Z.IsContinuous (ihomObj₀Equiv Z.carrier D F))
    (((Z.prod X).functors D).ι ≫ (ihomCurryIso Z.carrier X.carrier D).hom) fun v x ↦
      (congrArg (fun q : X.carrier ⟶ (ihom Z.carrier).obj D ↦ Z.IsContinuous
        (ihomObj₀Equiv Z.carrier D (q.app _ x))) (hv v)).mpr ((h v).1 x)
  refine ⟨Subcomplex.lift m ((range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ ?_), ?_⟩
  · refine (isContinuous_iff_evalAt hD _).2 fun z ↦ ?_
    have : ihomObj₀Equiv _ _ (m.app _ v) ≫ (Z.functors D).ι =
        curry (ihomObj₀Equiv _ _ v.val) := by
      refine (ihomObj₀Equiv_ihom_map_app _ _ _).symm.trans (.trans ?_ (hv v))
      exact congrArg (ihomObj₀Equiv _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app hm _) v)
    rw [reassoc_of% this]
    exact (h v).2 z
  · rw [Subcomplex.lift_ι_assoc]
    exact hm

private lemma exists_uncurry : ∃ G : (X.functors (Z.functors D : SSet) : SSet) ⟶
    (Z.prod X).functors D,
      G ≫ Subcomplex.ι _ = curriedι Z X D ≫ (ihomCurryIso Z.carrier X.carrier D).inv := by
  refine ⟨Subcomplex.lift _ ((range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ ?_),
    Subcomplex.lift_ι _ _⟩
  have h : curry (ihomObj₀Equiv (Z.carrier ⊗ X.carrier) D
      ((curriedι Z X D ≫ (ihomCurryIso Z.carrier X.carrier D).inv).app _ v)) =
      ihomObj₀Equiv X.carrier _ v.val ≫ (Z.functors D).ι := by
    rw [← ihomObj₀Equiv_ihom_map_app, ← ihomObj₀Equiv_ihomCurry_app, ← ihomCurryIso_hom,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rfl
  refine (isContinuous_prod_iff_curry _).2 ⟨fun x ↦ ?_, fun z ↦ ?_⟩
  · refine (congrArg (fun q : X.carrier ⟶ (ihom Z.carrier).obj D ↦ Z.IsContinuous
      (ihomObj₀Equiv Z.carrier D (q.app _ x))) h).mpr ?_
    exact isContinuous_functors ((ihomObj₀Equiv X.carrier _ v.val).app _ x)
  · refine (congrArg (fun q : X.carrier ⟶ (ihom Z.carrier).obj D ↦ X.IsContinuous
      (q ≫ evalAt z D)) h).mpr ?_
    rw [Category.assoc]
    exact (isContinuous_iff_evalAt hD _).1 (isContinuous_functors v) z

omit [D.Quasicategory] hD in
private lemma comp_eq_id {X Y E F : SSet.{u}} {i : X ⟶ E} (_ : Mono i) {j : Y ⟶ F} {e : E ⟶ F}
    {e' : F ⟶ E} (he : e ≫ e' = 𝟙 E) {f : X ⟶ Y} {g : Y ⟶ X} (hf : f ≫ j = i ≫ e)
    (hg : g ≫ i = j ≫ e') : f ≫ g = 𝟙 X := by
  rw [← cancel_mono i, Category.assoc, hg, reassoc_of% hf, he, Category.comp_id, Category.id_comp]

omit [D.Quasicategory] hD in
private lemma mono_curriedι : Mono (curriedι Z X D) := by
  have := Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction X.carrier)
  infer_instance

/-- **Currying.** The functors `Z ⊗ X ⟶ D` which are continuous in each variable are the continuous
functors from `X` to the quasicategory of continuous functors `Z ⟶ D`. -/
noncomputable def curryIso :
    ((Z.prod X).functors D : SSet) ≅ X.functors (Z.functors D : SSet) where
  hom := (exists_curry Z X hD).choose
  inv := (exists_uncurry Z X hD).choose
  hom_inv_id := comp_eq_id (i := ((Z.prod X).functors D).ι) inferInstance
    (ihomCurryIso Z.carrier X.carrier D).hom_inv_id
    (exists_curry Z X hD).choose_spec (exists_uncurry Z X hD).choose_spec
  inv_hom_id := comp_eq_id (mono_curriedι Z X) (ihomCurryIso Z.carrier X.carrier D).inv_hom_id
    (exists_uncurry Z X hD).choose_spec (exists_curry Z X hD).choose_spec

@[reassoc]
lemma curryIso_hom_curriedι : (curryIso Z X hD).hom ≫ curriedι Z X D =
    Subcomplex.ι _ ≫ (ihomCurryIso Z.carrier X.carrier D).hom :=
  (exists_curry Z X hD).choose_spec

variable {X} {Y : ColimitSketch K}

private lemma curryIso_hom_restrictFunctors_curriedι {k : X.carrier ⟶ Y.carrier}
    (h : ∀ f : Y.carrier ⟶ Z.functors D, Y.IsContinuous f → X.IsContinuous (k ≫ f)) :
    (curryIso Z Y hD).hom ≫ restrictFunctors k h ≫ curriedι Z X D =
      ((Z.prod Y).functors D).ι ≫ (pre (Z.carrier ◁ k)).app D ≫
        (ihomCurryIso Z.carrier X.carrier D).hom := by
  rw [← Category.assoc (restrictFunctors k h), restrictFunctors_ι]
  refine .trans ?_ (congrArg (_ ≫ ·) (pre_whiskerLeft_app_comp_ihomCurryIso_hom D k)).symm
  rw [Category.assoc, ← NatTrans.naturality, reassoc_of% curryIso_hom_curriedι Z Y hD]
  rfl

omit [D.Quasicategory] hD in
private lemma comp_inv_comp_eq {A A' B B' E G : SSet.{u}} {a : A ⟶ B} {r : B ⟶ B'} (e : A' ≅ B')
    {j : A' ⟶ E} (c : E ≅ G) {t : B' ⟶ G} {q : A ⟶ E} (h : e.hom ≫ t = j ≫ c.hom)
    (h' : a ≫ r ≫ t = q ≫ c.hom) : (a ≫ r ≫ e.inv) ≫ j = q := by
  rw [← cancel_mono c.hom, Category.assoc, ← h, ← h']
  simp

omit [D.Quasicategory] hD in
private lemma ihomObj₀Equiv_app_val {A B : SSet.{u}} {l : A ⟶ B}
    {S : ((ihom B).obj D).Subcomplex} {T : ((ihom A).obj D).Subcomplex} {φ : (S : SSet) ⟶ T}
    (hφ : φ ≫ T.ι = S.ι ≫ (pre l).app D) (v : (S : SSet) _⦋0⦌) {f : B ⟶ D}
    (hv : v.val = (ihomObj₀Equiv B D).symm f) : ihomObj₀Equiv A D (φ.app _ v).val = l ≫ f := by
  have h : (φ ≫ T.ι).app _ v = ((pre l).app D).app _ v.val := by
    rw [hφ]
    rfl
  refine (congrArg (ihomObj₀Equiv A D) h).trans ?_
  rw [hv, pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]

/-- If restriction along `k` preserves continuous functors with values in continuous functors on
`Z`, then restriction along `Z ◁ k` preserves functors which are continuous in each variable. -/
lemma isContinuous_whiskerLeft_comp {k : X.carrier ⟶ Y.carrier}
    (h : ∀ f : Y.carrier ⟶ Z.functors D, Y.IsContinuous f → X.IsContinuous (k ≫ f))
    {f : Z.carrier ⊗ Y.carrier ⟶ D} (hf : (Z.prod Y).IsContinuous f) :
    (Z.prod X).IsContinuous ((Z.carrier ◁ k) ≫ f) := by
  obtain ⟨v, hv⟩ := exists_functors_vertex (X := Z.prod Y) f hf
  obtain ⟨φ, hφ⟩ : ∃ φ : ((Z.prod Y).functors D : SSet) ⟶ (Z.prod X).functors D,
      φ ≫ ((Z.prod X).functors D).ι =
        ((Z.prod Y).functors D).ι ≫ (pre (Z.carrier ◁ k)).app D :=
    ⟨_, comp_inv_comp_eq (curryIso Z X hD) (ihomCurryIso Z.carrier X.carrier D)
      (curryIso_hom_curriedι Z X hD) ((curryIso_hom_restrictFunctors_curriedι Z hD h).trans
        (Category.assoc _ _ _).symm)⟩
  exact (congrArg (Z.prod X).IsContinuous (ihomObj₀Equiv_app_val hφ v hv)).mp
    (isContinuous_functors (φ.app _ v))

/-- **Naturality of currying.** Under currying, restriction along `Z ◁ k` corresponds to restriction
along `k`. -/
lemma restrictFunctors_whiskerLeft_curryIso_hom {k : X.carrier ⟶ Y.carrier}
    (h : ∀ f : (Z.prod Y).carrier ⟶ D, (Z.prod Y).IsContinuous f →
      (Z.prod X).IsContinuous ((Z.carrier ◁ k) ≫ f))
    (h' : ∀ f : Y.carrier ⟶ Z.functors D, Y.IsContinuous f → X.IsContinuous (k ≫ f)) :
    restrictFunctors (X := Z.prod X) (Y := Z.prod Y) (Z.carrier ◁ k) h ≫ (curryIso Z X hD).hom =
      (curryIso Z Y hD).hom ≫ restrictFunctors k h' := by
  have := mono_curriedι Z X (D := D)
  rw [← cancel_mono (curriedι Z X D), Category.assoc, curryIso_hom_curriedι, Category.assoc,
    curryIso_hom_restrictFunctors_curriedι]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (restrictFunctors_ι _ _)).trans
    (Category.assoc _ _ _))

end SSet.ColimitSketch
