/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Currying
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Pi
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Universal

/-!
# Maps of sketches which induce equivalences on continuous functors

Let `k : X ⟶ Y` be a map of simplicial sets with distinguished cocones and let `D` be a
quasicategory with colimits. We say that `k` is a *restriction equivalence* for `D` if restriction
along `k` is an equivalence from the continuous functors `Y ⟶ D` to the continuous functors
`X ⟶ D`. For instance, a universal map is a restriction equivalence for all `D` in a class of
quasicategories.

We show that finite products of restriction equivalences are restriction equivalences. More
precisely, let `Q` be a class of quasicategories with colimits which contains with `D` also the
quasicategories of continuous functors `X j ⟶ D`. If `k j : X j ⟶ Y j` are restriction equivalences
for all `D` in `Q`, then so is their product: functors which are continuous in each variable extend
along the product, by extending one variable at a time.

## Main definitions

* `SSet.ColimitSketch.IsRestrictionEquivalence X Y k D`.

## Main results

* `SSet.ColimitSketch.IsRestrictionEquivalence.prodLeft`,
  `SSet.ColimitSketch.IsRestrictionEquivalence.prodRight`: products with a fixed sketch.
* `SSet.ColimitSketch.IsRestrictionEquivalence.pi`: finite products.

## References

* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch

open QCat

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- A map `k` of simplicial sets with distinguished cocones is a restriction equivalence for `D` if
restriction along `k` is a categorical equivalence on continuous functors to `D`. -/
@[expose]
def IsRestrictionEquivalence (X Y : ColimitSketch K) (k : X.carrier ⟶ Y.carrier) (D : SSet.{u})
    [D.Quasicategory] : Prop :=
  ∃ hk : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (k ≫ f),
    IsCategoricalEquivalence (X := ⟨Y.functors D, inferInstance⟩)
      (Y := ⟨X.functors D, inferInstance⟩) (ObjectProperty.homMk (restrictFunctors k hk))

/-- Universal maps are restriction equivalences. -/
lemma IsUniversal.isRestrictionEquivalence {X : ColimitSketch K} {P : ObjectProperty QCat.{u}}
    {B : SSet.{u}} {m : X.carrier ⟶ B} (hm : IsUniversal P m) {D : QCat.{u}} (hD : P D) :
    IsRestrictionEquivalence X (ofSSet K B) m D.obj :=
  ⟨fun _ ↦ hm.isContinuous.comp, hm.isCategoricalEquivalence D hD⟩

/-- Local equivalences are restriction equivalences. -/
lemma IsLocalEquivalence.isRestrictionEquivalence {X Y : ColimitSketch K}
    {k : X.carrier ⟶ Y.carrier} (hk : IsLocalEquivalence k) {D : SSet.{u}} [D.Quasicategory]
    (hD : HasColimitsOfShapes K D) : IsRestrictionEquivalence X Y k D :=
  ⟨fun _ ↦ hk.isContinuous_comp hD, .of_rlp_monomorphisms (hk.rlp_restrict hD)⟩

namespace IsRestrictionEquivalence

variable {X Y Z : ColimitSketch K} {D : SSet.{u}} [D.Quasicategory]

/-- Restriction equivalences compose. -/
lemma comp {k : X.carrier ⟶ Y.carrier} {l : Y.carrier ⟶ Z.carrier}
    (hk : IsRestrictionEquivalence X Y k D) (hl : IsRestrictionEquivalence Y Z l D) :
    IsRestrictionEquivalence X Z (k ≫ l) D := by
  obtain ⟨hk, hk'⟩ := hk
  obtain ⟨hl, hl'⟩ := hl
  have h (f : Z.carrier ⟶ D) (hf : Z.IsContinuous f) : X.IsContinuous ((k ≫ l) ≫ f) := by
    rw [Category.assoc]
    exact hk _ (hl f hf)
  exact ⟨h, (congrArg IsCategoricalEquivalence (ObjectProperty.hom_ext _
    (restrictFunctors_comp hk hl rfl h))).mp (hl'.comp hk')⟩

/-- **Products with a fixed sketch on the left.** If `k` is a restriction equivalence for the
quasicategory of continuous functors `Z ⟶ D`, then `Z ⊗ k` is a restriction equivalence for `D`. -/
theorem prodLeft (Z : ColimitSketch K) (hD : HasColimitsOfShapes K D) {k : X.carrier ⟶ Y.carrier}
    (hk : IsRestrictionEquivalence X Y k (Z.functors D)) :
    IsRestrictionEquivalence (Z.prod X) (Z.prod Y) (Z.carrier ◁ k) D := by
  obtain ⟨hk, hk'⟩ := hk
  have h (f : (Z.prod Y).carrier ⟶ D) (hf : (Z.prod Y).IsContinuous f) :
      (Z.prod X).IsContinuous ((Z.carrier ◁ k) ≫ f) := isContinuous_whiskerLeft_comp Z hD hk hf
  exact ⟨h, (IsCategoricalEquivalence.iff_of_comm_iso
    (X := ⟨(Z.prod Y).functors D, inferInstance⟩) (Y := ⟨(Z.prod X).functors D, inferInstance⟩)
    (X' := ⟨Y.functors (Z.functors D : SSet), inferInstance⟩)
    (Y' := ⟨X.functors (Z.functors D : SSet), inferInstance⟩) (f' := ObjectProperty.homMk _)
    (curryIso Z Y hD) (curryIso Z X hD)
    (restrictFunctors_whiskerLeft_curryIso_hom Z hD h hk)).2 hk'⟩

private lemma isCategoricalEquivalence_homMk_hom {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] (e : A ≅ B) :
    IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk e.hom) :=
  .of_isIso (ObjectProperty.isoMk (P := Quasicategory) (X := (⟨A, inferInstance⟩ : QCat.{u}))
    (Y := (⟨B, inferInstance⟩ : QCat.{u})) e).hom

/-- Exchanging the factors of a product of sketches is a local equivalence. -/
lemma _root_.SSet.ColimitSketch.isLocalEquivalence_braiding (X Z : ColimitSketch K) : IsLocalEquivalence (X := X.prod Z)
    (Y := Z.prod X) (β_ X.carrier Z.carrier).hom := by
  refine .of_iso (X := X.prod Z) (Y := Z.prod X) (β_ X.carrier Z.carrier) ?_ ?_
  · rintro i φ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [.inr ⟨h₂, h₁⟩, .inl ⟨h₂, h₁⟩]
  · rintro i φ (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    exacts [.inr ⟨h₂, h₁⟩, .inl ⟨h₂, h₁⟩]

/-- **Products with a fixed sketch on the right.** -/
theorem prodRight (Z : ColimitSketch K) (hD : HasColimitsOfShapes K D) {k : X.carrier ⟶ Y.carrier}
    (hk : IsRestrictionEquivalence X Y k (Z.functors D)) :
    IsRestrictionEquivalence (X.prod Z) (Y.prod Z) (k ▷ Z.carrier) D :=
  (((isLocalEquivalence_braiding X Z).isRestrictionEquivalence hD).comp (hk.prodLeft Z hD)).comp
    ((isLocalEquivalence_braiding Z Y).isRestrictionEquivalence hD)

/-- **Finite products of restriction equivalences.** Let `Q` be a class of quasicategories with
colimits, which is invariant under categorical equivalences and closed under continuous functors
from the sketches `X j`. If the maps `k j` are restriction equivalences for all members of `Q`, then
so is their product. -/
theorem pi {Q : ObjectProperty QCat.{u}}
    (hQ : ∀ ⦃D D' : QCat.{u}⦄ (f : D ⟶ D'), IsCategoricalEquivalence f → (Q D ↔ Q D'))
    (hQ' : ∀ D, Q D → HasColimitsOfShapes K D.obj) {J : Type} [Finite J] {X Y : J → ColimitSketch K}
    {k : ∀ j, (X j).carrier ⟶ (Y j).carrier}
    (hX : ∀ j (D : QCat.{u}), Q D → Q ⟨(X j).functors D.obj, inferInstance⟩)
    (hk : ∀ j (D : QCat.{u}), Q D → IsRestrictionEquivalence (X j) (Y j) (k j) D.obj)
    {D : QCat.{u}} (hD : Q D) : Q ⟨(ColimitSketch.pi X).functors D.obj, inferInstance⟩ ∧
      IsRestrictionEquivalence (.pi X) (.pi Y) (piObj.map k) D.obj := by
  revert X Y k D
  refine Finite.induction_empty_option (P := fun J ↦ ∀ {X Y : J → ColimitSketch K}
    {k : ∀ j, (X j).carrier ⟶ (Y j).carrier},
    (∀ j (D : QCat.{u}), Q D → Q ⟨(X j).functors D.obj, inferInstance⟩) →
    (∀ j (D : QCat.{u}), Q D → IsRestrictionEquivalence (X j) (Y j) (k j) D.obj) →
    ∀ {D : QCat.{u}}, Q D → Q ⟨(ColimitSketch.pi X).functors D.obj, inferInstance⟩ ∧
      IsRestrictionEquivalence (.pi X) (.pi Y) (piObj.map k) D.obj) ?_ ?_ ?_ J
  · intro J' J e ih X Y k hX hk D hD
    obtain ⟨h₁, h₂⟩ := ih (X := fun j ↦ X (e j)) (Y := fun j ↦ Y (e j)) (fun j ↦ hX (e j))
      (fun j ↦ hk (e j)) hD
    have h₃ := (isLocalEquivalence_reindex e X).1.isRestrictionEquivalence (hQ' D hD)
    refine ⟨(hQ _ h₃.choose_spec).1 h₁, ?_⟩
    refine (congrArg (IsRestrictionEquivalence (.pi X) (.pi Y) · D.obj) ?_).mpr
      ((h₃.comp h₂).comp
        ((isLocalEquivalence_reindex e Y).2.isRestrictionEquivalence (hQ' D hD)))
    refine piObj.hom_ext fun j ↦ ?_
    obtain ⟨j, rfl⟩ := e.surjective j
    exact (congrArg ((piObj.reindexIso e fun j ↦ (X j).carrier).hom ≫ piObj.map (fun j ↦ k (e j)) ≫
      ·) (piObj.reindexIso_inv_proj e (fun j ↦ (Y j).carrier) j)).symm
  · intro X Y k _ _ D hD
    refine ⟨?_, IsLocalEquivalence.isRestrictionEquivalence (.of_iso (X := .pi X) (Y := .pi Y)
      ⟨piObj.map k, piObj.lift fun j ↦ j.elim, piObj.hom_ext fun j ↦ j.elim,
        piObj.hom_ext fun j ↦ j.elim⟩ ?_ ?_) (hQ' D hD)⟩
    · have h : (ColimitSketch.pi X).functors D.obj = ⊤ := by
        refine top_le_iff.1 fun n x _ ↦ (mem_fullEnhancedSubcategory_obj_iff _ _).2 ?_
        rintro v _ _ ⟨j, _⟩
        exact j.elim
      let x : (ColimitSketch.pi X).carrier _⦋0⦌ := fun j ↦ j.elim
      have hX : Limits.IsTerminal (ColimitSketch.pi X).carrier :=
        .ofUniqueHom (fun _ ↦ piObj.lift fun j ↦ j.elim) fun _ _ ↦ piObj.hom_ext fun j ↦ j.elim
      have := isIso_evalAt_of_isTerminal hX x D.obj
      exact (hQ (D := ⟨(ColimitSketch.pi X).functors D.obj, inferInstance⟩) _
        (isCategoricalEquivalence_homMk_hom (Subcomplex.eqToIso h ≪≫ Subcomplex.topIso _ ≪≫
          asIso (evalAt x D.obj)))).2 hD
    · rintro _ _ ⟨j, _⟩
      exact j.elim
    · rintro _ _ ⟨j, _⟩
      exact j.elim
  · intro J _ ih X Y k hX hk D hD
    have hD' := hQ' D hD
    have h₁ := (isLocalEquivalence_option X).1.isRestrictionEquivalence hD'
    obtain ⟨h₂, h₃⟩ := ih (X := fun j ↦ X (some j)) (Y := fun j ↦ Y (some j))
      (k := fun j ↦ k (some j)) (fun j ↦ hX (some j)) (fun j ↦ hk (some j))
        (D := ⟨(X none).functors D.obj, inferInstance⟩) (hX none D hD)
    obtain ⟨h₄, h₅⟩ := ih (X := fun j ↦ X (some j)) (Y := fun j ↦ Y (some j))
      (k := fun j ↦ k (some j)) (fun j ↦ hX (some j)) (fun j ↦ hk (some j)) hD
    have h₆ := hk none ⟨(ColimitSketch.pi fun j ↦ Y (some j)).functors D.obj, inferInstance⟩
      ((hQ _ h₅.choose_spec).2 h₄)
    refine ⟨(hQ _ h₁.choose_spec).1 ?_, ?_⟩
    · exact (hQ (D := ⟨((X none).prod (.pi fun j ↦ X (some j))).functors D.obj, inferInstance⟩)
        (D' := ⟨(ColimitSketch.pi fun j ↦ X (some j)).functors
          ((X none).functors D.obj : SSet), inferInstance⟩)
        (ObjectProperty.homMk (curryIso _ _ hD').hom)
        (isCategoricalEquivalence_homMk_hom (curryIso _ _ hD'))).2 h₂
    · refine (congrArg (IsRestrictionEquivalence (.pi X) (.pi Y) · D.obj) ?_).mpr
        (((h₁.comp (h₃.prodLeft (X none) hD')).comp (h₆.prodRight _ hD')).comp
          ((isLocalEquivalence_option Y).2.isRestrictionEquivalence hD'))
      exact piObj.hom_ext fun j ↦ by cases j <;> rfl

end IsRestrictionEquivalence

end SSet.ColimitSketch
