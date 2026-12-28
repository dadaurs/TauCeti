/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Presentation

/-!
# Local equivalences of colimit sketches

A map `k : X ⟶ Y` between colimit sketches is a *local equivalence* if for every quasicategory `D`
with colimits of the given shapes, restriction along `k` is a trivial fibration from the continuous
functors `Y ⟶ D` to the continuous functors `X ⟶ D`. The main example is the map from a simplicial
set with distinguished cocones to the quasicategory that it presents.

## Main definitions

* `SSet.ColimitSketch.IsLocalEquivalence k`.

## Main results

* `SSet.IsColimitPresentation.isLocalEquivalence`: presentations are local equivalences.
* `SSet.ColimitSketch.IsLocalEquivalence.comp`: composition of local equivalences.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.6.
* J. Lurie, *Higher Algebra*, §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch

variable {ι : Type w'} {K : ι → SSet.{u}}

/-- A map `k` between sketches is a local equivalence if restriction along `k`, from continuous
functors `Y ⟶ D` to continuous functors `X ⟶ D`, is a trivial fibration for all quasicategories `D`
with colimits of the given shapes. We express families of functors parametrized by `T` as maps
`Y ⊗ T ⟶ D`, and record that restriction detects equivalences. -/
structure IsLocalEquivalence {X Y : ColimitSketch K} (k : X.carrier ⟶ Y.carrier) : Prop where
  isContinuous_comp {D : SSet.{u}} [D.Quasicategory] (hD : HasColimitsOfShapes K D)
    {f : Y.carrier ⟶ D} (hf : Y.IsContinuous f) : X.IsContinuous (k ≫ f)
  exists_extension {D : SSet.{u}} [D.Quasicategory] (hD : HasColimitsOfShapes K D)
    {S T : SSet.{u}} (j : S ⟶ T) [Mono j] (g : X.carrier ⊗ T ⟶ D) (h : Y.carrier ⊗ S ⟶ D)
    (w : _ ◁ j ≫ g = k ▷ S ≫ h)
    (hg : ∀ t : T _⦋0⦌, X.IsContinuous (lift (𝟙 _) (const t) ≫ g))
    (hh : ∀ s : S _⦋0⦌, Y.IsContinuous (lift (𝟙 _) (const s) ≫ h)) :
    ∃ l : Y.carrier ⊗ T ⟶ D, _ ◁ j ≫ l = h ∧ k ▷ T ≫ l = g ∧
      ∀ t : T _⦋0⦌, Y.IsContinuous (lift (𝟙 _) (const t) ≫ l)
  isEquivalence {D : SSet.{u}} [D.Quasicategory] (hD : HasColimitsOfShapes K D) {T : SSet.{u}}
    (g : Y.carrier ⊗ T ⟶ D) (hg : ∀ t : T _⦋0⦌, Y.IsContinuous (lift (𝟙 _) (const t) ≫ g))
    (e : T _⦋1⦌)
    (he : ∀ x : X.carrier _⦋0⦌,
      (Edge.mk' ((lift (const (k.app _ x)) (𝟙 T) ≫ g).app _ e)).IsEquivalence)
    (y : Y.carrier _⦋0⦌) : (Edge.mk' ((lift (const y) (𝟙 T) ≫ g).app _ e)).IsEquivalence

/-- A map that presents `Y` by the generators and relations given by the sketch `X` is a local
equivalence. -/
private theorem isLocalEquivalence_of_isColimitPresentation {X Y : ColimitSketch K}
    (hY : ∀ i φ, Y.rel i φ ↔ IsColimitCocone φ) {k : X.carrier ⟶ Y.carrier}
    (hk : IsColimitPresentation K X.rel k) : IsLocalEquivalence k where
  isContinuous_comp _ f hf i φ hφ := by
    rw [← Category.assoc]
    exact hf i _ ((hY _ _).2 (hk.isColimitCocone φ hφ))
  exists_extension hD S T j _ g h w hg hh := by
    obtain ⟨l, hl₁, hl₂, hl₃⟩ := hk.exists_extension hD j (curry g) (curry h) (by
        rw [← curry_natural_left, w, curry_pre_app]) (fun t i φ hφ ↦ by
          rw [ihomObj₀Equiv_app, uncurry_curry]
          exact hg t i φ hφ) (fun s i φ hφ ↦ by
          rw [ihomObj₀Equiv_app, uncurry_curry]
          exact hh s i φ ((hY _ _).2 hφ))
    refine ⟨uncurry l, ?_, ?_, fun t i φ hφ ↦ ?_⟩
    · rw [← uncurry_natural_left, hl₁, uncurry_curry]
    · rw [← uncurry_pre_app, hl₂, uncurry_curry]
    · rw [← ihomObj₀Equiv_app]
      exact hl₃ t i φ ((hY _ _).1 hφ)
  isEquivalence {D} _ hD T g hg e he y := by
    have hc (t : T _⦋0⦌) : PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ ((curry g).app _ t)) := by
      rw [ihomObj₀Equiv_app, uncurry_curry]
      exact fun i φ hφ ↦ hg t i φ ((hY _ _).2 hφ)
    have key (y : Y.carrier _⦋0⦌) : (evalAt y D).app _ ((curry g).app _ e) =
        (lift (const y) (𝟙 T) ≫ g).app _ e := by
      rw [← NatTrans.comp_app_apply, curry_evalAt]
    have h := (hk.isEquivalence_map_pre_iff hD (hc _) (hc _) ((Edge.mk' e).map (curry g))).1
      ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ by
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (he x)
        rw [Edge.map_edge, Edge.map_edge, ← NatTrans.comp_app_apply, pre_app_comp_evalAt,
          Edge.map_edge]
        exact (key _).symm)
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h.map (evalAt y D))
    rw [Edge.map_edge, Edge.map_edge]
    exact key y

/-- **Presentations are local equivalences.** -/
theorem _root_.SSet.IsColimitPresentation.isLocalEquivalence {X : ColimitSketch K} {B : SSet.{u}}
    {k : X.carrier ⟶ B} (hk : IsColimitPresentation K X.rel k) :
    IsLocalEquivalence (Y := ofSSet K B) k :=
  isLocalEquivalence_of_isColimitPresentation (Y := ofSSet K B) (fun _ _ ↦ Iff.rfl) hk

/-- An isomorphism that respects the distinguished cocones in both directions is a local
equivalence. -/
theorem IsLocalEquivalence.of_iso {X Y : ColimitSketch K} (e : X.carrier ≅ Y.carrier)
    (h : ∀ i φ, X.rel i φ → Y.rel i (φ ≫ e.hom)) (h' : ∀ i φ, Y.rel i φ → X.rel i (φ ≫ e.inv)) :
    IsLocalEquivalence e.hom where
  isContinuous_comp _ f hf i φ hφ := by
    rw [← Category.assoc]
    exact hf i _ (h i φ hφ)
  exists_extension _ S T j _ g u w hg _ := by
    refine ⟨e.inv ▷ T ≫ g, ?_, ?_, fun t i φ hφ ↦ ?_⟩
    · rw [whisker_exchange_assoc, w, inv_hom_whiskerRight_assoc]
    · rw [hom_inv_whiskerRight_assoc]
    · have := hg t i _ (h' i φ hφ)
      rw [lift_whiskerRight_assoc, Category.id_comp]
      rw [Category.assoc, comp_lift_assoc, comp_const, Category.comp_id] at this
      exact this
  isEquivalence _ T g _ e' he y := by
    have := he (e.inv.app _ y)
    rwa [← NatTrans.comp_app_apply, e.inv_hom_id] at this

/-- Local equivalences are closed under composition. -/
theorem IsLocalEquivalence.comp {X Y Z : ColimitSketch K} {k : X.carrier ⟶ Y.carrier}
    {l : Y.carrier ⟶ Z.carrier} (hk : IsLocalEquivalence k) (hl : IsLocalEquivalence l) :
    IsLocalEquivalence (k ≫ l) where
  isContinuous_comp hD f hf := by
    rw [Category.assoc]
    exact hk.isContinuous_comp hD (hl.isContinuous_comp hD hf)
  exists_extension hD S T j _ g h w hg hh := by
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := hk.exists_extension hD j g (l ▷ S ≫ h)
      (by rw [w, comp_whiskerRight, Category.assoc]) hg fun s ↦ by
        have := hl.isContinuous_comp hD (hh s)
        rw [comp_lift_assoc, comp_const, Category.comp_id] at this
        rw [lift_whiskerRight_assoc, Category.id_comp]
        exact this
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := hl.exists_extension hD j m h hm₁ hm₃ hh
    exact ⟨n, hn₁, by rw [comp_whiskerRight, Category.assoc, hn₂, hm₂], hn₃⟩
  isEquivalence hD T g hg e he y := by
    have key (x : Y.carrier _⦋0⦌) : lift (const x) (𝟙 T) ≫ l ▷ T ≫ g =
        lift (const (l.app _ x)) (𝟙 T) ≫ g := by
      rw [lift_whiskerRight_assoc, const_comp]
    refine hl.isEquivalence hD g hg e (fun x ↦ ?_) y
    have h := hk.isEquivalence hD (l ▷ T ≫ g) (fun t ↦ by
      have := hl.isContinuous_comp hD (hg t)
      rw [comp_lift_assoc, comp_const, Category.comp_id] at this
      rw [lift_whiskerRight_assoc, Category.id_comp]
      exact this) e (fun x ↦ by rw [key]; exact he x) x
    rwa [key] at h

end SSet.ColimitSketch

end
