/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection
public import TauCeti.AlgebraicGeometry.Morphisms.VSurjective
public import TauCeti.RingTheory.Perfect.ColimitFlat

/-!
# The perfection of flat morphisms and of v-surjective families

Let `p` be a prime. We show that the perfection `f^perf : X^perf ⟶ Y^perf` of a flat morphism
`f : X ⟶ Y` of schemes over `𝔽_p` is flat, and that a family `f i : X i ⟶ Y` of morphisms of
schemes over `𝔽_p` is v-surjective exactly when the family of perfections is.

Flatness is not a formal consequence of the factorization of `f^perf` as a universal
homeomorphism followed by a base change of `f`, because universal homeomorphisms need not be flat.
Instead, we compute `f^perf` on the charts of the perfections: for affine opens `V` of `X` and `U`
of `Y` with `V ≤ f ⁻¹ᵁ U`, it is the spectrum of the map of colimit perfections induced by
`Γ(Y, U) ⟶ Γ(X, V)`. That ring map is flat by `TauCeti.ColimitPerfection.map_flat`, and the charts
over such `V` cover the perfection of `X`.

For v-surjective families the factorization does suffice: v-surjective families are stable under
base change, and universal homeomorphisms are v-surjective, being universally closed and
surjective.

## Main results

* `AlgebraicGeometry.Scheme.Hom.perfectionCover_f_perfection`: on the charts of the perfections
  over affine opens `V ≤ f ⁻¹ᵁ U`, the perfection of `f` is the spectrum of the map of colimit
  perfections on sections.
* `AlgebraicGeometry.Scheme.Hom.flat_perfection`: the perfection of a flat morphism is flat.
* `AlgebraicGeometry.isVSurjective_perfection_iff`: the perfections of a family of morphisms form
  a v-surjective family exactly when the family is v-surjective.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 and Lemma 3.4 (xii).
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]
  (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

/-- On the charts of the perfections over affine opens `V` of `X` and `U` of `Y` with
`V ≤ f ⁻¹ᵁ U`, the perfection of `f` is the spectrum of the map of colimit perfections induced by
`Γ(Y, U) ⟶ Γ(X, V)`. When `V = f ⁻¹ᵁ U` the square is cartesian, see
`AlgebraicGeometry.Scheme.Hom.isPullback_perfection_app`. -/
@[reassoc]
theorem perfectionCover_f_perfection (U : Y.AffineZariskiSite) (V : X.AffineZariskiSite)
    (e : V.val ≤ f ⁻¹ᵁ U.val) :
    (X.perfectionCover p hX).f V ≫ f.perfection p hX hY =
      Spec.map (CommRingCat.ofHom (ColimitPerfection.map (natCast_app_eq_zero hY U.val)
        (natCast_app_eq_zero hX V.val) (f.appLE U.val V.val e).hom)) ≫
        (Y.perfectionCover p hY).f U := by
  let φ := CommRingCat.ofHom (ColimitPerfection.map
    (natCast_app_eq_zero hY U.val) (natCast_app_eq_zero hX V.val) (f.appLE U.val V.val e).hom)
  refine @Scheme.perfection_hom_ext Y p _ hY _
    (isPerfect_Spec_colimitPerfection (natCast_app_eq_zero hX V.val)) _ _ ?_
  have happ : Spec.map (f.appLE U.val V.val e) ≫ U.property.fromSpec = V.property.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property e
  have hmap : (Y.toPerfectionPresheaf p hY).app (op U.val) ≫ φ =
      f.appLE U.val V.val e ≫ (X.toPerfectionPresheaf p hX).app (op V.val) := by
    apply CommRingCat.hom_ext
    simp only [toPerfectionPresheaf_app]
    exact ColimitPerfection.map_comp_of _ (f.appLE U.val V.val e).hom
  have hspec : Spec.map ((X.toPerfectionPresheaf p hX).app (op V.val)) ≫
      V.property.fromSpec ≫ f =
      Spec.map φ ≫ Spec.map ((Y.toPerfectionPresheaf p hY).app (op U.val)) ≫
        U.property.fromSpec := by
    rw [← happ, ← Spec.map_comp_assoc]
    exact (congrArg (fun ψ ↦ Spec.map ψ ≫ U.property.fromSpec) hmap.symm).trans
      (Spec.map_comp_assoc _ _ _)
  -- Apply the chart equations directly, since rewriting can abstract the cover's index type.
  have hleft := (Category.assoc _ _ _).trans
    (congrArg ((X.perfectionCover p hX).f V ≫ ·) (f.perfection_fromPerfection p hX hY))
  have hright := (Category.assoc _ _ _).trans
    (congrArg (Spec.map φ ≫ ·) (Y.perfectionCover_f_fromPerfection p hY U))
  exact hleft.trans ((X.perfectionCover_f_fromPerfection_assoc p hX V f).trans
    (hspec.trans hright.symm))

/-- The charts of the perfection of `X` over the affine opens `V` of `X` that `f` maps into an
affine open of `Y` cover the perfection of `X`. -/
theorem iSup_opensRange_perfectionCover_f_eq_top :
    ⨆ V : {V : X.AffineZariskiSite // ∃ U : Y.AffineZariskiSite, V.val ≤ f ⁻¹ᵁ U.val},
      ((X.perfectionCover p hX).f V.val).opensRange = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f (X.fromPerfection p hX x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show X.fromPerfection p hX x ∈ f ⁻¹ᵁ U from hxU) (f ⁻¹ᵁ U).isOpen
  refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, ?_⟩
  rw [← X.fromPerfection_preimage p hX ⟨V, hV⟩]
  exact hxV

/-- **The perfection of a flat morphism is flat** (Bhatt–Scholze 2017, Lemma 3.4 (xii)). On the
charts of the perfections it is the spectrum of the colimit perfection of a flat ring map. -/
instance flat_perfection [Flat f] : Flat (f.perfection p hX hY) := by
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) _
    (f.iSup_opensRange_perfectionCover_f_eq_top p hX) fun ⟨V, U, e⟩ ↦ ?_
  have hφ : Flat (Spec.map (CommRingCat.ofHom (ColimitPerfection.map
      (natCast_app_eq_zero hY U.val) (natCast_app_eq_zero hX V.val)
      (f.appLE U.val V.val e).hom))) :=
    Flat.SpecMap_iff.2 (ColimitPerfection.map_flat _
      (HasRingHomProperty.appLE @Flat f ‹Flat f› ⟨U.val, U.property⟩ ⟨V.val, V.property⟩ e))
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc,
    f.perfectionCover_f_perfection p hX hY U V e]
  have hU : Flat ((Y.perfectionCover p hY).f U) :=
    have := Y.isOpenImmersion_perfectionCover_f p hY U
    inferInstance
  exact MorphismProperty.comp_mem @Flat _ _ inferInstance (MorphismProperty.comp_mem _ _ _ hφ hU)

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

variable {ι : Type*} {Y : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ Y} (p : ℕ)
  [Fact p.Prime] (hX : ∀ i, (p : Γ(X i, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)

namespace IsVSurjective

/-- **The perfections of a v-surjective family form a v-surjective family.** A valuation ring
over the perfection of `Y` lifts to the base change `X i ×[Y] Y^perf` of a member of the family,
and then to `(X i)^perf`, which is universally homeomorphic to that base change. -/
protected theorem perfection (hf : IsVSurjective f) :
    IsVSurjective fun i ↦ (f i).perfection p (hX i) hY := by
  rw [isVSurjective_iff] at hf ⊢
  intro V _ _ _ g
  obtain ⟨i, W₁, _, _, _, e₁, h₁, he₁, _, hh₁⟩ := hf V (g ≫ Y.fromPerfection p hY)
  have hc : IsVSurjective fun _ : Unit ↦ (f i).perfectionToPullback p (hX i) hY :=
    .of_universallyClosed (fun _ ↦ inferInstance)
      fun y ↦ ⟨(), ((f i).perfectionToPullback p (hX i) hY).surjective y⟩
  rw [isVSurjective_iff] at hc
  obtain ⟨-, W₂, i₁, i₂, i₃, e₂, h₂, he₂, _, hh₂⟩ := hc W₁
    (pullback.lift h₁ (Spec.map (CommRingCat.ofHom e₁) ≫ g) (by rw [hh₁, Category.assoc]))
  refine ⟨i, W₂, i₁, i₂, i₃, e₂.comp e₁, h₂, he₂.comp he₁, inferInstance, ?_⟩
  rw [← (f i).perfectionToPullback_snd p (hX i) hY, ← Category.assoc, hh₂, Category.assoc,
    pullback.lift_snd, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

/-- If the perfections of a family of morphisms form a v-surjective family, then the family is
v-surjective: the structure morphism of the perfection of `Y` is a universal homeomorphism, hence
v-surjective. -/
theorem of_perfection (hf : IsVSurjective fun i ↦ (f i).perfection p (hX i) hY) :
    IsVSurjective f := by
  have hc : IsVSurjective fun _ : Unit ↦ Y.fromPerfection p hY :=
    .of_universallyClosed (fun _ ↦ inferInstance)
      fun y ↦ ⟨(), (Y.fromPerfection p hY).surjective y⟩
  rw [isVSurjective_iff] at hf hc ⊢
  intro V _ _ _ g
  obtain ⟨-, W₁, _, _, _, e₁, h₁, he₁, _, hh₁⟩ := hc V g
  obtain ⟨i, W₂, i₁, i₂, i₃, e₂, h₂, he₂, _, hh₂⟩ := hf W₁ h₁
  refine ⟨i, W₂, i₁, i₂, i₃, e₂.comp e₁, h₂ ≫ (X i).fromPerfection p (hX i), he₂.comp he₁,
    inferInstance, ?_⟩
  rw [Category.assoc, ← (f i).perfection_fromPerfection p (hX i) hY, ← Category.assoc, hh₂,
    Category.assoc, hh₁, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end IsVSurjective

/-- **The perfections of a family of morphisms of schemes over `𝔽_p` form a v-surjective family
exactly when the family is v-surjective.** -/
@[simp]
theorem isVSurjective_perfection_iff :
    IsVSurjective (fun i ↦ (f i).perfection p (hX i) hY) ↔ IsVSurjective f :=
  ⟨.of_perfection p hX hY, .perfection p hX hY⟩

end AlgebraicGeometry
