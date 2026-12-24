/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyFinitelyPresented.Model

/-!
# Stability of perfectly finitely presented morphisms

Perfectly finitely presented morphisms of perfect schemes over `𝔽_p`, and their local version, are
stable under composition and under base change, and if `f ≫ g` and `g` are locally perfectly
finitely presented, then so is `f`. For a composite `X ⟶ Y ⟶ Z` the scheme `Z` need not be perfect,
and base change holds along every morphism `Y' ⟶ Y` if `p` vanishes on the source of `f : X ⟶ Y`.

For composition and cancellation, the statements are local, and for quasi-compact quasi-separated
schemes they follow from the characterization of these morphisms by the property that they commute
with cofiltered limits of perfect schemes. A model of a composite `X ⟶ Y ⟶ Z` is not directly
available from models of `X ⟶ Y` and `Y ⟶ Z`, since the first one lives over the perfect scheme `Y`
and not over a model of `Y`. For base change, the base change of a model is a model.

## Main results

* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.comp`,
  `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_comp`,
  `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_isPullback`: composition, cancellation and
  base change; similarly in the namespace `AlgebraicGeometry.PerfectlyFinitelyPresented`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Proposition 3.11.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.LocallyPerfectlyFinitelyPresented

variable {p : ℕ} [Fact p.Prime] {X Y Z : Scheme.{u}}

/-- The composition for a quasi-compact quasi-separated source and target, by the characterization
through limits. -/
private theorem comp_of_qcqs [X.IsPerfect p] (hY : (p : Γ(Y, ⊤)) = 0) [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Z] [QuasiSeparatedSpace Z] (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyPerfectlyFinitelyPresented p f] [LocallyPerfectlyFinitelyPresented p g] :
    LocallyPerfectlyFinitelyPresented p (f ≫ g) := by
  refine of_forall_exists_π_app_comp_eq fun I _ _ D _ _ _ _ c hc t a ha ↦ ?_
  obtain ⟨i, u, hu, hug⟩ := exists_π_app_comp_eq hc t (f := g) (a := a ≫ f)
    (by simpa using ha) hY
  have {k l : Over i} (h : k ⟶ l) : IsAffineHom ((Over.forget i ⋙ D).map h) :=
    inferInstanceAs (IsAffineHom (D.map h.left))
  have (k : Over i) : CompactSpace ((Over.forget i ⋙ D).obj k) :=
    inferInstanceAs (CompactSpace (D.obj k.left))
  have (k : Over i) : QuasiSeparatedSpace ((Over.forget i ⋙ D).obj k) :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj k.left))
  have (k : Over i) : Scheme.IsPerfect ((Over.forget i ⋙ D).obj k) p :=
    inferInstanceAs (Scheme.IsPerfect (D.obj k.left) p)
  let t' : Over.forget i ⋙ D ⟶ (Functor.const (Over i)).obj Y :=
    { app k := D.map k.hom ≫ u
      naturality k l h := by simp [← Functor.map_comp_assoc] }
  obtain ⟨k, v, hv, hvf⟩ := exists_π_app_comp_eq (p := p)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i) c).symm hc) t' (f := f) (a := a)
    (fun k ↦ by simp [t', hu]) Scheme.IsPerfect.natCast_eq_zero
  exact ⟨k.left, v, hv, by rw [reassoc_of% hvf]; simp [t', hug]⟩

/-- **Locally perfectly finitely presented morphisms `X ⟶ Y` and `Y ⟶ Z` with `X` and `Y` perfect
have a locally perfectly finitely presented composite.** The scheme `Z` need not be perfect. -/
instance comp [X.IsPerfect p] [Y.IsPerfect p] (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyPerfectlyFinitelyPresented p f] [LocallyPerfectlyFinitelyPresented p g] :
    LocallyPerfectlyFinitelyPresented p (f ≫ g) := by
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.IsPerfect.natCast_eq_zero
  have hY : (p : Γ(Y, ⊤)) = 0 := Scheme.IsPerfect.natCast_eq_zero
  refine of_forall_exists_resLE hX _ fun x ↦ ?_
  obtain ⟨U, V, hU, hV, hxV, hVU⟩ := (f ≫ g).exists_isAffineOpen_le_preimage x
  have : IsAffine U := hU
  have : IsAffine V := hV
  refine ⟨U, V, hVU, hxV, ?_⟩
  have := resLE hX f (U := g ⁻¹ᵁ U) hVU
  have := resLE hY g (U := U) (V := g ⁻¹ᵁ U) le_rfl
  rw [← Scheme.Hom.resLE_comp_resLE f hVU g le_rfl]
  exact comp_of_qcqs (Scheme.natCast_eq_zero_of_hom (g ⁻¹ᵁ U).ι hY) _ _

/-- The cancellation for a quasi-compact quasi-separated source and middle term, by the
characterization through limits. -/
private theorem of_comp_of_qcqs [X.IsPerfect p] (hY : (p : Γ(Y, ⊤)) = 0) [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyPerfectlyFinitelyPresented p (f ≫ g)] [LocallyPerfectlyFinitelyPresented p g] :
    LocallyPerfectlyFinitelyPresented p f := by
  refine of_forall_exists_π_app_comp_eq fun I _ _ D _ _ _ _ c hc t a ha ↦ ?_
  let t' : D ⟶ (Functor.const I).obj Z := t ≫ (Functor.const I).map g
  obtain ⟨i, u, hu, hug⟩ := exists_π_app_comp_eq (p := p) hc t' (f := f ≫ g) (a := a)
    (fun i ↦ by simp [t', reassoc_of% ha i]) Scheme.IsPerfect.natCast_eq_zero
  obtain ⟨j, h, e⟩ := exists_map_comp_eq hc hY t' g (u ≫ f) (t.app i)
    (by simpa using hug) (by simp [t']) (by rw [reassoc_of% hu, ha i])
  exact ⟨j, D.map h ≫ u, by simpa using hu, by rw [Category.assoc, e, t.naturality]; simp⟩

/-- **Cancellation.** Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms with `X` perfect and `Y` over
`𝔽_p`. If `f ≫ g` and `g` are locally perfectly finitely presented, then so is `f`. In particular
every `Z`-morphism between perfect schemes that are locally perfectly finitely presented over `Z` is
locally perfectly finitely presented. -/
theorem of_comp [X.IsPerfect p] (hY : (p : Γ(Y, ⊤)) = 0) (f : X ⟶ Y) (g : Y ⟶ Z)
    [LocallyPerfectlyFinitelyPresented p (f ≫ g)] [LocallyPerfectlyFinitelyPresented p g] :
    LocallyPerfectlyFinitelyPresented p f := by
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.IsPerfect.natCast_eq_zero
  refine of_forall_exists_resLE hX _ fun x ↦ ?_
  obtain ⟨U, V, hU, hV, hxV, hVU⟩ := f.exists_isAffineOpen_le_preimage x
  have : IsAffine U := hU
  have : IsAffine V := hV
  refine ⟨U, V, hVU, hxV, ?_⟩
  have := comp_of_isOpenImmersion (f := g) hY U.ι
  have : LocallyPerfectlyFinitelyPresented p (f.resLE U V hVU ≫ U.ι ≫ g) := by
    rw [Scheme.Hom.resLE_comp_ι_assoc]
    exact comp_of_isOpenImmersion hX V.ι
  exact of_comp_of_qcqs (Scheme.natCast_eq_zero_of_hom U.ι hY) _ (U.ι ≫ g)

/-- **Locally perfectly finitely presented morphisms are stable under base change**, if `p` vanishes
on the source: the base change of a model is a model. If `X`, `Y` and `Y'` are perfect, the fibre
product `X'` formed in schemes is perfect as well. -/
theorem of_isPullback (hX : (p : Γ(X, ⊤)) = 0) {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (h : IsPullback g' f' f g) [LocallyPerfectlyFinitelyPresented p f] :
    LocallyPerfectlyFinitelyPresented p f' := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨V, hxV, -, X₀, f₀, π, _, _, hπ⟩ := exists_model (f := f) hX (Opens.mem_top (g' x))
  -- Over `V` the base change of `f` has the model `X₀ ×_Y Y'`.
  have h₁ : IsPullback (g' ∣_ V) ((g' ⁻¹ᵁ V).ι ≫ f') (V.ι ≫ f) g :=
    (isPullback_morphismRestrict g' V).flip.paste_horiz h.flip |>.flip
  have h₂ := IsPullback.of_hasPullback f₀ g
  let π' : (g' ⁻¹ᵁ V).toScheme ⟶ pullback f₀ g :=
    h₂.lift (g' ∣_ V ≫ π) ((g' ⁻¹ᵁ V).ι ≫ f') (by rw [Category.assoc, hπ, h₁.w])
  have hπ' : π' ≫ pullback.snd f₀ g = (g' ⁻¹ᵁ V).ι ≫ f' := h₂.lift_snd _ _ _
  have h₃ : IsPullback (g' ∣_ V) π' π (pullback.fst f₀ g) :=
    .of_bot (by rw [hπ', hπ]; exact h₁) (h₂.lift_fst _ _ _).symm h₂
  have : IsUniversalHomeomorphism π' :=
    MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism) h₃ ‹_›
  exact exists_appLE_of_model (Scheme.natCast_eq_zero_of_hom g' hX) (g' ⁻¹ᵁ V).ι π'
    (pullback.snd f₀ g) hπ' ⟨x, hxV⟩

/-- The base change of a locally perfectly finitely presented morphism from a perfect scheme is
locally perfectly finitely presented. -/
instance pullback_snd [X.IsPerfect p] (f : X ⟶ Y) (g : Z ⟶ Y)
    [LocallyPerfectlyFinitelyPresented p f] :
    LocallyPerfectlyFinitelyPresented p (pullback.snd f g) :=
  of_isPullback Scheme.IsPerfect.natCast_eq_zero (.of_hasPullback f g)

/-- The base change of a locally perfectly finitely presented morphism from a perfect scheme is
locally perfectly finitely presented. -/
instance pullback_fst [Z.IsPerfect p] (f : X ⟶ Y) (g : Z ⟶ Y)
    [LocallyPerfectlyFinitelyPresented p g] :
    LocallyPerfectlyFinitelyPresented p (pullback.fst f g) :=
  of_isPullback Scheme.IsPerfect.natCast_eq_zero (.flip (.of_hasPullback f g))

end AlgebraicGeometry.LocallyPerfectlyFinitelyPresented

namespace AlgebraicGeometry.PerfectlyFinitelyPresented

variable {p : ℕ} [Fact p.Prime] {X Y Z : Scheme.{u}}

/-- Perfectly finitely presented morphisms `X ⟶ Y` and `Y ⟶ Z` with `X` and `Y` perfect have a
perfectly finitely presented composite. The scheme `Z` need not be perfect. -/
instance comp [X.IsPerfect p] [Y.IsPerfect p] (f : X ⟶ Y) (g : Y ⟶ Z)
    [PerfectlyFinitelyPresented p f] [PerfectlyFinitelyPresented p g] :
    PerfectlyFinitelyPresented p (f ≫ g) where

/-- Perfectly finitely presented morphisms are stable under base change, if `p` vanishes on the
source. -/
theorem of_isPullback (hX : (p : Γ(X, ⊤)) = 0) {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (h : IsPullback g' f' f g)
    [PerfectlyFinitelyPresented p f] : PerfectlyFinitelyPresented p f' where
  toLocallyPerfectlyFinitelyPresented := .of_isPullback hX h
  toQuasiCompact := MorphismProperty.of_isPullback (P := @QuasiCompact) h inferInstance
  toQuasiSeparated := MorphismProperty.of_isPullback (P := @QuasiSeparated) h inferInstance

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms with `X` perfect and `Y` over `𝔽_p`. If `f ≫ g` is
perfectly finitely presented and `g` is quasi-separated and locally perfectly finitely presented,
then `f` is perfectly finitely presented. -/
theorem of_comp [X.IsPerfect p] (hY : (p : Γ(Y, ⊤)) = 0) (f : X ⟶ Y) (g : Y ⟶ Z)
    [PerfectlyFinitelyPresented p (f ≫ g)] [LocallyPerfectlyFinitelyPresented p g]
    [QuasiSeparated g] : PerfectlyFinitelyPresented p f where
  toLocallyPerfectlyFinitelyPresented := .of_comp hY f g
  toQuasiCompact := .of_comp f g
  toQuasiSeparated := .of_comp f g

/-- The base change of a perfectly finitely presented morphism from a perfect scheme is perfectly
finitely presented. -/
instance pullback_snd [X.IsPerfect p] (f : X ⟶ Y) (g : Z ⟶ Y) [PerfectlyFinitelyPresented p f] :
    PerfectlyFinitelyPresented p (pullback.snd f g) :=
  of_isPullback Scheme.IsPerfect.natCast_eq_zero (.of_hasPullback f g)

/-- The base change of a perfectly finitely presented morphism from a perfect scheme is perfectly
finitely presented. -/
instance pullback_fst [Z.IsPerfect p] (f : X ⟶ Y) (g : Z ⟶ Y) [PerfectlyFinitelyPresented p g] :
    PerfectlyFinitelyPresented p (pullback.fst f g) :=
  of_isPullback Scheme.IsPerfect.natCast_eq_zero (.flip (.of_hasPullback f g))

end AlgebraicGeometry.PerfectlyFinitelyPresented
