/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Category.Ring.Pullback
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BalancedExtension
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.RingTheory.Patching.Projective

/-!
# Milnor patching of vector bundles on affine schemes

Let

```
  A ──π₁──▶ A₁
  │         │
  π₂        q₁
  ▼         ▼
  A₂ ──q₂─▶ Q
```

be a pullback square of commutative rings. This file translates Milnor's theorem on finitely
generated projective modules over `A` into finite locally free modules on spectra.

* Morphisms `M ⟶ N` of modules on `Spec A`, with `M` quasi-coherent and `N` finite locally free,
  are the pairs of morphisms between the pullbacks to `Spec A₁` and `Spec A₂` which agree on
  `Spec Q` (`AlgebraicGeometry.Scheme.Modules.existsUnique_pullback_map_eq_of_isPullback`).
* If `q₁` or `q₂` is surjective, finite locally free modules `M₁` on `Spec A₁` and `M₂` on
  `Spec A₂` with an isomorphism between their pullbacks to `Spec Q` come from a finite locally
  free module on `Spec A`
  (`AlgebraicGeometry.Scheme.Modules.exists_iso_pullback_specMap_of_isPullback`).

If `q₁` and `q₂` are surjective, then `Spec A` is the union of the closed subschemes `Spec A₁` and
`Spec A₂` along their intersection `Spec Q`, and the two results say that vector bundles on
`Spec A` are obtained by gluing vector bundles on the two closed subschemes along `Spec Q`.

The proofs pass to global sections. The global sections of a pullback are the extension of scalars
of the global sections (`CommRingCat.Hom.pullbackSectionsTopEquiv`), and the statements for modules
are `TauCeti.BalancedExtension.existsUnique_map_eq_and_map_eq` and
`TauCeti.projective_patchedModule`. The squares of pullbacks are compared on the pullbacks of
global sections, which determine a morphism out of a pullback.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), 553–585.
-/

public section

universe u

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry CommRingCat.Hom BalancedExtension

namespace AlgebraicGeometry.Scheme.Modules

variable {A A₁ A₂ Q : CommRingCat.{u}} {π₁ : A ⟶ A₁} {π₂ : A ⟶ A₂} {q₁ : A₁ ⟶ Q} {q₂ : A₂ ⟶ Q}

/-- Elements of a pullback of commutative rings are the compatible pairs. -/
private lemma existsUnique_of_isPullback (h : IsPullback π₁ π₂ q₁ q₂) (a₁ : A₁) (a₂ : A₂)
    (ha : q₁ a₁ = q₂ a₂) : ∃! a, π₁ a = a₁ ∧ π₂ a = a₂ := by
  have h' := h.map (CategoryTheory.forget CommRingCat)
  obtain ⟨a, ha₁, ha₂⟩ := Limits.Types.exists_of_isPullback h' a₁ a₂ ha
  exact ⟨a, ⟨ha₁, ha₂⟩, fun b hb ↦ Limits.Types.ext_of_isPullback h' (hb.1.trans ha₁.symm)
    (hb.2.trans ha₂.symm)⟩

/-- The map on global sections of a morphism of modules on a spectrum, as a linear map. -/
private noncomputable def appTopLinearMap {M N : (Spec A).Modules} (u : M ⟶ N) :
    Γ(M, ⊤) →ₗ[A] Γ(N, ⊤) :=
  (moduleSpecΓFunctor.map u).hom

@[simp]
private lemma appTopLinearMap_apply {M N : (Spec A).Modules} (u : M ⟶ N) (m : Γ(M, ⊤)) :
    appTopLinearMap u m = u.app ⊤ m :=
  (rfl)

/-! ### Morphisms -/

section Morphisms

variable (sq : CommSq (Spec.map q₁) (Spec.map q₂) (Spec.map π₁) (Spec.map π₂))
  (hc : q₁.hom.comp π₁.hom = q₂.hom.comp π₂.hom)

/-- The canonical isomorphism between the two iterated pullbacks of a quasi-coherent module to
`Spec Q` is, on global sections, the gluing isomorphism between the two iterated extensions of
scalars. -/
private lemma pullbackCompIsoOfCommSq_app_pullbackSectionsTopEquiv (N : (Spec A).Modules)
    [N.IsQuasicoherent] (x : BalancedExtension π₁.hom Γ(N, ⊤)) :
    ((pullbackCompIsoOfCommSq sq).hom.app N).app ⊤
        (pullbackSectionsTop q₁ _ (pullbackSectionsTopEquiv π₁ N x)) =
      pullbackSectionsTopEquiv q₂ _ (congr q₂.hom (pullbackSectionsTopEquiv π₂ N)
        (commSqEquiv hc Γ(N, ⊤) (tmul q₁.hom 1 x))) := by
  rw [← appTopLinearMap_apply]
  induction x using BalancedExtension.induction_on with
  | tmul s n =>
    simp [-pullbackCompIsoOfCommSq_hom_app,
      pullbackCompIsoOfCommSq_hom_app_pullbackSectionsTop sq N n]
  | add x y hx hy =>
    simp only [tmul_add, _root_.map_add, hx, hy]

/-- Morphisms `u₁` and `u₂` which agree over `Spec Q` induce, on the extensions of scalars of the
global sections, linear maps which are compatible with the gluing isomorphisms. -/
private lemma commSqEquiv_map_pullbackSectionsTopEquiv
    {M N : (Spec A).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (u₁ : (pullback (Spec.map π₁)).obj M ⟶ (pullback (Spec.map π₁)).obj N)
    (u₂ : (pullback (Spec.map π₂)).obj M ⟶ (pullback (Spec.map π₂)).obj N)
    (hu : (pullback (Spec.map q₁)).map u₁ ≫ (pullbackCompIsoOfCommSq sq).hom.app N =
      (pullbackCompIsoOfCommSq sq).hom.app M ≫ (pullback (Spec.map q₂)).map u₂) :
    (commSqEquiv hc Γ(N, ⊤)).toLinearMap ∘ₗ map q₁.hom ((pullbackSectionsTopEquiv π₁ N).symm ∘ₗ
        appTopLinearMap u₁ ∘ₗ (pullbackSectionsTopEquiv π₁ M).toLinearMap) =
      map q₂.hom ((pullbackSectionsTopEquiv π₂ N).symm ∘ₗ
        appTopLinearMap u₂ ∘ₗ (pullbackSectionsTopEquiv π₂ M).toLinearMap) ∘ₗ
          (commSqEquiv hc Γ(M, ⊤)).toLinearMap := by
  refine hom_ext₂ fun m ↦ ?_
  have h₁ := pullbackCompIsoOfCommSq_app_pullbackSectionsTopEquiv sq hc N
    ((pullbackSectionsTopEquiv π₁ N).symm (u₁.app ⊤ (pullbackSectionsTop π₁ M m)))
  have h₂ := congr(($hu).app ⊤ (pullbackSectionsTop q₁ _ (pullbackSectionsTop π₁ M m)))
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h₂
  rw [pullback_map_app_pullbackSectionsTop, pullbackCompIsoOfCommSq_hom_app_pullbackSectionsTop,
    pullback_map_app_pullbackSectionsTop] at h₂
  rw [LinearEquiv.apply_symm_apply, h₂] at h₁
  refine (congr q₂.hom (pullbackSectionsTopEquiv π₂ N)).injective
    ((pullbackSectionsTopEquiv q₂ _).injective ?_)
  simpa using h₁.symm

/-- **Morphisms to a vector bundle glue over a pullback square of rings.** Let `A = A₁ ×_Q A₂` be a
pullback square of commutative rings, `M` a quasi-coherent and `N` a finite locally free module on
`Spec A`. Morphisms `u₁` and `u₂` between the pullbacks of `M` and `N` to `Spec A₁` and to
`Spec A₂` which agree over `Spec Q` come from exactly one morphism `M ⟶ N`. No map is assumed to be
surjective. The hypothesis `sq` follows from `h`; it enters `hu` through the canonical isomorphisms
between the two iterated pullbacks to `Spec Q`. -/
theorem existsUnique_pullback_map_eq_of_isPullback (h : IsPullback π₁ π₂ q₁ q₂)
    {M N : (Spec A).Modules} [M.IsQuasicoherent]
    (hN : Scheme.Modules.isFiniteLocallyFree (Spec A) N)
    (u₁ : (pullback (Spec.map π₁)).obj M ⟶ (pullback (Spec.map π₁)).obj N)
    (u₂ : (pullback (Spec.map π₂)).obj M ⟶ (pullback (Spec.map π₂)).obj N)
    (hu : (pullback (Spec.map q₁)).map u₁ ≫ (pullbackCompIsoOfCommSq sq).hom.app N =
      (pullbackCompIsoOfCommSq sq).hom.app M ≫ (pullback (Spec.map q₂)).map u₂) :
    ∃! u : M ⟶ N, (pullback (Spec.map π₁)).map u = u₁ ∧ (pullback (Spec.map π₂)).map u = u₂ := by
  have := N.isQuasicoherent_of_isFiniteLocallyFree hN
  have hc : q₁.hom.comp π₁.hom = q₂.hom.comp π₂.hom := congr($(h.w).hom)
  obtain ⟨_, _⟩ : Module.Finite A Γ(N, ⊤) ∧ Module.Projective A Γ(N, ⊤) :=
    FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨N, hN⟩
  -- A morphism `u` pulls back to `u₁` when the map `g` on global sections extends to that of `u₁`.
  have key {B : CommRingCat.{u}} (π : A ⟶ B) (v : (pullback (Spec.map π)).obj M ⟶
      (pullback (Spec.map π)).obj N) (u : M ⟶ N) : (pullback (Spec.map π)).map u = v ↔
        map π.hom (appTopLinearMap u) = (pullbackSectionsTopEquiv π N).symm.toLinearMap ∘ₗ
          appTopLinearMap v ∘ₗ (pullbackSectionsTopEquiv π M).toLinearMap := by
    refine ⟨fun hv ↦ BalancedExtension.hom_ext fun m ↦ ?_,
      fun hv ↦ pullback_hom_ext_of_pullbackSectionsTop fun m ↦ ?_⟩
    · subst hv
      simp [pullback_map_app_pullbackSectionsTop]
    · have hm := congr(pullbackSectionsTopEquiv π N ($hv (tmul π.hom 1 m)))
      simpa [pullback_map_app_pullbackSectionsTop] using hm
  obtain ⟨g, ⟨hg₁, hg₂⟩, hg⟩ := existsUnique_map_eq_and_map_eq hc
    (fun a₁ a₂ ↦ existsUnique_of_isPullback h a₁ a₂) _ _
      (LinearMap.congr_fun (commSqEquiv_map_pullbackSectionsTopEquiv sq hc u₁ u₂ hu))
  obtain ⟨u, hu'⟩ := (moduleSpecΓFunctor_map_bijective M N).2
    (ModuleCat.ofHom (X := Γ(M, ⊤)) (Y := Γ(N, ⊤)) g)
  have hu' : appTopLinearMap u = g := congr($(hu').hom)
  subst hu'
  refine ⟨u, ⟨(key π₁ u₁ u).2 hg₁, (key π₂ u₂ u).2 hg₂⟩, fun v hv ↦ ?_⟩
  have := hg _ ⟨(key π₁ u₁ v).1 hv.1, (key π₂ u₂ v).1 hv.2⟩
  exact (moduleSpecΓFunctor_map_bijective M N).1 (ModuleCat.hom_ext this)

end Morphisms

/-! ### Patching of vector bundles -/

/-- Compatibility of a pair of morphisms with an isomorphism over `Spec Q` can be checked on the
pullbacks of global sections of a module on `Spec A`. -/
private lemma map_comp_eq_pullbackCompIsoOfCommSq_hom_app_comp_map
    (sq : CommSq (Spec.map q₁) (Spec.map q₂) (Spec.map π₁) (Spec.map π₂))
    {P : (Spec A).Modules} [P.IsQuasicoherent] {M₁ : (Spec A₁).Modules} {M₂ : (Spec A₂).Modules}
    {φ : (pullback (Spec.map q₁)).obj M₁ ⟶ (pullback (Spec.map q₂)).obj M₂}
    {e₁ : (pullback (Spec.map π₁)).obj P ⟶ M₁} {e₂ : (pullback (Spec.map π₂)).obj P ⟶ M₂}
    (h : ∀ s, φ.app ⊤ (pullbackSectionsTop q₁ _ (e₁.app ⊤ (pullbackSectionsTop π₁ P s))) =
      pullbackSectionsTop q₂ _ (e₂.app ⊤ (pullbackSectionsTop π₂ P s))) :
    (pullback (Spec.map q₁)).map e₁ ≫ φ =
      (pullbackCompIsoOfCommSq sq).hom.app P ≫ (pullback (Spec.map q₂)).map e₂ := by
  rw [← cancel_epi ((pullbackComp (Spec.map q₁) (Spec.map π₁)).inv.app P)]
  refine pullback_hom_ext_of_pullbackSectionsLE_top fun s ↦ ?_
  have hc := Scheme.Hom.pullbackSectionsLE_comp (Spec.map π₁) P ⊤ (Spec.map q₁) ⊤
    (Spec.map π₁).preimage_top.ge (Spec.map q₁).preimage_top.ge s
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hc]
  simp only [← pullbackSectionsTop_apply]
  rw [pullbackCompIsoOfCommSq_hom_app_pullbackSectionsTop, pullback_map_app_pullbackSectionsTop,
    pullback_map_app_pullbackSectionsTop, h]

/-- If a semilinear map `t` from an `A`-module `N` to the global sections of a quasi-coherent
module `M` on `Spec A₁` exhibits the latter as the extension of scalars of `N`, then it comes from
an isomorphism between the pullback of the module associated to `N` and `M`. -/
private lemma exists_iso_pullback_tilde_of_bijective_lift (N : ModuleCat.{u} A)
    (M : (Spec A₁).Modules) [M.IsQuasicoherent] (t : N →ₛₗ[π₁.hom] Γ(M, ⊤))
    (ht : Function.Bijective (BalancedExtension.lift t)) :
    ∃ e : (pullback (Spec.map π₁)).obj (tilde N) ≅ M,
      ∀ n, e.hom.app ⊤ (pullbackSectionsTop π₁ (tilde N) (tilde.toOpen N ⊤ n)) = t n := by
  let v : N ≃ₗ[A] Γ(tilde N, ⊤) := (tilde.toTildeΓNatIso.app N).toLinearEquiv
  have hτ : Function.Bijective (BalancedExtension.lift (t.comp v.symm.toLinearMap)) := by
    have h : BalancedExtension.lift (t.comp v.symm.toLinearMap) =
        BalancedExtension.lift t ∘ₗ (BalancedExtension.congr π₁.hom v.symm).toLinearMap :=
      BalancedExtension.hom_ext fun p ↦ by simp
    rw [h]
    exact ht.comp (LinearEquiv.bijective _)
  obtain ⟨e, he⟩ := exists_iso_pullback_of_bijective_lift π₁ (tilde N) M _ hτ
  exact ⟨e, fun n ↦ (he _).trans (congrArg t (v.symm_apply_apply n))⟩

/-- **Milnor patching of vector bundles.** Let `A = A₁ ×_Q A₂` be a pullback square of commutative
rings in which `q₁ : A₁ ⟶ Q` or `q₂ : A₂ ⟶ Q` is surjective. For finite locally free modules `M₁`
on `Spec A₁` and `M₂` on `Spec A₂` and an isomorphism `φ` between their pullbacks to `Spec Q`,
there is a finite locally free module on `Spec A` whose pullbacks are isomorphic to `M₁` and `M₂`,
compatibly with `φ`. The hypothesis `sq` follows from `h`; it occurs in the conclusion through the
canonical isomorphism between the two iterated pullbacks to `Spec Q`. -/
theorem exists_iso_pullback_specMap_of_isPullback (h : IsPullback π₁ π₂ q₁ q₂)
    (sq : CommSq (Spec.map q₁) (Spec.map q₂) (Spec.map π₁) (Spec.map π₂))
    (hq : Function.Surjective q₁ ∨ Function.Surjective q₂)
    {M₁ : (Spec A₁).Modules} {M₂ : (Spec A₂).Modules}
    (hM₁ : Scheme.Modules.isFiniteLocallyFree (Spec A₁) M₁)
    (hM₂ : Scheme.Modules.isFiniteLocallyFree (Spec A₂) M₂)
    (φ : (pullback (Spec.map q₁)).obj M₁ ≅ (pullback (Spec.map q₂)).obj M₂) :
    ∃ (P : (Spec A).Modules) (_ : Scheme.Modules.isFiniteLocallyFree (Spec A) P)
      (e₁ : (pullback (Spec.map π₁)).obj P ≅ M₁) (e₂ : (pullback (Spec.map π₂)).obj P ≅ M₂),
      (pullback (Spec.map q₁)).map e₁.hom ≫ φ.hom =
        (pullbackCompIsoOfCommSq sq).hom.app P ≫ (pullback (Spec.map q₂)).map e₂.hom := by
  have := M₁.isQuasicoherent_of_isFiniteLocallyFree hM₁
  have := M₂.isQuasicoherent_of_isFiniteLocallyFree hM₂
  have hc : q₁.hom.comp π₁.hom = q₂.hom.comp π₂.hom := congr($(h.w).hom)
  have hD := existsUnique_of_isPullback h
  obtain ⟨_, _⟩ : Module.Finite A₁ Γ(M₁, ⊤) ∧ Module.Projective A₁ Γ(M₁, ⊤) :=
    FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨M₁, hM₁⟩
  obtain ⟨_, _⟩ : Module.Finite A₂ Γ(M₂, ⊤) ∧ Module.Projective A₂ Γ(M₂, ⊤) :=
    FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ ⟨M₂, hM₂⟩
  -- The isomorphism `φ` on global sections, between the two extensions of scalars to `Q`.
  let Φ : Γ((pullback (Spec.map q₁)).obj M₁, ⊤) ≃ₗ[Q] Γ((pullback (Spec.map q₂)).obj M₂, ⊤) :=
    (moduleSpecΓFunctor.mapIso φ).toLinearEquiv
  let α : BalancedExtension q₁.hom Γ(M₁, ⊤) ≃ₗ[Q] BalancedExtension q₂.hom Γ(M₂, ⊤) :=
    pullbackSectionsTopEquiv q₁ M₁ ≪≫ₗ Φ ≪≫ₗ (pullbackSectionsTopEquiv q₂ M₂).symm
  let N := PatchedModule hc α.toLinearMap
  have : Module.Finite A N := finite_patchedModule hc α hD hq
  have : Module.Projective A N := projective_patchedModule hc α hD hq
  have h₁ : BalancedExtension.lift (PatchedModule.fstHom hc α.toLinearMap) =
      PatchedModule.compareFst hc α.toLinearMap := BalancedExtension.hom_ext fun p ↦ by simp
  have h₂ : BalancedExtension.lift (PatchedModule.sndHom hc α.toLinearMap) =
      PatchedModule.compareSnd hc α.toLinearMap := BalancedExtension.hom_ext fun p ↦ by simp
  obtain ⟨e₁, he₁⟩ := exists_iso_pullback_tilde_of_bijective_lift (ModuleCat.of A N) M₁
    (PatchedModule.fstHom hc α.toLinearMap) (h₁ ▸ PatchedModule.bijective_compareFst hc α hD hq)
  obtain ⟨e₂, he₂⟩ := exists_iso_pullback_tilde_of_bijective_lift (ModuleCat.of A N) M₂
    (PatchedModule.sndHom hc α.toLinearMap) (h₂ ▸ PatchedModule.bijective_compareSnd hc α hD hq)
  refine ⟨tilde (ModuleCat.of A N), (isFiniteLocallyFree_tilde_iff _).2 ⟨‹_›, ‹_›⟩, e₁, e₂, ?_⟩
  refine map_comp_eq_pullbackCompIsoOfCommSq_hom_app_comp_map sq fun s ↦ ?_
  obtain ⟨n, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.toOpen (ModuleCat.of A N) ⊤)).2 s
  have hn : (pullbackSectionsTopEquiv q₂ M₂).symm
      (Φ (pullbackSectionsTopEquiv q₁ M₁ (tmul q₁.hom 1 n.fst))) = tmul q₂.hom 1 n.snd :=
    n.apply_one_tmul_fst
  have hn' : Φ (pullbackSectionsTop q₁ M₁ n.fst) = pullbackSectionsTop q₂ M₂ n.snd := by
    simpa using (LinearEquiv.symm_apply_eq _).1 hn
  exact (congrArg (Φ ∘ pullbackSectionsTop q₁ M₁) ((he₁ n).trans (PatchedModule.fstHom_apply n))
    ).trans (hn'.trans (congrArg (pullbackSectionsTop q₂ M₂)
      ((he₂ n).trans (PatchedModule.sndHom_apply n)).symm))

end AlgebraicGeometry.Scheme.Modules
