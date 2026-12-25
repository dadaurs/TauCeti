/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Limit
public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Root
import TauCeti.Algebra.Category.Grp.FilteredColimits
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Hom

/-!
# Sections of line bundles on the perfection

Let `X` be a quasi-compact quasi-separated scheme over `𝔽_p`, with structure morphism
`π : X^perf ⟶ X` of its perfection, and `L` a line bundle on `X`. This file shows that the global
sections of `π^* L` are the colimit of the groups `Γ(X, L^{⊗ p ^ n})` along the maps `s ↦ s ^ p`.

On a perfect scheme every section of `M^{⊗ p ^ n}`, for a line bundle `M`, has a unique `p ^ n`-th
root. The map `Γ(X, L^{⊗ p ^ n}) → Γ(X^perf, π^* L)` sends `s` to the `p ^ n`-th root of `π^* s`.
Every section `t` of `π^* L` arises in this way, so `t ^ (p ^ n)` is the pullback of a section of
`L^{⊗ p ^ n}` for some `n`, and two sections of `L^{⊗ p ^ n}` have the same image exactly when some
of their `p ^ m`-th powers agree.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.sectionsToPerfection`: the homomorphism
  `Γ(X, L^{⊗ p ^ n}) → Γ(X^perf, π^* L)`, `s ↦ (π^* s) ^ (1 / p ^ n)`.
* `AlgebraicGeometry.Scheme.Modules.sectionsTower`: the sequence of the groups `Γ(X, L^{⊗ p ^ n})`
  with transition maps `s ↦ s ^ p`.
* `AlgebraicGeometry.Scheme.Modules.isColimitSectionsTowerCocone`: its colimit is
  `Γ(X^perf, π^* L)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.bijective_tensorPowSection_of_isPerfect`: on a perfect scheme,
  the map `s ↦ s ^ (p ^ n)` on the sections of a line bundle over an open subset is bijective.
* `AlgebraicGeometry.Scheme.Modules.exists_sectionsToPerfection_eq`: every global section of
  `π^* L` comes from some `L^{⊗ p ^ n}`.
* `AlgebraicGeometry.Scheme.Modules.sectionsToPerfection_eq_iff` and
  `AlgebraicGeometry.Scheme.Modules.pullbackSections_fromPerfection_eq_iff`: when two sections have
  the same image on the perfection.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Lemma 3.6.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (L : X.Modules)
  [SheafOfModules.isInvertible X L]

/-- The morphism `𝒪_X ⟶ M` given by a global section `s` of `M`, with values in `X.Modules`. -/
private def ofSection (M : X.Modules) (s : Γ(M, ⊤)) : 𝟙_ X.Modules ⟶ M := M.unitHomEquivTop.symm s

/-- The morphism `ofSection M s` sends `1` to `s`. -/
private lemma ofSection_app_one (M : X.Modules) (s : Γ(M, ⊤)) :
    (ofSection M s).app ⊤ (1 : Γ(X, ⊤)) = s :=
  (unitHomEquivTop_apply M _).symm.trans (M.unitHomEquivTop.apply_symm_apply s)

/-- On a perfect scheme, the `p ^ n`-th tensor power map on the sections of a line bundle `L` over
an open subset is bijective: every section of `L^{⊗ p ^ n}` has a unique `p ^ n`-th root. -/
theorem bijective_tensorPowSection_of_isPerfect [IsPerfect X p] (n : ℕ) (U : X.Opens) :
    Function.Bijective fun s : Γ(L, U) ↦ tensorPowSection s (p ^ n) := by
  have hX : (p : Γ(X, ⊤)) = 0 := IsPerfect.natCast_eq_zero
  -- Under `L^{⊗ p ^ n} ≅ (F^n)^* L`, the map is pullback of sections along the isomorphism `F^n`.
  refine (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    ((pullbackIterateFrobeniusIso hX L n).inv.app U)) _).mp ?_
  have h := (X.iterateFrobenius p hX n).bijective_pullbackSections_of_le_opensRange L U
    (by simp [Scheme.Hom.opensRange_of_isIso])
  have h' := ConcreteCategory.bijective_of_isIso
    (((pullback (X.iterateFrobenius p hX n)).obj L).presheaf.map
      (eqToHom (iterateFrobenius_preimage hX n U).symm).op)
  convert h'.comp h using 1
  ext s
  refine (pullbackIterateFrobeniusIso_inv_app_tensorPowSection hX L n U s).trans ?_
  -- Both sides restrict along a morphism of opens with the same source and target.
  exact Scheme.Hom.pullbackSectionsLE_apply _ _ _ _ _ _

/-- The homomorphism from the global sections of `L^{⊗ p ^ n}` to those of the pullback `π^* L` of
`L` to the perfection, `π : X^perf ⟶ X`, that sends `s` to the `p ^ n`-th root of `π^* s`
(`tensorPowSection_sectionsToPerfection`). It is the pullback of `s` along the projection to the
`n`-th stage of the Frobenius tower. -/
def sectionsToPerfection (n : ℕ) : Γ(TauCeti.tensorPow L (p ^ n), ⊤) →+
    Γ((pullback (X.fromPerfection p hX)).obj L, ⊤) :=
  ((pullbackFrobeniusRootIso hX L
      (X.fromPerfectionStage_comp_iterateFrobenius_self p hX n)).hom.app ⊤).hom.comp
    ((X.fromPerfectionStage p hX n).pullbackSections _ ⊤).toAddMonoidHom

variable {L} in
/-- The definition of `sectionsToPerfection` through the projection `X^perf ⟶ X` to the `n`-th stage
of the Frobenius tower. -/
theorem sectionsToPerfection_apply (n : ℕ) (s : Γ(TauCeti.tensorPow L (p ^ n), ⊤)) :
    sectionsToPerfection hX L n s =
      (pullbackFrobeniusRootIso hX L
        (X.fromPerfectionStage_comp_iterateFrobenius_self p hX n)).hom.app ⊤
        ((X.fromPerfectionStage p hX n).pullbackSections _ ⊤ s) := (rfl)

variable {L} in
/-- The section of `π^* L` defined by the power `s ^ (p ^ n)` of a section `s` of `L` is the
pullback of `s` to the perfection. -/
@[simp]
theorem sectionsToPerfection_tensorPowSection (n : ℕ) (s : Γ(L, ⊤)) :
    sectionsToPerfection hX L n (tensorPowSection s (p ^ n)) =
      (X.fromPerfection p hX).pullbackSections L ⊤ s := by
  rw [sectionsToPerfection_apply, ← Scheme.Hom.pullbackSectionsLE_top,
    ← Scheme.Hom.pullbackSectionsLE_top]
  exact pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE hX L _ _ _ s

variable {L} in
/-- The section of `π^* L` defined by a section `s` of `L^{⊗ p ^ n}` is a `p ^ n`-th root of the
pullback of `s` to the perfection. -/
@[simp]
theorem tensorPowSection_sectionsToPerfection (n : ℕ) (s : Γ(TauCeti.tensorPow L (p ^ n), ⊤)) :
    tensorPowSection (sectionsToPerfection hX L n s) (p ^ n) =
      ((pullback (X.fromPerfection p hX)).mapTensorPowIso L (p ^ n)).hom.app ⊤
        ((X.fromPerfection p hX).pullbackSections _ ⊤ s) := by
  rw [sectionsToPerfection_apply, ← Scheme.Hom.pullbackSectionsLE_top,
    ← Scheme.Hom.pullbackSectionsLE_top]
  exact tensorPowSection_pullbackFrobeniusRootIso_hom_app hX L _ _ _ s

variable {L} in
/-- **Sections of a line bundle on the perfection come from a power of the line bundle.** For a
quasi-compact quasi-separated scheme `X` over `𝔽_p` and a line bundle `L` on `X`, every global
section `t` of the pullback of `L` to `X^perf` comes from a global section `s` of `L^{⊗ p ^ n}` for
some `n`. Then `t ^ (p ^ n)` is the pullback of `s`. -/
theorem exists_sectionsToPerfection_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (t : Γ((pullback (X.fromPerfection p hX)).obj L, ⊤)) :
    ∃ (n : ℕ) (s : Γ(TauCeti.tensorPow L (p ^ n), ⊤)), sectionsToPerfection hX L n s = t := by
  -- Apply the descent of morphisms to the morphism `a : π^* 𝒪_X ⟶ π^* L` that sends `1` to `t`.
  let π := X.fromPerfection p hX
  let e : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤))
  let N := (pullback π).obj L
  let a : (pullback π).obj (𝟙_ X.Modules) ⟶ N :=
    (pullbackObjUnitIso π).hom ≫ ofSection N t
  have ha : a.app (π ⁻¹ᵁ ⊤) (π.pullbackSections _ ⊤ e) = t := by
    have h1 := π.pullbackObjUnitIso_hom_app_pullbackSections ⊤ (1 : Γ(X, ⊤))
    rw [map_one] at h1
    rw [Hom.comp_app, ConcreteCategory.comp_apply]
    exact (congrArg _ h1).trans (ofSection_app_one N t)
  obtain ⟨n, φ, hφ⟩ := exists_pullback_fromPerfection_map_comp_eq a
  refine ⟨n, φ.app ⊤ (tensorPowSection e (p ^ n)),
    (bijective_tensorPowSection_of_isPerfect N (p := p) n ⊤).injective ?_⟩
  have h := congr(($hφ).app (π ⁻¹ᵁ ⊤) (π.pullbackSections _ ⊤ (tensorPowSection e (p ^ n))))
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  have h1 := π.mapTensorPowIso_hom_app_pullbackSectionsLE (𝟙_ X.Modules) _ le_rfl e (p ^ n)
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h1
  rw [Scheme.Hom.pullbackSections_naturality, h1, tensorPowMap_app_tensorPowSection, ha] at h
  exact (tensorPowSection_sectionsToPerfection hX n _).trans h

variable {hX} {L} in
/-- Two global sections of a line bundle on a quasi-compact scheme `X` over `𝔽_p` have the same
pullback to `X^perf` exactly when some of their `p ^ n`-th tensor powers agree. -/
theorem pullbackSections_fromPerfection_eq_iff [CompactSpace X] {s t : Γ(L, ⊤)} :
    (X.fromPerfection p hX).pullbackSections L ⊤ s =
        (X.fromPerfection p hX).pullbackSections L ⊤ t ↔
      ∃ n : ℕ, tensorPowSection s (p ^ n) = tensorPowSection t (p ^ n) := by
  refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ ↦ ?_⟩
  · have h' : (pullback (X.fromPerfection p hX)).map (ofSection L s) =
        (pullback (X.fromPerfection p hX)).map (ofSection L t) := by
      rw [← cancel_epi (pullbackObjUnitIso (X.fromPerfection p hX)).inv]
      exact (unitHomEquivTop_symm_pullbackSections _ L s).symm.trans
        ((congrArg _ h).trans (unitHomEquivTop_symm_pullbackSections _ L t))
    obtain ⟨n, hn⟩ := (pullback_fromPerfection_map_eq_iff (L := 𝟙_ X.Modules)).mp h'
    let e : Γ(𝟙_ X.Modules, ⊤) := (1 : Γ(X, ⊤))
    have h2 := congr(($hn).app ⊤ (tensorPowSection e (p ^ n)))
    rw [tensorPowMap_app_tensorPowSection, tensorPowMap_app_tensorPowSection] at h2
    exact ⟨n, by rwa [ofSection_app_one, ofSection_app_one] at h2⟩
  · rw [← sectionsToPerfection_tensorPowSection hX n, h, sectionsToPerfection_tensorPowSection]

variable {hX} {L} in
/-- Two global sections of `L^{⊗ p ^ n}`, for `X` quasi-compact, define the same section of the
pullback of `L` to `X^perf` exactly when some of their `p ^ m`-th tensor powers agree. -/
theorem sectionsToPerfection_eq_iff [CompactSpace X] {n : ℕ}
    {s t : Γ(TauCeti.tensorPow L (p ^ n), ⊤)} :
    sectionsToPerfection hX L n s = sectionsToPerfection hX L n t ↔
      ∃ m : ℕ, tensorPowSection s (p ^ m) = tensorPowSection t (p ^ m) := by
  rw [← pullbackSections_fromPerfection_eq_iff (hX := hX),
    ← (bijective_tensorPowSection_of_isPerfect _ (p := p) n ⊤).injective.eq_iff]
  simp only [tensorPowSection_sectionsToPerfection]
  exact (ConcreteCategory.bijective_of_isIso
    (((pullback (X.fromPerfection p hX)).mapTensorPowIso L (p ^ n)).hom.app ⊤)).injective.eq_iff

/-! ### The colimit along Frobenius -/

/-- The homomorphism `Γ(X, L^{⊗ p ^ n}) → Γ(X, L^{⊗ p ^ (n + 1)})`, `s ↦ s ^ p`, for a line bundle
`L` on a scheme over `𝔽_p`. -/
def sectionsFrobenius (n : ℕ) :
    Γ(TauCeti.tensorPow L (p ^ n), ⊤) →+ Γ(TauCeti.tensorPow L (p ^ (n + 1)), ⊤) :=
  ((tensorPowPrimePowIso hX L n 1).hom.app ⊤).hom.comp
    (AddMonoidHom.mk' (tensorPowSection · (p ^ 1)) (tensorPowSection_add_char_pow hX 1))

variable {L} in
/-- The homomorphism `sectionsFrobenius` is the `p`-th tensor power map, followed by the
identification `(L^{⊗ p ^ n})^{⊗ p} ≅ L^{⊗ p ^ (n + 1)}`. -/
theorem sectionsFrobenius_apply (n : ℕ) (s : Γ(TauCeti.tensorPow L (p ^ n), ⊤)) :
    sectionsFrobenius hX L n s =
      (tensorPowPrimePowIso hX L n 1).hom.app ⊤ (tensorPowSection s (p ^ 1)) := (rfl)

variable {L} in
/-- A section of `L^{⊗ p ^ n}` and its `p`-th power define the same section of the pullback of `L`
to the perfection. -/
@[simp]
theorem sectionsToPerfection_sectionsFrobenius (n : ℕ) (s : Γ(TauCeti.tensorPow L (p ^ n), ⊤)) :
    sectionsToPerfection hX L (n + 1) (sectionsFrobenius hX L n s) =
      sectionsToPerfection hX L n s := by
  rw [sectionsToPerfection_apply, sectionsToPerfection_apply, sectionsFrobenius_apply,
    ← Scheme.Hom.pullbackSectionsLE_top, ← Scheme.Hom.pullbackSectionsLE_top]
  exact pullbackFrobeniusRootIso_hom_app_tensorPowPrimePowIso hX L _
    (X.fromPerfectionStage_comp_iterateFrobenius p hX n 1) _ _ _ s

/-- The sequence of groups `Γ(X, L) → Γ(X, L^{⊗ p}) → Γ(X, L^{⊗ p ^ 2}) → ⋯` with transition maps
`s ↦ s ^ p`, for a line bundle `L` on a scheme `X` over `𝔽_p`. -/
-- Exposed so that the objects of the diagram are the groups of sections by definition.
@[expose]
def sectionsTower : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun n ↦ Γ(TauCeti.tensorPow L (p ^ n), ⊤))
    fun n ↦ AddCommGrpCat.ofHom (sectionsFrobenius hX L n)

/-- The `n`-th group of the sequence is `Γ(X, L^{⊗ p ^ n})`. -/
@[simp]
theorem sectionsTower_obj (n : ℕ) :
    (sectionsTower hX L).obj n = Γ(TauCeti.tensorPow L (p ^ n), ⊤) :=
  rfl

/-- The transition maps of the sequence are `s ↦ s ^ p`. -/
@[simp]
theorem sectionsTower_map_succ (n : ℕ) :
    (sectionsTower hX L).map (homOfLE (Nat.le_add_right n 1)) =
      AddCommGrpCat.ofHom (sectionsFrobenius hX L n) :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- The composite of the transition maps from `n` to `n + m + 1` is `s ↦ s ^ (p ^ (m + 1))`. -/
private lemma sectionsTower_map_apply (n m : ℕ) (s : Γ(TauCeti.tensorPow L (p ^ n), ⊤)) :
    (sectionsTower hX L).map (homOfLE (Nat.le_add_right n (m + 1))) s =
      (tensorPowPrimePowIso hX L n (m + 1)).hom.app ⊤ (tensorPowSection s (p ^ (m + 1))) := by
  induction m with
  | zero =>
    exact ConcreteCategory.congr_hom (sectionsTower_map_succ hX L n) s
  | succ m ih =>
    have h := ConcreteCategory.congr_hom ((sectionsTower hX L).map_comp
      (homOfLE (Nat.le_add_right n (m + 1))) (homOfLE (Nat.le_add_right (n + (m + 1)) 1))) s
    refine h.trans ?_
    rw [sectionsTower_map_succ]
    refine (congrArg (sectionsFrobenius hX L _) ih).trans ?_
    rw [sectionsFrobenius_apply]
    exact tensorPowPrimePowIso_hom_app_succ hX L n (m + 1) s

/-- The cocone on the sequence of the groups `Γ(X, L^{⊗ p ^ n})` with point the global sections of
the pullback `π^* L` of `L` to the perfection. It sends a section `s` of `L^{⊗ p ^ n}` to the
`p ^ n`-th root of `π^* s`. -/
-- Exposed so that the point of the cocone is the group of sections of `π^* L` by definition.
@[expose]
def sectionsTowerCocone : Cocone (sectionsTower hX L) where
  pt := Γ((pullback (X.fromPerfection p hX)).obj L, ⊤)
  ι := NatTrans.ofSequence (fun n ↦ AddCommGrpCat.ofHom (sectionsToPerfection hX L n)) fun n ↦ by
    rw [sectionsTower_map_succ]
    ext s
    exact sectionsToPerfection_sectionsFrobenius hX n s

/-- The point of the cocone is the group of global sections of `π^* L`. -/
@[simp]
theorem sectionsTowerCocone_pt :
    (sectionsTowerCocone hX L).pt = Γ((pullback (X.fromPerfection p hX)).obj L, ⊤) :=
  rfl

/-- The maps of the cocone are the homomorphisms `sectionsToPerfection`. -/
@[simp]
theorem sectionsTowerCocone_ι_app (n : ℕ) :
    (sectionsTowerCocone hX L).ι.app n = AddCommGrpCat.ofHom (sectionsToPerfection hX L n) :=
  rfl

/-- **Sections of a line bundle on the perfection as a colimit along Frobenius.** For a
quasi-compact quasi-separated scheme `X` over `𝔽_p` and a line bundle `L` on `X`, the global
sections of the pullback of `L` to `X^perf` are the colimit of the groups `Γ(X, L^{⊗ p ^ n})` along
the maps `s ↦ s ^ p`. -/
def isColimitSectionsTowerCocone [CompactSpace X] [QuasiSeparatedSpace X] :
    IsColimit (sectionsTowerCocone hX L) := by
  refine TauCeti.AddCommGrpCat.isColimitOfJointlySurjective _
    (fun t ↦ exists_sectionsToPerfection_eq hX t) fun i j s t h ↦ ?_
  -- The images of `s` and `t` at the stage `max i j` have equal `p ^ m`-th powers for some `m`.
  let f : i ⟶ max i j := homOfLE (le_max_left i j)
  let g : j ⟶ max i j := homOfLE (le_max_right i j)
  have hf := ConcreteCategory.congr_hom ((sectionsTowerCocone hX L).w f) s
  have hg := ConcreteCategory.congr_hom ((sectionsTowerCocone hX L).w g) t
  obtain ⟨m, hm⟩ := (sectionsToPerfection_eq_iff (hX := hX) (L := L)).mp
    (hf.trans (h.trans hg.symm))
  -- Hence their images agree at the stage `max i j + (m + 1)`.
  let q : max i j ⟶ max i j + (m + 1) := homOfLE (Nat.le_add_right _ _)
  have hm' := tensorPowSection_eq_of_dvd (pow_dvd_pow p (Nat.le_add_right m 1)) hm
  refine ⟨_, f ≫ q, g ≫ q, ?_⟩
  exact (ConcreteCategory.congr_hom ((sectionsTower hX L).map_comp f q) s).trans <|
    ((sectionsTower_map_apply hX L _ m _).trans <| (congrArg _ hm').trans
      (sectionsTower_map_apply hX L _ m _).symm).trans
        (ConcreteCategory.congr_hom ((sectionsTower hX L).map_comp g q) t).symm

end

end AlgebraicGeometry.Scheme.Modules
