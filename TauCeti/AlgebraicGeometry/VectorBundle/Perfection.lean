/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Lift
public import TauCeti.AlgebraicGeometry.VectorBundle.Limit.Object
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Finite locally free sheaves on the perfection

Let `p` be a prime and `X` a quasi-compact quasi-separated scheme over `𝔽_p`. Pullback along
`X^perf ⟶ X` identifies finite locally free sheaves on the perfection `X^perf` with the colimit of
the categories of finite locally free sheaves on `X` along the pullback by the absolute Frobenius
(Stacks, Lemma 0EXB). This file proves the statements that make up this equivalence, in
existential form, as in `TauCeti.AlgebraicGeometry.VectorBundle.Limit`:

* every finite locally free sheaf on `X^perf` is the pullback of one on `X` along a projection
  `X^perf ⟶ X` to a stage of the Frobenius tower;
* every morphism between such pullbacks is the pullback of a morphism between iterated Frobenius
  pullbacks, and every isomorphism is the pullback of an isomorphism;
* two morphisms that agree on `X^perf` agree after an iterated Frobenius pullback.

They follow from the corresponding statements for cofiltered limits of quasi-compact
quasi-separated schemes with affine transition morphisms
(`TauCeti.AlgebraicGeometry.VectorBundle.Limit` and
`TauCeti.AlgebraicGeometry.VectorBundle.Limit.Object`), because `X^perf` is the limit of the
Frobenius tower `⋯ ⟶ X ⟶ X ⟶ X` (`AlgebraicGeometry.Scheme.isLimitPerfectionConeWhisker`).

A morphism `b : f^* M ⟶ f^* N` at a stage is pulled back along `g` to a later stage or to the
limit as a morphism `h^* M ⟶ h^* N` between pullbacks along the composite `h = g ≫ f`, by
conjugating `g^* b` with the composition isomorphisms of pullback. This is the restriction
`TauCeti.AlgebraicGeometry.Descent.modulesPullHom b g h h` of local morphisms of the pullback
pseudofunctor of modules, and the statements of this file are written with it. Its variant for
isomorphisms is `TauCeti.AlgebraicGeometry.Descent.modulesPullIso`, and its variant around a
commutative square is `AlgebraicGeometry.Scheme.Modules.pullbackMapOfCommSq`; restriction commutes
with the latter (`AlgebraicGeometry.Scheme.Modules.modulesPullHom_pullbackMapOfCommSq`). For a
morphism `f : X ⟶ Y` of schemes over `𝔽_p` this says that the descent of morphisms to a Frobenius
stage is compatible with pullback along `f` and `f^perf`.

The descent of isomorphisms is first proved for a general cofiltered limit: the isomorphism and
its inverse come from a common stage, where their two composites pull back to identities over
the limit, hence are identities at a later stage.

## Main definitions

* `TauCeti.AlgebraicGeometry.Descent.modulesPullIso φ g gf₁ gf₂ hgf₁ hgf₂`: the restriction along
  `g` of an isomorphism `φ : f₁^* M₁ ≅ f₂^* M₂`, as an isomorphism `gf₁^* M₁ ≅ gf₂^* M₂`.
* `AlgebraicGeometry.Scheme.Modules.pullbackMapOfCommSq sq a`: the pullback along `t` of a
  morphism `a : r^* M ⟶ r^* N`, as a morphism `l^* b^* M ⟶ l^* b^* N`, for a commutative square
  `t ≫ r = l ≫ b`.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_modulesPullHom_eq_of_finiteLocallyFree`: morphisms
  between pullbacks to a cofiltered limit are restrictions of morphisms at a stage.
* `CategoryTheory.Limits.IsLimit.exists_modulesPullHom_eq_of_modulesPullHom_eq`:
  two morphisms between pullbacks to a stage that agree over the limit agree at a later stage.
* `CategoryTheory.Limits.IsLimit.exists_modulesPullIso_eq_of_finiteLocallyFree`: isomorphisms
  between pullbacks to a cofiltered limit descend to isomorphisms at a stage.
* `CategoryTheory.Limits.IsLimit.exists_isIso_pullback_map_of_finiteLocallyFree`: a morphism at a
  stage that is an isomorphism over the limit is an isomorphism at a later stage.
* `AlgebraicGeometry.Scheme.exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree`: every
  finite locally free sheaf on `X^perf` is the pullback of one on `X` along a projection to a
  Frobenius stage.
* `AlgebraicGeometry.Scheme.exists_modulesPullHom_fromPerfectionStage_eq`: morphisms between
  pullbacks to `X^perf` come from morphisms between iterated Frobenius pullbacks.
* `AlgebraicGeometry.Scheme.exists_modulesPullIso_fromPerfectionStage_eq`: the same for
  isomorphisms.
* `AlgebraicGeometry.Scheme.exists_pullback_iterateFrobenius_map_eq`
  and its variant for morphisms between Frobenius pullbacks: morphisms that agree on `X^perf`
  agree after an iterated Frobenius pullback.
* `AlgebraicGeometry.Scheme.modulesPullHom_fromPerfectionStage_pullbackMapOfCommSq`: descent to a
  Frobenius stage is compatible with pullback along a morphism of schemes over `𝔽_p`.

## References

* The Stacks Project, [Tag 0EXB](https://stacks.math.columbia.edu/tag/0EXB) and
  [Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR).
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry.Descent

open Pseudofunctor.LocallyDiscreteOpToCat

/-! ### Restriction of isomorphisms between pullbacks

The restriction `modulesPullHom` of morphisms between pullbacks of modules is Mathlib's `pullHom`
for the pullback pseudofunctor of modules. The lemmas below are the general properties of
`pullHom` (transitivity, compatibility with composition and identities, independence of the
morphism restricted along), read for `modulesPullHom`. -/

section

variable {X₁ X₂ X₃ Y Y' : Scheme.{u}} {M₁ : X₁.Modules} {M₂ : X₂.Modules} {M₃ : X₃.Modules}
  {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂} {f₃ : Y ⟶ X₃}

private lemma modulesPullHom_comp
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (ψ : (Scheme.Modules.pullback f₂).obj M₂ ⟶ (Scheme.Modules.pullback f₃).obj M₃)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) (hgf₃ : g ≫ f₃ = gf₃) :
    modulesPullHom (φ ≫ ψ) g gf₁ gf₃ hgf₁ hgf₃ =
      modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ ≫ modulesPullHom ψ g gf₂ gf₃ hgf₂ hgf₃ := by
  simp only [modulesPullHom_eq_pullHom]
  exact Pseudofunctor.pullHom_comp (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (M₃ := M₃)
    (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) φ ψ g gf₁ gf₂ gf₃ hgf₁ hgf₂ hgf₃

private lemma modulesPullHom_id (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (hgf₁ : g ≫ f₁ = gf₁) :
    modulesPullHom (𝟙 ((Scheme.Modules.pullback f₁).obj M₁)) g gf₁ gf₁ hgf₁ hgf₁ = 𝟙 _ := by
  rw [modulesPullHom_eq_pullHom]
  exact Pseudofunctor.pullHom_id_self (F := modulesPseudofunctor) (M := M₁) f₁ g gf₁ hgf₁

private lemma modulesPullHom_map {N₁ : X₁.Modules} (a : M₁ ⟶ N₁) (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁)
    (hgf₁ : g ≫ f₁ = gf₁) :
    modulesPullHom ((Scheme.Modules.pullback f₁).map a) g gf₁ gf₁ hgf₁ hgf₁ =
      (Scheme.Modules.pullback gf₁).map a := by
  rw [modulesPullHom_eq_pullHom]
  exact Pseudofunctor.pullHom_map (F := modulesPseudofunctor) a f₁ g gf₁ hgf₁

private lemma modulesPullHom_modulesPullHom {Y'' : Scheme.{u}}
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (g' : Y'' ⟶ Y') (g'f₁ : Y'' ⟶ X₁)
    (g'f₂ : Y'' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) (hg'f₁ : g' ≫ gf₁ = g'f₁)
    (hg'f₂ : g' ≫ gf₂ = g'f₂) :
    modulesPullHom (modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂) g' g'f₁ g'f₂ hg'f₁ hg'f₂ =
      modulesPullHom φ (g' ≫ g) g'f₁ g'f₂ (by rw [Category.assoc, hgf₁, hg'f₁])
        (by rw [Category.assoc, hgf₂, hg'f₂]) := by
  rw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
  exact pullHom_pullHom (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂)
    φ g gf₁ gf₂ g' g'f₁ g'f₂ hgf₁ hgf₂ hg'f₁ hg'f₂

private lemma modulesPullHom_congr
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    {g g' : Y' ⟶ Y} (h : g = g') (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁)
    (hgf₂ : g ≫ f₂ = gf₂) (hgf₁' : g' ≫ f₁ = gf₁) (hgf₂' : g' ≫ f₂ = gf₂) :
    modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ = modulesPullHom φ g' gf₁ gf₂ hgf₁' hgf₂' := by
  simp only [modulesPullHom_eq_pullHom]
  exact pullHom_congr (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂)
    φ h gf₁ gf₂ hgf₁ hgf₂

private lemma modulesPullHom_eq_iff
    (φ ψ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ = modulesPullHom ψ g gf₁ gf₂ hgf₁ hgf₂ ↔
      (Scheme.Modules.pullback g).map φ = (Scheme.Modules.pullback g).map ψ := by
  simp only [modulesPullHom_eq_pullHom]
  exact pullHom_eq_pullHom_iff (F := modulesPseudofunctor) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁)
    (f₂ := f₂) φ ψ g gf₁ gf₂ hgf₁ hgf₂

private lemma modulesPullHom_eq_of_comp_eq {Y'' : Scheme.{u}}
    (φ ψ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') (k : Y'' ⟶ Y) (hk : g' ≫ g = k) {gf₁ : Y' ⟶ X₁}
    {gf₂ : Y' ⟶ X₂} {hgf₁ : g ≫ f₁ = gf₁} {hgf₂ : g ≫ f₂ = gf₂} (kf₁ : Y'' ⟶ X₁)
    (kf₂ : Y'' ⟶ X₂) (hkf₁ : k ≫ f₁ = kf₁) (hkf₂ : k ≫ f₂ = kf₂)
    (h : modulesPullHom φ g gf₁ gf₂ hgf₁ hgf₂ = modulesPullHom ψ g gf₁ gf₂ hgf₁ hgf₂) :
    modulesPullHom φ k kf₁ kf₂ hkf₁ hkf₂ = modulesPullHom ψ k kf₁ kf₂ hkf₁ hkf₂ :=
  (modulesPullHom_eq_iff φ ψ k kf₁ kf₂ hkf₁ hkf₂).2
    (map_eq_map_of_comp (F := modulesPseudofunctor) φ ψ g g' k hk
      ((modulesPullHom_eq_iff φ ψ g gf₁ gf₂ hgf₁ hgf₂).1 h))

/-- For morphisms between two pullbacks along the same morphism `f₁`, the restriction
`modulesPullHom φ g gf₁ gf₁` is `g^* φ` conjugated by the composite of the composition isomorphism
`g^* f₁^* ≅ (g ≫ f₁)^*` of pullback and the identification `(g ≫ f₁)^* ≅ gf₁^*`. -/
private lemma modulesPullHom_eq_conj {N₁ : X₁.Modules}
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ⟶ (Scheme.Modules.pullback f₁).obj N₁)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (hgf₁ : g ≫ f₁ = gf₁) :
    modulesPullHom φ g gf₁ gf₁ hgf₁ hgf₁ =
      (Scheme.Modules.pullbackComp g f₁ ≪≫ Scheme.Modules.pullbackCongr hgf₁).inv.app M₁ ≫
        (Scheme.Modules.pullback g).map φ ≫
          (Scheme.Modules.pullbackComp g f₁ ≪≫ Scheme.Modules.pullbackCongr hgf₁).hom.app N₁ := by
  rw [modulesPullHom_eq_pullHom, modulesPseudofunctor_pullHom]
  simp

/-- The restriction along `g` of an isomorphism `φ : f₁^* M₁ ≅ f₂^* M₂` between pullbacks of
modules, as an isomorphism `gf₁^* M₁ ≅ gf₂^* M₂` between the pullbacks along the composites
`gf₁ = g ≫ f₁` and `gf₂ = g ≫ f₂`: the restrictions `modulesPullHom` of `φ` and of its inverse. -/
noncomputable def modulesPullIso
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ≅ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (Scheme.Modules.pullback gf₁).obj M₁ ≅ (Scheme.Modules.pullback gf₂).obj M₂ where
  hom := modulesPullHom φ.hom g gf₁ gf₂ hgf₁ hgf₂
  inv := modulesPullHom φ.inv g gf₂ gf₁ hgf₂ hgf₁
  hom_inv_id := by rw [← modulesPullHom_comp, φ.hom_inv_id, modulesPullHom_id]
  inv_hom_id := by rw [← modulesPullHom_comp, φ.inv_hom_id, modulesPullHom_id]

/-- The morphism underlying the restriction of an isomorphism is the restriction of its
morphism. -/
@[simp]
lemma modulesPullIso_hom
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ≅ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (modulesPullIso φ g gf₁ gf₂ hgf₁ hgf₂).hom = modulesPullHom φ.hom g gf₁ gf₂ hgf₁ hgf₂ :=
  (rfl)

/-- The inverse of the restriction of an isomorphism is the restriction of its inverse. -/
@[simp]
lemma modulesPullIso_inv
    (φ : (Scheme.Modules.pullback f₁).obj M₁ ≅ (Scheme.Modules.pullback f₂).obj M₂)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    (modulesPullIso φ g gf₁ gf₂ hgf₁ hgf₂).inv = modulesPullHom φ.inv g gf₂ gf₁ hgf₂ hgf₁ :=
  (rfl)

end

end TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Descent

noncomputable section

/-! ### Pulling back morphisms between pullbacks around a commutative square -/

variable {T Y Z : Scheme.{u}} {g : T ⟶ Y} {f : Y ⟶ Z} {h : T ⟶ Z}

section CommSq

variable {X W : Scheme.{u}} {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}

/-- The pullback along `t` of a morphism `a : r^* M ⟶ r^* N` between pullbacks along `r`, as a
morphism `l^* (b^* M) ⟶ l^* (b^* N)` between pullbacks along `l`, for a commutative square
`t ≫ r = l ≫ b`: the morphism `t^* a`, conjugated by the canonical isomorphisms
`t^* r^* ≅ l^* b^*`. -/
def pullbackMapOfCommSq (sq : CommSq t l r b) {M N : Z.Modules}
    (a : (pullback r).obj M ⟶ (pullback r).obj N) :
    (pullback l).obj ((pullback b).obj M) ⟶ (pullback l).obj ((pullback b).obj N) :=
  (pullbackCompIsoOfCommSq sq).inv.app M ≫ (pullback t).map a ≫
    (pullbackCompIsoOfCommSq sq).hom.app N

/-- The definition of `pullbackMapOfCommSq`, as the conjugate of `t^* a` by the comparison
`pullbackCompIsoOfCommSq` of the square. -/
lemma pullbackMapOfCommSq_def (sq : CommSq t l r b) {M N : Z.Modules}
    (a : (pullback r).obj M ⟶ (pullback r).obj N) :
    pullbackMapOfCommSq sq a = (pullbackCompIsoOfCommSq sq).inv.app M ≫ (pullback t).map a ≫
      (pullbackCompIsoOfCommSq sq).hom.app N :=
  (rfl)

/-- The pullback of an identity around a commutative square is an identity. -/
@[simp]
lemma pullbackMapOfCommSq_id (sq : CommSq t l r b) (M : Z.Modules) :
    pullbackMapOfCommSq sq (𝟙 ((pullback r).obj M)) = 𝟙 _ := by
  simp [pullbackMapOfCommSq_def]

/-- The pullback around a commutative square is compatible with composition. -/
@[simp, reassoc]
lemma pullbackMapOfCommSq_comp (sq : CommSq t l r b) {M N P : Z.Modules}
    (a : (pullback r).obj M ⟶ (pullback r).obj N) (a' : (pullback r).obj N ⟶ (pullback r).obj P) :
    pullbackMapOfCommSq sq (a ≫ a') = pullbackMapOfCommSq sq a ≫ pullbackMapOfCommSq sq a' := by
  simp only [pullbackMapOfCommSq_def, Functor.map_comp, Category.assoc,
    Iso.hom_inv_id_app_assoc]

/-- Pulling back the pullback of a morphism `a : M ⟶ N` around a commutative square gives the
iterated pullback of `a` along the other two sides. -/
@[simp]
lemma pullbackMapOfCommSq_map (sq : CommSq t l r b) {M N : Z.Modules} (a : M ⟶ N) :
    pullbackMapOfCommSq sq ((pullback r).map a) = (pullback l).map ((pullback b).map a) := by
  rw [pullbackMapOfCommSq_def, ← Functor.comp_map, NatTrans.naturality,
    Iso.inv_hom_id_app_assoc, Functor.comp_map]

/-- The pullback of an isomorphism around a commutative square is an isomorphism. -/
instance isIso_pullbackMapOfCommSq (sq : CommSq t l r b) {M N : Z.Modules}
    (a : (pullback r).obj M ⟶ (pullback r).obj N) [IsIso a] :
    IsIso (pullbackMapOfCommSq sq a) := by
  rw [pullbackMapOfCommSq_def]
  infer_instance

end CommSq

/-- **Restriction of morphisms between pullbacks commutes with base change.** Let `g ≫ f = h` and
`g' ≫ f' = h'` be two factorizations joined by morphisms `τ`, `υ`, `ζ` making the squares
`g' ≫ υ = τ ≫ g`, `υ ≫ f = f' ≫ ζ` and `τ ≫ h = h' ≫ ζ` commute. For a morphism
`b : f^* M ⟶ f^* N`, pulling back along `υ` around the second square and then restricting along
`g'` is the same as restricting along `g` and then pulling back along `τ` around the third
square. -/
lemma modulesPullHom_pullbackMapOfCommSq {T' Y' Z' : Scheme.{u}} {g' : T' ⟶ Y'} {f' : Y' ⟶ Z'}
    {h' : T' ⟶ Z'} {τ : T' ⟶ T} {υ : Y' ⟶ Y} {ζ : Z' ⟶ Z} (w : g ≫ f = h) (w' : g' ≫ f' = h')
    (sqg : CommSq g' τ υ g) (sqf : CommSq υ f' f ζ) (sqh : CommSq τ h' h ζ) {M N : Z.Modules}
    (b : (pullback f).obj M ⟶ (pullback f).obj N) :
    modulesPullHom (pullbackMapOfCommSq sqf b) g' h' h' w' w' =
      pullbackMapOfCommSq sqh (modulesPullHom b g h h w w) := by
  have key (P : Z.Modules) :
      (pullback g').mapIso ((pullbackCompIsoOfCommSq sqf).app P) ≪≫
          (pullbackComp g' f' ≪≫ pullbackCongr w').app ((pullback ζ).obj P) =
        (pullbackCompIsoOfCommSq sqg).app ((pullback f).obj P) ≪≫
          (pullback τ).mapIso ((pullbackComp g f ≪≫ pullbackCongr w).app P) ≪≫
            (pullbackCompIsoOfCommSq sqh).app P :=
    Iso.ext (by
      simpa using pullback_map_pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp_hom_app ζ w' w
        sqg sqf sqh P)
  have hL : modulesPullHom (pullbackMapOfCommSq sqf b) g' h' h' w' w' =
      ((pullback g').mapIso ((pullbackCompIsoOfCommSq sqf).app M) ≪≫
          (pullbackComp g' f' ≪≫ pullbackCongr w').app ((pullback ζ).obj M)).inv ≫
        (pullback g').map ((pullback υ).map b) ≫
          ((pullback g').mapIso ((pullbackCompIsoOfCommSq sqf).app N) ≪≫
            (pullbackComp g' f' ≪≫ pullbackCongr w').app ((pullback ζ).obj N)).hom := by
    simp only [modulesPullHom_eq_conj, pullbackMapOfCommSq_def, Iso.trans_inv, Iso.trans_hom,
      Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
      Category.assoc]
  rw [hL, key M, key N]
  simp only [modulesPullHom_eq_conj, pullbackMapOfCommSq_def, Iso.trans_inv, Iso.trans_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp,
    Category.assoc]
  congr 2
  have hn := (pullbackCompIsoOfCommSq sqg).hom.naturality b
  simp only [Functor.comp_map] at hn
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc]

end

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent Scheme.Modules

local notation "PB" => Scheme.Modules.pullback

/-! ### Cofiltered limits: equality and isomorphisms at a stage -/

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  {c : Cone D} (hc : IsLimit c)

include hc in
/-- **Morphisms over a limit descend to a stage.** A morphism between the pullbacks to a
cofiltered limit of quasi-compact quasi-separated schemes with affine transitions of two finite
locally free sheaves on a stage is the restriction of a morphism between their pullbacks to a
later stage. This is `IsLimit.exists_pullback_map_eq_of_finiteLocallyFree`, stated with the
restriction `modulesPullHom` of morphisms between pullbacks. -/
theorem exists_modulesPullHom_eq_of_finiteLocallyFree [∀ i, QuasiSeparatedSpace (D.obj i)]
    {i : I} (E F : FiniteLocallyFreeSheaf (D.obj i))
    (a : (PB (c.π.app i)).obj E.obj ⟶ (PB (c.π.app i)).obj F.obj) :
    ∃ (j : I) (f : j ⟶ i) (b : (PB (D.map f)).obj E.obj ⟶ (PB (D.map f)).obj F.obj),
      modulesPullHom b (c.π.app j) (c.π.app i) (c.π.app i) (c.w f) (c.w f) = a := by
  obtain ⟨j, f, b, hb⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree E F a
  exact ⟨j, f, b, (modulesPullHom_eq_conj b _ _ (c.w f)).trans hb⟩

omit [∀ i, CompactSpace (D.obj i)] in
include hc in
/-- Two morphisms between the pullbacks to a quasi-compact stage `j ⟶ i` of finite locally free
sheaves on the stage `i` of a cofiltered limit of schemes with affine transitions whose
restrictions to the limit agree have equal restrictions to a later stage. -/
theorem exists_modulesPullHom_eq_of_modulesPullHom_eq {i j : I} (f : j ⟶ i)
    [CompactSpace (D.obj j)]
    {E F : FiniteLocallyFreeSheaf (D.obj i)}
    {b b' : (PB (D.map f)).obj E.obj ⟶ (PB (D.map f)).obj F.obj}
    (h : modulesPullHom b (c.π.app j) (c.π.app i) (c.π.app i) (c.w f) (c.w f) =
      modulesPullHom b' (c.π.app j) (c.π.app i) (c.π.app i) (c.w f) (c.w f)) :
    ∃ (k : I) (g : k ⟶ j),
      modulesPullHom b (D.map g) (D.map (g ≫ f)) (D.map (g ≫ f)) (D.map_comp g f).symm
          (D.map_comp g f).symm =
        modulesPullHom b' (D.map g) (D.map (g ≫ f)) (D.map (g ≫ f)) (D.map_comp g f).symm
          (D.map_comp g f).symm := by
  obtain ⟨k, g, hg⟩ := hc.exists_pullback_map_eq_of_finiteLocallyFree_of_pullback_map_eq
    (E := ⟨(PB (D.map f)).obj E.obj, isFiniteLocallyFree_pullback (D.map f) E.property⟩)
    (F := ⟨(PB (D.map f)).obj F.obj, isFiniteLocallyFree_pullback (D.map f) F.property⟩)
    (a := b) (b := b') ((modulesPullHom_eq_iff _ _ _ _ _ _ _).1 h)
  exact ⟨k, g, (modulesPullHom_eq_iff _ _ _ _ _ _ _).2 hg⟩

include hc in
/-- **Isomorphisms over a limit descend to a stage.** An isomorphism between the pullbacks to a
cofiltered limit of quasi-compact quasi-separated schemes with affine transitions of two finite
locally free sheaves on a stage is the restriction of an isomorphism between their pullbacks to a
later stage. -/
theorem exists_modulesPullIso_eq_of_finiteLocallyFree [∀ i, QuasiSeparatedSpace (D.obj i)]
    {i : I} (E F : FiniteLocallyFreeSheaf (D.obj i))
    (a : (PB (c.π.app i)).obj E.obj ≅ (PB (c.π.app i)).obj F.obj) :
    ∃ (j : I) (f : j ⟶ i) (b : (PB (D.map f)).obj E.obj ≅ (PB (D.map f)).obj F.obj),
      modulesPullIso b (c.π.app j) (c.π.app i) (c.π.app i) (c.w f) (c.w f) = a := by
  -- Descend the isomorphism and its inverse, and bring both to a common stage `j`.
  obtain ⟨j₁, f₁, b₁, h₁⟩ := hc.exists_modulesPullHom_eq_of_finiteLocallyFree E F a.hom
  obtain ⟨j₂, f₂, b₂, h₂⟩ := hc.exists_modulesPullHom_eq_of_finiteLocallyFree F E a.inv
  obtain ⟨j, u₁, u₂, hu⟩ := IsCofiltered.cospan f₁ f₂
  have w₁ : D.map u₁ ≫ D.map f₁ = D.map (u₁ ≫ f₁) := (D.map_comp u₁ f₁).symm
  have w₂ : D.map u₂ ≫ D.map f₂ = D.map (u₁ ≫ f₁) := by rw [hu, D.map_comp]
  let B₁ : (PB (D.map (u₁ ≫ f₁))).obj E.obj ⟶ (PB (D.map (u₁ ≫ f₁))).obj F.obj :=
    modulesPullHom b₁ (D.map u₁) _ _ w₁ w₁
  let B₂ : (PB (D.map (u₁ ≫ f₁))).obj F.obj ⟶ (PB (D.map (u₁ ≫ f₁))).obj E.obj :=
    modulesPullHom b₂ (D.map u₂) _ _ w₂ w₂
  have hB₁ : modulesPullHom B₁ (c.π.app j) (c.π.app i) (c.π.app i) (c.w (u₁ ≫ f₁))
      (c.w (u₁ ≫ f₁)) = a.hom :=
    (modulesPullHom_modulesPullHom b₁ _ _ _ _ _ _ _ _ _ _).trans
      ((modulesPullHom_congr b₁ (c.w u₁) _ _ _ _ (c.w f₁) (c.w f₁)).trans h₁)
  have hB₂ : modulesPullHom B₂ (c.π.app j) (c.π.app i) (c.π.app i) (c.w (u₁ ≫ f₁))
      (c.w (u₁ ≫ f₁)) = a.inv :=
    (modulesPullHom_modulesPullHom b₂ _ _ _ _ _ _ _ _ _ _).trans
      ((modulesPullHom_congr b₂ (c.w u₂) _ _ _ _ (c.w f₂) (c.w f₂)).trans h₂)
  -- The two composites are the identity over the limit, hence at later stages.
  obtain ⟨k₁, g₁, hk₁⟩ := hc.exists_modulesPullHom_eq_of_modulesPullHom_eq (u₁ ≫ f₁)
    (b := B₁ ≫ B₂) (b' := 𝟙 _) (by
      rw [modulesPullHom_comp _ _ _ _ (c.π.app i) _ _ (c.w (u₁ ≫ f₁)), hB₁, hB₂,
        modulesPullHom_id, a.hom_inv_id])
  obtain ⟨k₂, g₂, hk₂⟩ := hc.exists_modulesPullHom_eq_of_modulesPullHom_eq (u₁ ≫ f₁)
    (b := B₂ ≫ B₁) (b' := 𝟙 _) (by
      rw [modulesPullHom_comp _ _ _ _ (c.π.app i) _ _ (c.w (u₁ ≫ f₁)), hB₁, hB₂,
        modulesPullHom_id, a.inv_hom_id])
  obtain ⟨k, v₁, v₂, hv⟩ := IsCofiltered.cospan g₁ g₂
  have w : D.map (v₁ ≫ g₁) ≫ D.map (u₁ ≫ f₁) = D.map ((v₁ ≫ g₁) ≫ u₁ ≫ f₁) :=
    (D.map_comp _ _).symm
  refine ⟨k, (v₁ ≫ g₁) ≫ u₁ ≫ f₁,
    ⟨modulesPullHom B₁ (D.map (v₁ ≫ g₁)) _ _ w w, modulesPullHom B₂ (D.map (v₁ ≫ g₁)) _ _ w w,
      ?_, ?_⟩, Iso.ext ?_⟩
  · rw [← modulesPullHom_comp, modulesPullHom_eq_of_comp_eq _ _ (D.map g₁) (D.map v₁)
      (D.map (v₁ ≫ g₁)) (D.map_comp v₁ g₁).symm _ _ w w hk₁, modulesPullHom_id]
  · rw [← modulesPullHom_comp, modulesPullHom_eq_of_comp_eq _ _ (D.map g₂) (D.map v₂)
      (D.map (v₁ ≫ g₁)) (by rw [hv, D.map_comp]) _ _ w w hk₂, modulesPullHom_id]
  · exact (modulesPullHom_modulesPullHom B₁ _ _ _ _ _ _ _ _ _ _).trans
      ((modulesPullHom_congr B₁ (c.w (v₁ ≫ g₁)) _ _ _ _ (c.w (u₁ ≫ f₁)) (c.w (u₁ ≫ f₁))).trans
        hB₁)

include hc in
/-- A morphism of finite locally free sheaves on a stage of a cofiltered limit of quasi-compact
quasi-separated schemes with affine transitions whose pullback to the limit is an isomorphism
pulls back to an isomorphism at a later stage. -/
theorem exists_isIso_pullback_map_of_finiteLocallyFree [∀ i, QuasiSeparatedSpace (D.obj i)]
    {i : I} {E F : FiniteLocallyFreeSheaf (D.obj i)} (a : E.obj ⟶ F.obj)
    [IsIso ((PB (c.π.app i)).map a)] : ∃ (j : I) (f : j ⟶ i), IsIso ((PB (D.map f)).map a) := by
  obtain ⟨j, f, b, hb⟩ := hc.exists_modulesPullIso_eq_of_finiteLocallyFree E F
    (asIso ((PB (c.π.app i)).map a))
  have h : modulesPullHom b.hom (c.π.app j) (c.π.app i) (c.π.app i) (c.w f) (c.w f) =
      modulesPullHom ((PB (D.map f)).map a) (c.π.app j) (c.π.app i) (c.π.app i) (c.w f)
        (c.w f) :=
    (congrArg Iso.hom hb).trans (modulesPullHom_map a _ _ (c.w f)).symm
  obtain ⟨k, g, hk⟩ := hc.exists_modulesPullHom_eq_of_modulesPullHom_eq f h
  refine ⟨k, g ≫ f, ?_⟩
  rw [← modulesPullHom_map a (D.map g) (D.map (g ≫ f)) (D.map_comp g f).symm, ← hk]
  exact (modulesPullIso b (D.map g) _ _ (D.map_comp g f).symm (D.map_comp g f).symm).isIso_hom

end CategoryTheory.Limits.IsLimit

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent Scheme.Modules

local notation "PB" => Scheme.Modules.pullback

/-! ### The perfection as the limit of the Frobenius tower -/

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- A stage of the Frobenius tower over the stage `n` is the stage `n + m` for some `m`, with
transition map `F^m`: a property of the projection of the perfection cone to a stage `j` over `n`
and the transition map from `j` to `n` holds for the `(n + m)`-th projection `X^perf ⟶ X` and
the `m`-fold absolute Frobenius, for some `m`. -/
private lemma exists_nat_of_frobeniusTower_hom {n : ℕ}
    (Q : ∀ (π : X.perfection p hX ⟶ X) (φ : X ⟶ X),
      π ≫ φ = X.fromPerfectionStage p hX n → Prop)
    {j : (AsSmall.{u} ℕ)ᵒᵖ} (f : j ⟶ op (AsSmall.up.obj n))
    (h : Q (((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.functor).π.app j)
      ((frobeniusTowerIndexEquiv.functor ⋙ X.frobeniusTower p hX).map f)
      (((X.perfectionCone p hX).whisker frobeniusTowerIndexEquiv.functor).w f)) :
    ∃ m : ℕ, Q (X.fromPerfectionStage p hX (n + m)) (X.iterateFrobenius p hX m)
      (X.fromPerfectionStage_comp_iterateFrobenius p hX n m) := by
  obtain ⟨⟨k⟩⟩ := j
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le
    (show n ≤ k from leOfHom (frobeniusTowerIndexEquiv.functor.map f).unop)
  have key : ∀ (d : ℕ) (_ : d = m) (w : X.fromPerfectionStage p hX (n + m) ≫
      X.iterateFrobenius p hX d = X.fromPerfectionStage p hX n),
      Q _ (X.iterateFrobenius p hX d) w → Q _ (X.iterateFrobenius p hX m)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n m) := by
    rintro d rfl w hw
    exact hw
  exact ⟨m, key _ (Nat.add_sub_cancel_left n m) _ h⟩

variable {X p hX}

/-- The descent of a morphism over the perfection to a Frobenius stage does not depend on the
stage: a morphism between `m`-fold Frobenius pullbacks and its restriction along a further
`k`-fold Frobenius have the same restriction to the perfection. -/
theorem modulesPullHom_fromPerfectionStage_modulesPullHom_iterateFrobenius (n m k : ℕ)
    {M N : X.Modules} (b : (PB (X.iterateFrobenius p hX m)).obj M ⟶
      (PB (X.iterateFrobenius p hX m)).obj N) :
    modulesPullHom
        (modulesPullHom b (X.iterateFrobenius p hX k) (X.iterateFrobenius p hX (k + m))
          (X.iterateFrobenius p hX (k + m)) (iterateFrobenius_add hX k m).symm
          (iterateFrobenius_add hX k m).symm)
        (X.fromPerfectionStage p hX (n + (k + m))) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n (k + m))
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n (k + m)) =
      modulesPullHom b (X.fromPerfectionStage p hX (n + m)) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n m)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n m) := by
  have h : X.fromPerfectionStage p hX (n + (k + m)) ≫ X.iterateFrobenius p hX k =
      X.fromPerfectionStage p hX (n + m) := by
    rw [show n + (k + m) = n + m + k by omega, fromPerfectionStage_comp_iterateFrobenius]
  exact (modulesPullHom_modulesPullHom b _ _ _ _ _ _ _ _ _ _).trans
    (modulesPullHom_congr b h _ _ _ _ _ _)

variable [CompactSpace X]

/-- **Finite locally free sheaves on the perfection come from a Frobenius stage.** Every finite
locally free sheaf on the perfection `X^perf` of a quasi-compact quasi-separated scheme `X` over
`𝔽_p` is isomorphic to the pullback of a finite locally free sheaf on `X` along one of the
projections `X^perf ⟶ X` to the stages of the Frobenius tower. -/
theorem exists_pullback_fromPerfectionStage_iso_of_finiteLocallyFree [QuasiSeparatedSpace X]
    (E : FiniteLocallyFreeSheaf (X.perfection p hX)) :
    ∃ (n : ℕ) (M : FiniteLocallyFreeSheaf X),
      Nonempty ((PB (X.fromPerfectionStage p hX n)).obj M.obj ≅ E.obj) := by
  obtain ⟨i, M, ⟨e⟩⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_pullback_obj_iso_of_finiteLocallyFree E
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj i).unop, M, ⟨e⟩⟩

/-- **Maps between pullbacks to the perfection come from a Frobenius stage.** For finite locally
free sheaves `E` and `F` on a quasi-compact quasi-separated scheme `X` over `𝔽_p`, every morphism
between their pullbacks to the perfection along the `n`-th projection `X^perf ⟶ X` is the
restriction, along the `(n + m)`-th projection, of a morphism between the `m`-fold Frobenius
pullbacks of `E` and `F`. -/
theorem exists_modulesPullHom_fromPerfectionStage_eq [QuasiSeparatedSpace X] (n : ℕ)
    (E F : FiniteLocallyFreeSheaf X)
    (a : (PB (X.fromPerfectionStage p hX n)).obj E.obj ⟶
      (PB (X.fromPerfectionStage p hX n)).obj F.obj) :
    ∃ (m : ℕ) (b : (PB (X.iterateFrobenius p hX m)).obj E.obj ⟶
        (PB (X.iterateFrobenius p hX m)).obj F.obj),
      modulesPullHom b (X.fromPerfectionStage p hX (n + m)) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n m)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n m) = a := by
  obtain ⟨j, f, b, hb⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_modulesPullHom_eq_of_finiteLocallyFree
      (i := op (AsSmall.up.obj n)) E F a
  exact exists_nat_of_frobeniusTower_hom X p hX
    (fun π φ w ↦ ∃ b : (PB φ).obj E.obj ⟶ (PB φ).obj F.obj, modulesPullHom b π _ _ w w = a) f
    ⟨b, hb⟩

/-- **Isomorphisms between pullbacks to the perfection come from a Frobenius stage.** For finite
locally free sheaves `E` and `F` on a quasi-compact quasi-separated scheme `X` over `𝔽_p`, every
isomorphism between their pullbacks to the perfection along the `n`-th projection `X^perf ⟶ X`
is the restriction, along the `(n + m)`-th projection, of an isomorphism between the `m`-fold
Frobenius pullbacks of `E` and `F`. -/
theorem exists_modulesPullIso_fromPerfectionStage_eq [QuasiSeparatedSpace X] (n : ℕ)
    (E F : FiniteLocallyFreeSheaf X)
    (a : (PB (X.fromPerfectionStage p hX n)).obj E.obj ≅
      (PB (X.fromPerfectionStage p hX n)).obj F.obj) :
    ∃ (m : ℕ) (b : (PB (X.iterateFrobenius p hX m)).obj E.obj ≅
        (PB (X.iterateFrobenius p hX m)).obj F.obj),
      modulesPullIso b (X.fromPerfectionStage p hX (n + m)) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n m)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n m) = a := by
  obtain ⟨j, f, b, hb⟩ :=
    (X.isLimitPerfectionConeWhisker p hX).exists_modulesPullIso_eq_of_finiteLocallyFree
      (i := op (AsSmall.up.obj n)) E F a
  exact exists_nat_of_frobeniusTower_hom X p hX
    (fun π φ w ↦ ∃ b : (PB φ).obj E.obj ≅ (PB φ).obj F.obj, modulesPullIso b π _ _ w w = a) f
    ⟨b, hb⟩

/-- **Maps that agree on the perfection agree after a Frobenius pullback.** Two morphisms of
finite locally free sheaves on a quasi-compact scheme `X` over `𝔽_p` whose pullbacks to the
perfection along the `n`-th projection `X^perf ⟶ X` agree have equal pullbacks along an iterate
of the absolute Frobenius of `X`. -/
theorem exists_pullback_iterateFrobenius_map_eq (n : ℕ) {E F : FiniteLocallyFreeSheaf X}
    {a b : E.obj ⟶ F.obj} (h : (PB (X.fromPerfectionStage p hX n)).map a =
      (PB (X.fromPerfectionStage p hX n)).map b) :
    ∃ m : ℕ, (PB (X.iterateFrobenius p hX m)).map a = (PB (X.iterateFrobenius p hX m)).map b := by
  obtain ⟨j, _, hf⟩ := (X.isLimitPerfectionConeWhisker p hX)
    |>.exists_pullback_map_eq_of_finiteLocallyFree_of_pullback_map_eq (i := op (AsSmall.up.obj n)) h
  exact ⟨(frobeniusTowerIndexEquiv.functor.obj j).unop - n, hf⟩

/-- Two morphisms between the `k`-fold Frobenius pullbacks of finite locally free sheaves on a
quasi-compact scheme `X` over `𝔽_p` whose restrictions to the perfection agree have equal
restrictions along an iterate of the absolute Frobenius of `X`. -/
theorem exists_modulesPullHom_iterateFrobenius_eq (n k : ℕ) {E F : FiniteLocallyFreeSheaf X}
    {b b' : (PB (X.iterateFrobenius p hX k)).obj E.obj ⟶
      (PB (X.iterateFrobenius p hX k)).obj F.obj}
    (h : modulesPullHom b (X.fromPerfectionStage p hX (n + k)) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n k)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n k) =
      modulesPullHom b' (X.fromPerfectionStage p hX (n + k)) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n k)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n k)) :
    ∃ m : ℕ,
      modulesPullHom b (X.iterateFrobenius p hX m) (X.iterateFrobenius p hX (m + k))
          (X.iterateFrobenius p hX (m + k)) (iterateFrobenius_add hX m k).symm
          (iterateFrobenius_add hX m k).symm =
        modulesPullHom b' (X.iterateFrobenius p hX m) (X.iterateFrobenius p hX (m + k))
          (X.iterateFrobenius p hX (m + k)) (iterateFrobenius_add hX m k).symm
          (iterateFrobenius_add hX m k).symm := by
  obtain ⟨m, hm⟩ := exists_pullback_iterateFrobenius_map_eq (n + k)
    (E := ⟨(PB (X.iterateFrobenius p hX k)).obj E.obj,
      isFiniteLocallyFree_pullback _ E.property⟩)
    (F := ⟨(PB (X.iterateFrobenius p hX k)).obj F.obj,
      isFiniteLocallyFree_pullback _ F.property⟩) ((modulesPullHom_eq_iff _ _ _ _ _ _ _).1 h)
  exact ⟨m, (modulesPullHom_eq_iff _ _ _ _ _ _ _).2 hm⟩

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry.Descent Scheme.Modules

local notation "PB" => Scheme.Modules.pullback

/-! ### Compatibility with pullback along morphisms of schemes over `𝔽_p` -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)
  (hY : (p : Γ(Y, ⊤)) = 0)

/-- The iterates of the absolute Frobenius commute with every morphism of schemes over `𝔽_p`, as
a commutative square. -/
theorem commSq_iterateFrobenius (n : ℕ) :
    CommSq f (X.iterateFrobenius p hX n) (Y.iterateFrobenius p hY n) f :=
  ⟨(iterateFrobenius_naturality hX hY f n).symm⟩

/-- The projections from the perfection to the stages of the Frobenius tower are natural, as a
commutative square: `f^perf ≫ (Y^perf ⟶ Y) = (X^perf ⟶ X) ≫ f`. -/
theorem commSq_perfection_fromPerfectionStage (n : ℕ) :
    CommSq (f.perfection p hX hY) (X.fromPerfectionStage p hX n)
      (Y.fromPerfectionStage p hY n) f :=
  ⟨Hom.perfection_fromPerfectionStage p f hX hY n⟩

/-- **Descent to a Frobenius stage is compatible with pullback.** Let `f : X ⟶ Y` be a morphism
of schemes over `𝔽_p` and `b` a morphism between `m`-fold Frobenius pullbacks of modules on `Y`.
The restriction of `b` to the perfection of `Y`, pulled back along `f^perf`, is the restriction to
the perfection of `X` of the pullback of `b` along `f`, under the canonical isomorphisms
`(f^perf)^* (Y^perf ⟶ Y)^* ≅ (X^perf ⟶ X)^* f^*` and `f^* (F_Y^m)^* ≅ (F_X^m)^* f^*`. -/
theorem modulesPullHom_fromPerfectionStage_pullbackMapOfCommSq (n m : ℕ) {M N : Y.Modules}
    (b : (PB (Y.iterateFrobenius p hY m)).obj M ⟶ (PB (Y.iterateFrobenius p hY m)).obj N) :
    modulesPullHom (pullbackMapOfCommSq (commSq_iterateFrobenius f hX hY m) b)
        (X.fromPerfectionStage p hX (n + m)) (X.fromPerfectionStage p hX n)
        (X.fromPerfectionStage p hX n) (X.fromPerfectionStage_comp_iterateFrobenius p hX n m)
        (X.fromPerfectionStage_comp_iterateFrobenius p hX n m) =
      pullbackMapOfCommSq (commSq_perfection_fromPerfectionStage f hX hY n)
        (modulesPullHom b (Y.fromPerfectionStage p hY (n + m)) (Y.fromPerfectionStage p hY n)
          (Y.fromPerfectionStage p hY n) (Y.fromPerfectionStage_comp_iterateFrobenius p hY n m)
          (Y.fromPerfectionStage_comp_iterateFrobenius p hY n m)) :=
  modulesPullHom_pullbackMapOfCommSq _ _
    (commSq_perfection_fromPerfectionStage f hX hY (n + m)).flip _ _ b

end AlgebraicGeometry.Scheme
