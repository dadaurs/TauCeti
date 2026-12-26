/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Tensor.PowerSections
import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.MayerVietoris

/-!
# Extending sections up to powers of `p`

Let `f : Y ⟶ X` be a morphism of schemes over `𝔽_p`, for instance the inclusion of a closed
subscheme, and `M` a line bundle on `X`. A section `s` of `f^* M` need not come from `X`, but in
characteristic `p` often some power `s ^ (p ^ e)` does. This file studies the condition that this
holds for all line bundles `M` whose class is a positive power of a given class `l`
(`AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers`). For quasi-compact quasi-separated
schemes, it says that the sections of these `M` on the perfection of `Y` come from sections on the
perfection of `X`.

The condition is transitive, and it passes from the inclusion `X ∩ Y ⟶ X` to the inclusion
`Y ⟶ X ∪ Y` for two closed subschemes. Both statements hold for all schemes and all natural numbers
`p`. In characteristic `p` the condition holds for closed immersions with nilpotent ideal sheaf.
These are the steps of a dévissage which reduces it to integral schemes.

The restriction to positive powers of `l` excludes functions: for two disjoint closed points on a
projective line, the function with the values `0` and `1` has no power that extends.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers`: sections of positive powers of `l`
  extend along `f` up to powers of `p`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mapTensorPowIso_hom_app_pullbackSections`: the pullback of the
  `n`-th power of a section is the `n`-th power of its pullback.
* `AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers.comp`: transitivity.
* `AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers.eventually`: `s ^ (p ^ e)` extends for all
  large `e`.
* `AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers.of_isNilpotent_ker`: the case of a
  nilpotent thickening.
* `AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers.of_commSq`: extension to a union.

## References

* S. Keel, *Basepoint freeness for nef and big line bundles in positive characteristic*, Ann. of
  Math. (2) 149 (1999), 253–286, Section 1.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules MonoidalCategory

variable {W X Y Z : Scheme.{u}}

/-! ### Comparison isomorphisms for tensor powers -/

/-- The comparison `f^* (M^{⊗ n}) ≅ (f^* M)^{⊗ n}` sends `f^* (sⁿ)` to `(f^* s)ⁿ`. -/
theorem mapTensorPowIso_hom_app_pullbackSections (f : Y ⟶ X) (M : X.Modules) {U : X.Opens}
    (s : Γ(M, U)) (n : ℕ) :
    ((pullback f).mapTensorPowIso M n).hom.app (f ⁻¹ᵁ U)
        (f.pullbackSections _ U (tensorPowSection s n)) =
      tensorPowSection (f.pullbackSections M U s) n := by
  rw [← pullbackSectionsLE_self, mapTensorPowIso_hom_app_pullbackSectionsLE,
    pullbackSectionsLE_self]

/-- The comparison `(g ≫ f)^* (M^{⊗ n}) ≅ ((g ≫ f)^* M)^{⊗ n}`, on sections of `g^* f^* (M^{⊗ n})`,
is composed of the comparisons for `f` and for `g`. -/
theorem mapTensorPowIso_hom_app_pullbackComp_hom_app (g : Z ⟶ Y) (f : Y ⟶ X) (M : X.Modules)
    (n : ℕ) {V : Z.Opens}
    (t : Γ((pullback g).obj ((pullback f).obj (TauCeti.tensorPow M n)), V)) :
    ((pullback (g ≫ f)).mapTensorPowIso M n).hom.app V (((pullbackComp g f).hom.app _).app V t) =
      (TauCeti.tensorPowMap ((pullbackComp g f).hom.app M) n).app V
        (((pullback g).mapTensorPowIso _ n).hom.app V
          (((pullback g).map ((pullback f).mapTensorPowIso M n).hom).app V t)) := by
  have h := NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (pullbackComp g f).hom M n
  rw [Functor.mapTensorPowIso_comp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h
  exact congr(($h).app V t)

/-- If the pullback of a section `r` of `M^{⊗ n}` along `f` corresponds to `uⁿ`, then its pullback
along `g ≫ f` corresponds to `(g^* u)ⁿ`. -/
private theorem mapTensorPowIso_comp_hom_app_pullbackSections {g : Z ⟶ Y} {f : Y ⟶ X}
    {M : X.Modules} {n : ℕ} {U : X.Opens} {r : Γ(TauCeti.tensorPow M n, U)}
    {u : Γ((pullback f).obj M, f ⁻¹ᵁ U)}
    (h : ((pullback f).mapTensorPowIso M n).hom.app (f ⁻¹ᵁ U) (f.pullbackSections _ U r) =
      tensorPowSection u n) :
    ((pullback (g ≫ f)).mapTensorPowIso M n).hom.app ((g ≫ f) ⁻¹ᵁ U)
        ((g ≫ f).pullbackSections _ U r) =
      tensorPowSection (((pullbackComp g f).hom.app M).app (g ⁻¹ᵁ f ⁻¹ᵁ U)
        (g.pullbackSections _ (f ⁻¹ᵁ U) u)) n := by
  have hr : ((pullbackComp g f).hom.app _).app (g ⁻¹ᵁ f ⁻¹ᵁ U) (g.pullbackSections _ (f ⁻¹ᵁ U)
      (f.pullbackSections _ U r)) = (g ≫ f).pullbackSections (TauCeti.tensorPow M n) U r :=
    (congrArg _ (pullbackSections_comp f _ U g r).symm).trans
      (Iso.modules_inv_hom_id_app_apply ((pullbackComp g f).app _) _ _)
  refine (congrArg (((pullback (g ≫ f)).mapTensorPowIso M n).hom.app (g ⁻¹ᵁ f ⁻¹ᵁ U))
    hr.symm).trans ((mapTensorPowIso_hom_app_pullbackComp_hom_app g f M n _).trans ?_)
  rw [pullbackSections_naturality, h, mapTensorPowIso_hom_app_pullbackSections,
    tensorPowMap_app_tensorPowSection]

/-- Around a commutative square, the comparisons of pullback with tensor powers for the two
composites correspond to each other under `i^* f^* ≅ j^* g^*`. -/
theorem mapTensorPowIso_hom_app_pullbackCompIsoOfCommSq_hom_app {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : CommSq i j f g) (M : Z.Modules) (n : ℕ) {V : W.Opens}
    (t : Γ((pullback i).obj ((pullback f).obj (TauCeti.tensorPow M n)), V)) :
    ((pullback j).mapTensorPowIso _ n).hom.app V
        (((pullback j).map ((pullback g).mapTensorPowIso M n).hom).app V
          (((pullbackCompIsoOfCommSq h).hom.app _).app V t)) =
      (TauCeti.tensorPowMap ((pullbackCompIsoOfCommSq h).hom.app M) n).app V
        (((pullback i).mapTensorPowIso _ n).hom.app V
          (((pullback i).map ((pullback f).mapTensorPowIso M n).hom).app V t)) := by
  have : NatTrans.IsMonoidal (pullbackCompIsoOfCommSq h).hom := by
    have h' : (pullbackCompIsoOfCommSq h).hom =
        (pullbackComp i f).hom ≫ (pullbackCongr h.w).hom ≫ (pullbackComp j g).inv := by
      ext : 2
      exact pullbackCompIsoOfCommSq_hom_app h _
    rw [h']
    infer_instance
  have h := NatTrans.app_tensorPow_comp_mapTensorPowIso_hom (pullbackCompIsoOfCommSq h).hom M n
  rw [Functor.mapTensorPowIso_comp, Functor.mapTensorPowIso_comp, Iso.trans_hom,
    Functor.mapIso_hom, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at h
  exact congr(($h).app V t)

/-- Iterated tensor powers are tensor powers: there is an isomorphism `(M^{⊗ m})^{⊗ n} ≅ M^{⊗ mn}`
which sends `(s ^ m) ^ n` to `s ^ (mn)` for every section `s` of `M`. -/
private theorem exists_iso_hom_app_tensorPowSection_tensorPowSection (M : X.Modules) (m n : ℕ) :
    ∃ φ : TauCeti.tensorPow (TauCeti.tensorPow M m) n ≅ TauCeti.tensorPow M (m * n),
      ∀ {U : X.Opens} (s : Γ(M, U)),
        φ.hom.app U (tensorPowSection (tensorPowSection s m) n) = tensorPowSection s (m * n) := by
  induction n with
  | zero =>
    refine ⟨Iso.refl _, fun s ↦ ?_⟩
    rw [Iso.refl_hom, Modules.Hom.id_app]
    exact (tensorPowSection_zero _).trans (tensorPowSection_zero _).symm
  | succ n ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨whiskerLeftIso (TauCeti.tensorPow M m) φ ≪≫ TauCeti.tensorPowAddIso M m (m * n),
      fun s ↦ ?_⟩
    rw [tensorPowSection_succ, Iso.trans_hom, Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      whiskerLeftIso_hom]
    refine (congrArg _ (whiskerLeft_app_tmulRight _ _ _ _)).trans ?_
    rw [hφ]
    exact tensorPowAddIso_hom_app_tmulRight_tensorPowSection s m (m * n)

/-- Let `v` be a section of `f^* (M^{⊗ a})` corresponding to `s ^ a`, and let `t` be a section of
`(M^{⊗ a})^{⊗ b}` whose pullback corresponds to `v ^ b`. Then some section of `M^{⊗ ab}` has a
pullback corresponding to `s ^ (ab)`, namely `t` under `(M^{⊗ a})^{⊗ b} ≅ M^{⊗ ab}`. -/
private theorem exists_mapTensorPowIso_hom_app_eq_tensorPowSection_mul (f : Y ⟶ X) {M : X.Modules}
    [SheafOfModules.isInvertible X M] {a b : ℕ} {U : X.Opens}
    {t : Γ(TauCeti.tensorPow (TauCeti.tensorPow M a) b, U)} {s : Γ((pullback f).obj M, f ⁻¹ᵁ U)}
    {v : Γ((pullback f).obj (TauCeti.tensorPow M a), f ⁻¹ᵁ U)}
    (hv : ((pullback f).mapTensorPowIso M a).hom.app (f ⁻¹ᵁ U) v = tensorPowSection s a)
    (ht : ((pullback f).mapTensorPowIso _ b).hom.app (f ⁻¹ᵁ U) (f.pullbackSections _ U t) =
      tensorPowSection v b) :
    ∃ t' : Γ(TauCeti.tensorPow M (a * b), U),
      ((pullback f).mapTensorPowIso M (a * b)).hom.app (f ⁻¹ᵁ U) (f.pullbackSections _ U t') =
        tensorPowSection s (a * b) := by
  obtain ⟨φ, hφ⟩ := exists_iso_hom_app_tensorPowSection_tensorPowSection M a b
  obtain ⟨ψ, hψ⟩ := exists_iso_hom_app_tensorPowSection_tensorPowSection ((pullback f).obj M) a b
  -- The isomorphisms for `M` and `f^* M` correspond to each other: compare them on powers of
  -- sections, which generate the tensor powers of a line bundle.
  have h : (pullback f).map φ.hom ≫ ((pullback f).mapTensorPowIso M (a * b)).hom =
      ((pullback f).mapTensorPowIso (TauCeti.tensorPow M a) b).hom ≫
        TauCeti.tensorPowMap ((pullback f).mapTensorPowIso M a).hom b ≫ ψ.hom := by
    rw [← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv]
    refine pullback_tensorPow_hom_ext fun U s ↦ ?_
    have hinv : φ.inv.app U (tensorPowSection s (a * b)) =
        tensorPowSection (tensorPowSection s a) b := by
      rw [← hφ]
      exact Iso.modules_hom_inv_id_app_apply _ _ _
    simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [pullbackSections_naturality, hinv, mapTensorPowIso_hom_app_pullbackSections,
      mapTensorPowIso_hom_app_pullbackSections, tensorPowMap_app_tensorPowSection,
      mapTensorPowIso_hom_app_pullbackSections, hψ]
  refine ⟨φ.hom.app U t, ?_⟩
  rw [← pullbackSections_naturality]
  refine congr(($h).app (f ⁻¹ᵁ U) (f.pullbackSections _ U t)).trans ?_
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [ht, tensorPowMap_app_tensorPowSection, hv, hψ]

/-! ### Extension of sections up to powers of `p` -/

/-- Let `f : Y ⟶ X` be a morphism of schemes, for instance the inclusion of a closed subscheme, `p`
a natural number, usually a prime, and `l` a line-bundle class on `X`. **Sections of positive powers
of `l` extend from `Y` to `X` up to powers of `p`** if for every line bundle `M` on `X` of class
`l ^ m` with `m > 0` and every global section `s` of `f^* M` there is an `e` such that `s ^ (p ^ e)`
is the pullback of a section of `M^{⊗ p ^ e}`, under `f^* (M^{⊗ p ^ e}) ≅ (f^* M)^{⊗ p ^ e}`. -/
def ExtendsSectionsUpToPowers (p : ℕ) (f : Y ⟶ X) (l : LineBundleClass X) : Prop :=
  ∀ m > 0, ∀ M : InvertibleSheaf X, LineBundleClass.mk M = l ^ m →
    ∀ s : Γ((pullback f).obj M.obj, ⊤), ∃ e : ℕ, ∃ t : Γ(TauCeti.tensorPow M.obj (p ^ e), ⊤),
      ((pullback f).mapTensorPowIso M.obj (p ^ e)).hom.app ⊤ (f.pullbackSections _ ⊤ t) =
        tensorPowSection s (p ^ e)

/-- The defining property of `AlgebraicGeometry.Scheme.Hom.ExtendsSectionsUpToPowers`. -/
theorem extendsSectionsUpToPowers_iff {p : ℕ} {f : Y ⟶ X} {l : LineBundleClass X} :
    f.ExtendsSectionsUpToPowers p l ↔ ∀ m > 0, ∀ M : InvertibleSheaf X,
      LineBundleClass.mk M = l ^ m → ∀ s : Γ((pullback f).obj M.obj, ⊤),
        ∃ e : ℕ, ∃ t : Γ(TauCeti.tensorPow M.obj (p ^ e), ⊤),
          ((pullback f).mapTensorPowIso M.obj (p ^ e)).hom.app ⊤ (f.pullbackSections _ ⊤ t) =
            tensorPowSection s (p ^ e) :=
  Iff.rfl

namespace ExtendsSectionsUpToPowers

variable {p : ℕ} {l : LineBundleClass X}

/-- **Transitivity.** If sections extend up to powers of `p` from `Z` to `Y`, for the pullback of
`l`, and from `Y` to `X`, then they do from `Z` to `X`. -/
theorem comp {g : Z ⟶ Y} {f : Y ⟶ X}
    (hg : g.ExtendsSectionsUpToPowers p (LineBundleClass.pullback f l))
    (hf : f.ExtendsSectionsUpToPowers p l) : (g ≫ f).ExtendsSectionsUpToPowers p l := by
  intro m hm M hM s
  obtain rfl | hp := p.eq_zero_or_pos
  · -- For `p = 0` the first power `s ^ (0 ^ 1) = 1` extends.
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact ⟨_, ((g ≫ f).mapTensorPowIso_hom_app_pullbackSections _ (U := ⊤) 0 0).trans
      ((tensorPowSection_zero _).trans (tensorPowSection_zero _).symm)⟩
  let c := (pullbackComp g f).app M.obj
  have hc (s) : c.hom.app ⊤ (c.inv.app ⊤ s) = s := Iso.modules_inv_hom_id_app_apply c ⊤ s
  obtain ⟨a, t, ht⟩ := hg m hm ((InvertibleSheaf.pullback f).obj M)
    (by rw [← LineBundleClass.pullback_mk, hM, LineBundleClass.pullback_pow]) (c.inv.app ⊤ s)
  let φ := (pullback f).mapTensorPowIso M.obj (p ^ a)
  have hφ : φ.hom.app ⊤ (φ.inv.app ⊤ t) = t := Iso.modules_inv_hom_id_app_apply φ ⊤ t
  obtain ⟨b, r, hr⟩ := hf (m * p ^ a) (Nat.mul_pos hm (Nat.pow_pos hp))
    (M.objTensorPow (p ^ a)) (by rw [LineBundleClass.mk_objTensorPow, hM, pow_mul])
    (φ.inv.app ⊤ t)
  -- The restriction `v` of the section `φ⁻¹ t` to `Z` is the `p ^ a`-th power of `s`.
  let v : Γ((pullback (g ≫ f)).obj (TauCeti.tensorPow M.obj (p ^ a)), ⊤) :=
    ((pullbackComp g f).hom.app _).app ⊤ (g.pullbackSections _ ⊤ (φ.inv.app ⊤ t))
  have hv : ((pullback (g ≫ f)).mapTensorPowIso M.obj (p ^ a)).hom.app ⊤ v =
      tensorPowSection s (p ^ a) := by
    refine (mapTensorPowIso_hom_app_pullbackComp_hom_app g f M.obj (p ^ a) _).trans ?_
    have h₁ : ((pullback g).map φ.hom).app ⊤ (g.pullbackSections _ ⊤ (φ.inv.app ⊤ t)) =
        g.pullbackSections _ ⊤ t := (g.pullbackSections_naturality _ ⊤ _ _).trans (congrArg _ hφ)
    refine (congrArg _ ((congrArg _ h₁).trans ht)).trans ?_
    exact (tensorPowMap_app_tensorPowSection _ _ _).trans (congrArg (tensorPowSection · _) (hc s))
  have hrv : ((pullback (g ≫ f)).mapTensorPowIso _ (p ^ b)).hom.app ⊤
      ((g ≫ f).pullbackSections _ ⊤ r) = tensorPowSection v (p ^ b) :=
    mapTensorPowIso_comp_hom_app_pullbackSections (U := ⊤) (u := φ.inv.app ⊤ t) hr
  refine ⟨a + b, ?_⟩
  rw [pow_add]
  exact exists_mapTensorPowIso_hom_app_eq_tensorPowSection_mul (g ≫ f) (U := ⊤) hv hrv

/-- If sections of positive powers of `l` extend from `Y` to `X` up to powers of `p`, then
`s ^ (p ^ e)` extends for all large `e`, and not only for one. -/
theorem eventually {f : Y ⟶ X} (hf : f.ExtendsSectionsUpToPowers p l) {m : ℕ} (hm : 0 < m)
    {M : InvertibleSheaf X} (hM : LineBundleClass.mk M = l ^ m)
    (s : Γ((pullback f).obj M.obj, ⊤)) :
    ∀ᶠ e in Filter.atTop, ∃ t : Γ(TauCeti.tensorPow M.obj (p ^ e), ⊤),
      ((pullback f).mapTensorPowIso M.obj (p ^ e)).hom.app ⊤ (f.pullbackSections _ ⊤ t) =
        tensorPowSection s (p ^ e) := by
  obtain ⟨a, t, ht⟩ := hf m hm M hM s
  refine Filter.eventually_atTop.mpr ⟨a, fun e he ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add]
  exact exists_mapTensorPowIso_hom_app_eq_tensorPowSection_mul f (U := ⊤) ht
    (f.mapTensorPowIso_hom_app_pullbackSections _ t _)

/-- If `p` is a prime that vanishes on `X`, sections extend up to powers of `p` along a closed
immersion with nilpotent ideal sheaf. -/
theorem of_isNilpotent_ker [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) {i : Y ⟶ X}
    [IsClosedImmersion i] (hi : IsNilpotent i.ker) :
    i.ExtendsSectionsUpToPowers p l := by
  intro m _ M _ s
  obtain ⟨n, hn⟩ := hi
  exact ⟨n, i.exists_pullbackSections_eq_tensorPowSection hX hn
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (M := M.obj) (U := ⊤) s⟩

/-- **Extension to a union.** Let `X` and `Y` cover `Z` with overlap `W`, in the sense that the
rings of functions of the square form a pullback over every open of `Z`; for instance let `X` and
`Y` be closed subschemes with union `Z` and intersection `W`. If sections extend up to powers of `p`
from `W` to `X`, then they do from `Y` to `Z`. -/
theorem of_commSq {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : CommSq i j f g)
    (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
      (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le)) {l : LineBundleClass Z}
    (hi : i.ExtendsSectionsUpToPowers p (LineBundleClass.pullback f l)) :
    g.ExtendsSectionsUpToPowers p l := by
  intro m hm M hM t
  let κ := (pullbackCompIsoOfCommSq h).app M.obj
  have hκ : κ.hom.app ⊤ (κ.inv.app ⊤ (j.pullbackSections _ ⊤ t)) = j.pullbackSections _ ⊤ t :=
    Iso.modules_inv_hom_id_app_apply κ ⊤ _
  -- The restriction of `t` to `W` extends to `X` after passing to a `p ^ e`-th power.
  obtain ⟨e, r, hr⟩ := hi m hm ((InvertibleSheaf.pullback f).obj M)
    (by rw [← LineBundleClass.pullback_mk, hM, LineBundleClass.pullback_pow])
    (κ.inv.app ⊤ (j.pullbackSections _ ⊤ t))
  let φ := (pullback f).mapTensorPowIso M.obj (p ^ e)
  let ψ := (pullback g).mapTensorPowIso M.obj (p ^ e)
  have hφ : φ.hom.app ⊤ (φ.inv.app ⊤ r) = r := Iso.modules_inv_hom_id_app_apply φ ⊤ r
  have hψ (t) : ψ.hom.app ⊤ (ψ.inv.app ⊤ t) = t := Iso.modules_inv_hom_id_app_apply ψ ⊤ t
  -- The extension agrees with the power of `t` on `W`, so the two sections glue.
  have hglue : ((pullbackCompIsoOfCommSq h).hom.app _).app ⊤
      (i.pullbackSections _ ⊤ (φ.inv.app ⊤ r)) =
        j.pullbackSections _ ⊤ (ψ.inv.app ⊤ (tensorPowSection t (p ^ e))) := by
    let θ := (pullback j).mapIso ψ ≪≫ (pullback j).mapTensorPowIso _ (p ^ e)
    -- Both sides correspond to the power of `j^* t` in `(j^* g^* M)^{⊗ p ^ e}`.
    refine Function.LeftInverse.injective (g := θ.inv.app ⊤)
      (Iso.modules_hom_inv_id_app_apply θ ⊤) (Eq.trans (b := tensorPowSection
        (j.pullbackSections _ ⊤ t) (p ^ e)) ?_ ?_)
    · refine (mapTensorPowIso_hom_app_pullbackCompIsoOfCommSq_hom_app h M.obj (p ^ e) _).trans ?_
      have h₁ : ((pullback i).map φ.hom).app ⊤ (i.pullbackSections _ ⊤ (φ.inv.app ⊤ r)) =
          i.pullbackSections _ ⊤ r := (i.pullbackSections_naturality _ ⊤ _ _).trans (congrArg _ hφ)
      refine (congrArg _ ((congrArg _ h₁).trans hr)).trans ?_
      exact (tensorPowMap_app_tensorPowSection _ _ _).trans (congrArg (tensorPowSection · _) hκ)
    · have h₂ : ((pullback j).map ψ.hom).app ⊤ (j.pullbackSections _ ⊤ (ψ.inv.app ⊤
          (tensorPowSection t (p ^ e)))) = j.pullbackSections _ ⊤ (tensorPowSection t (p ^ e)) :=
        (j.pullbackSections_naturality _ ⊤ _ _).trans (congrArg _ (hψ _))
      exact ((congrArg _ h₂).trans (j.mapTensorPowIso_hom_app_pullbackSections _ t _)).symm
  obtain ⟨q, -, hq⟩ := h.exists_pullbackSections_eq hp hglue
  exact ⟨e, q, (congrArg _ hq).trans (hψ _)⟩

end ExtendsSectionsUpToPowers

end AlgebraicGeometry.Scheme.Hom
