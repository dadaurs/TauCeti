/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Frobenius.Basic

/-!
# Pullback of powers of a line bundle along Frobenius roots

Let `X` be a scheme over `𝔽_p` with absolute Frobenius `F`, and `f : P ⟶ X` a morphism with a
`p ^ n`-th root `g`, meaning that `f = g ≫ F^n`. For example `P` may be the perfection of `X`, whose
structure morphism has a `p ^ n`-th root for every `n`. For a line bundle `L` on `X`, the
isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` gives an isomorphism `g^* (L^{⊗ p ^ n}) ≅ f^* L`. This file
constructs it and computes it on sections.

A section `s` of `L^{⊗ p ^ n}` thereby gives a section `t` of `f^* L`, the pullback of `s` along
`g`. It satisfies `t ^ (p ^ n) = f^* s`, so it is a `p ^ n`-th root of the pullback of `s`. This
does not change when `n` is replaced by `n + m` and `s` by `s ^ (p ^ m)`. In the same way a morphism
`L^{⊗ p ^ n} ⟶ M^{⊗ p ^ n}` gives a morphism `f^* L ⟶ f^* M`, whose `p ^ n`-th tensor power is the
pullback of the given morphism along `f`.

These formulas hold for all sections of `L^{⊗ p ^ n}`, not only for powers of sections of `L`. They
are proved by comparing morphisms of sheaves on such powers, which generate `L^{⊗ p ^ n}`
(`AlgebraicGeometry.Scheme.Modules.pullback_tensorPow_hom_ext`). The same method shows that the
isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` commutes with pullback.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackFrobeniusRootIso`: the isomorphism
  `g^* (L^{⊗ p ^ n}) ≅ f^* L` for `f = g ≫ F^n`.
* `AlgebraicGeometry.Scheme.Modules.tensorPowPrimePowIso`: the isomorphism
  `(L^{⊗ p ^ n})^{⊗ p ^ m} ≅ L^{⊗ p ^ (n + m)}`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE`: the
  isomorphism sends `g^* (s ^ (p ^ n))` to `f^* s`.
* `AlgebraicGeometry.Scheme.Modules.tensorPowSection_pullbackFrobeniusRootIso_hom_app`: the
  isomorphism sends `g^* s` to a `p ^ n`-th root of `f^* s`.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_comp_mapTensorPowIso_hom`: the same for morphisms.
* `AlgebraicGeometry.Scheme.Modules.pullbackFrobeniusRootIso_hom_app_tensorPowPrimePowIso`: the
  isomorphisms are compatible with the maps `s ↦ s ^ (p ^ m)`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemmas 3.5 and 3.6.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

variable {X P : Scheme.{u}} {p : ℕ} [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0) (L : X.Modules)
  [SheafOfModules.isInvertible X L] {n : ℕ} {f g : P ⟶ X} (h : g ≫ X.iterateFrobenius p hX n = f)

include h in
/-- If `f = g ≫ F^n`, then `f` and `g` agree on underlying spaces, so they have the same preimages
of opens. -/
private lemma preimage_eq_of_comp_iterateFrobenius (U : X.Opens) : f ⁻¹ᵁ U = g ⁻¹ᵁ U := by
  rw [← h, Scheme.Hom.comp_preimage, iterateFrobenius_preimage]

/-- **Pullback of `L^{⊗ p ^ n}` along a `p ^ n`-th root of `f`.** If `f = g ≫ F^n` for the `n`-fold
absolute Frobenius `F^n` of `X`, then `g^* (L^{⊗ p ^ n}) ≅ g^* (F^n)^* L ≅ f^* L` for every line
bundle `L` on `X`. The isomorphism sends the pullback along `g` of a power `s ^ (p ^ n)` to the
pullback of `s` along `f` (`pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE`). -/
def pullbackFrobeniusRootIso :
    (pullback g).obj (TauCeti.tensorPow L (p ^ n)) ≅ (pullback f).obj L :=
  (pullback g).mapIso (pullbackIterateFrobeniusIso hX L n).symm ≪≫
    (pullbackComp g (X.iterateFrobenius p hX n) ≪≫ pullbackCongr h).app L

/-- The definition of `pullbackFrobeniusRootIso`: on `g^* (F^n)^* L`, identified with
`g^* (L^{⊗ p ^ n})`, it is the comparison `g^* (F^n)^* L ≅ f^* L` of iterated pullbacks. -/
@[reassoc]
theorem pullback_map_pullbackIterateFrobeniusIso_hom_comp_pullbackFrobeniusRootIso_hom :
    (pullback g).map (pullbackIterateFrobeniusIso hX L n).hom ≫
        (pullbackFrobeniusRootIso hX L h).hom =
      (pullbackComp g (X.iterateFrobenius p hX n) ≪≫ pullbackCongr h).hom.app L := by
  rw [pullbackFrobeniusRootIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.app_hom]

/-- For `f = g ≫ F^n`, the isomorphism `g^* (L^{⊗ p ^ n}) ≅ f^* L` sends the pullback along `g` of
the `p ^ n`-th tensor power of a section `s` of `L` to the pullback of `s` along `f`. -/
theorem pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE {U : X.Opens} {V : P.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hV' : V ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    (pullbackFrobeniusRootIso hX L h).hom.app V
        (g.pullbackSectionsLE _ U V hV (tensorPowSection s (p ^ n))) =
      f.pullbackSectionsLE L U V hV' s := by
  simp only [pullbackFrobeniusRootIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
    NatTrans.comp_app, Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality,
    pullbackIterateFrobeniusIso_inv_app_tensorPowSection, Scheme.Hom.pullbackSectionsLE_comp_hom,
    Scheme.Hom.pullbackSectionsLE_congr]

/-- For `f = g ≫ F^n`, the inverse isomorphism `f^* L ≅ g^* (L^{⊗ p ^ n})` sends the pullback along
`f` of a section `s` of `L` to the pullback along `g` of its `p ^ n`-th tensor power. -/
theorem pullbackFrobeniusRootIso_inv_app_pullbackSectionsLE {U : X.Opens} {V : P.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hV' : V ≤ f ⁻¹ᵁ U) (s : Γ(L, U)) :
    (pullbackFrobeniusRootIso hX L h).inv.app V (f.pullbackSectionsLE L U V hV' s) =
      g.pullbackSectionsLE _ U V hV (tensorPowSection s (p ^ n)) := by
  rw [← pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE hX L h hV hV']
  exact Iso.modules_hom_inv_id_app_apply _ _ _

/-- The isomorphism `(F^n)^* L ≅ L^{⊗ p ^ n}` commutes with pullback along a morphism `f : Y ⟶ X`,
under the canonical comparisons `f^* (L^{⊗ p ^ n}) ≅ (f^* L)^{⊗ p ^ n}` and
`f^* (F_X^n)^* ≅ (F_Y^n)^* f^*`. -/
theorem pullback_map_pullbackIterateFrobeniusIso_hom_comp_mapTensorPowIso_hom {Y : Scheme.{u}}
    (f : Y ⟶ X) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    (pullback f).map (pullbackIterateFrobeniusIso hX L n).hom ≫
        ((pullback f).mapTensorPowIso L (p ^ n)).hom =
      (pullbackCompIsoOfCommSq ⟨(iterateFrobenius_naturality hY hX f n).symm⟩).hom.app L ≫
        (pullbackIterateFrobeniusIso hY ((pullback f).obj L) n).hom := by
  rw [← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv]
  refine pullback_tensorPow_hom_ext fun U s ↦ ?_
  have hV : f ⁻¹ᵁ U ≤ Y.iterateFrobenius p hY n ⁻¹ᵁ f ⁻¹ᵁ U :=
    (iterateFrobenius_preimage hY n _).ge
  rw [← Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_naturality,
    pullbackIterateFrobeniusIso_inv_app_tensorPowSection,
    pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE _ L U _ _ (f ⁻¹ᵁ U) le_rfl _ le_rfl hV s,
    pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE,
    Scheme.Hom.presheaf_map_pullbackSectionsLE]

/-- **The isomorphism `g^* (L^{⊗ p ^ n}) ≅ f^* L` extracts `p ^ n`-th roots.** Let `f = g ≫ F^n`,
and let `s` be a section of `L^{⊗ p ^ n}`. The section of `f^* L` corresponding to the pullback of
`s` along `g` has as its `p ^ n`-th tensor power the pullback of `s` along `f`. -/
theorem tensorPowSection_pullbackFrobeniusRootIso_hom_app {U : X.Opens} {V : P.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hV' : V ≤ f ⁻¹ᵁ U) (s : Γ(TauCeti.tensorPow L (p ^ n), U)) :
    tensorPowSection ((pullbackFrobeniusRootIso hX L h).hom.app V (g.pullbackSectionsLE _ U V hV s))
        (p ^ n) =
      ((pullback f).mapTensorPowIso L (p ^ n)).hom.app V (f.pullbackSectionsLE _ U V hV' s) := by
  have hP : (p : Γ(P, ⊤)) = 0 := natCast_eq_zero_of_hom f hX
  have hf : P.iterateFrobenius p hP n ≫ g = f := (iterateFrobenius_naturality hP hX g n).trans h
  -- The map `s ↦ (…) ^ (p ^ n)` on the left hand side is a morphism `Φ`, by the identification of
  -- `p ^ n`-th powers with Frobenius pullbacks on `P`.
  let Φ : (pullback f).obj (TauCeti.tensorPow L (p ^ n)) ⟶
      TauCeti.tensorPow ((pullback f).obj L) (p ^ n) :=
    (pullbackCongr hf.symm).hom.app _ ≫ (pullbackComp (P.iterateFrobenius p hP n) g).inv.app _ ≫
      (pullback _).map (pullbackFrobeniusRootIso hX L h).hom ≫
        (pullbackIterateFrobeniusIso hP ((pullback f).obj L) n).hom
  have hΦ {U : X.Opens} {V : P.Opens} (hV : V ≤ g ⁻¹ᵁ U) (hV' : V ≤ f ⁻¹ᵁ U)
      (s : Γ(TauCeti.tensorPow L (p ^ n), U)) :
      Φ.app V (f.pullbackSectionsLE _ U V hV' s) = tensorPowSection
        ((pullbackFrobeniusRootIso hX L h).hom.app V (g.pullbackSectionsLE _ U V hV s))
          (p ^ n) := by
    have hVP : V ≤ P.iterateFrobenius p hP n ⁻¹ᵁ V := (iterateFrobenius_preimage hP n V).ge
    simp only [Φ, Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Scheme.Hom.pullbackSectionsLE_congr, Scheme.Hom.pullbackSectionsLE_comp g _ U _ V hV hVP,
      Scheme.Hom.pullbackSectionsLE_naturality,
      pullbackIterateFrobeniusIso_hom_app_pullbackSectionsLE, presheaf_map_self]
  -- Both sides agree on the powers of sections of `L`, hence everywhere.
  have key : Φ = ((pullback f).mapTensorPowIso L (p ^ n)).hom := by
    refine pullback_tensorPow_hom_ext fun U s ↦ ?_
    have hV : f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U := (preimage_eq_of_comp_iterateFrobenius hX h U).le
    rw [← Scheme.Hom.pullbackSectionsLE_self, hΦ hV le_rfl,
      pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE hX L h hV le_rfl,
      Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE]
  rw [← key, hΦ hV hV']

/-- Let `f = g ≫ F^n`, and let `φ : L^{⊗ p ^ n} ⟶ M^{⊗ p ^ n}` be a morphism between powers of line
bundles. The pullback of `φ` along `f` is the `p ^ n`-th tensor power of the morphism
`f^* L ⟶ f^* M` that corresponds to the pullback of `φ` along `g`. -/
theorem pullback_map_comp_mapTensorPowIso_hom {M : X.Modules} [SheafOfModules.isInvertible X M]
    (φ : TauCeti.tensorPow L (p ^ n) ⟶ TauCeti.tensorPow M (p ^ n)) :
    (pullback f).map φ ≫ ((pullback f).mapTensorPowIso M (p ^ n)).hom =
      ((pullback f).mapTensorPowIso L (p ^ n)).hom ≫ TauCeti.tensorPowMap
        ((pullbackFrobeniusRootIso hX L h).inv ≫ (pullback g).map φ ≫
          (pullbackFrobeniusRootIso hX M h).hom) (p ^ n) := by
  refine pullback_tensorPow_hom_ext fun U s ↦ ?_
  have hV : f ⁻¹ᵁ U ≤ g ⁻¹ᵁ U := (preimage_eq_of_comp_iterateFrobenius hX h U).le
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [← Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_naturality,
    Scheme.Hom.mapTensorPowIso_hom_app_pullbackSectionsLE,
    ← tensorPowSection_pullbackFrobeniusRootIso_hom_app hX M h hV le_rfl,
    tensorPowMap_app_tensorPowSection]
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackFrobeniusRootIso_inv_app_pullbackSectionsLE hX L h hV le_rfl,
    Scheme.Hom.pullbackSectionsLE_naturality]

/-- The isomorphism `(L^{⊗ p ^ n})^{⊗ p ^ m} ≅ L^{⊗ p ^ (n + m)}` for a line bundle `L` on a scheme
over `𝔽_p`, given by the identification of `p ^ m`-th powers with pullbacks along the `m`-fold
Frobenius. On sections it is `(s ^ (p ^ n)) ^ (p ^ m) ↦ s ^ (p ^ (n + m))`
(`tensorPowPrimePowIso_hom_app_tensorPowSection`). It serves to compare the maps `s ↦ s ^ (p ^ m)`
for varying `m`, also on sections of `L^{⊗ p ^ n}` that are not powers of sections of `L`. -/
def tensorPowPrimePowIso (n m : ℕ) :
    TauCeti.tensorPow (TauCeti.tensorPow L (p ^ n)) (p ^ m) ≅ TauCeti.tensorPow L (p ^ (n + m)) :=
  (pullbackIterateFrobeniusIso hX (TauCeti.tensorPow L (p ^ n)) m).symm ≪≫
    pullbackFrobeniusRootIso hX L (by rw [Nat.add_comm n m, iterateFrobenius_add]) ≪≫
      pullbackIterateFrobeniusIso hX L (n + m)

/-- The value of `tensorPowPrimePowIso` on the `p ^ m`-th power of a section `s` of `L^{⊗ p ^ n}`,
by its definition through the pullback of `s` along the `m`-fold Frobenius. -/
private lemma tensorPowPrimePowIso_hom_app (n m : ℕ) {U : X.Opens}
    (s : Γ(TauCeti.tensorPow L (p ^ n), U)) (h) :
    (tensorPowPrimePowIso hX L n m).hom.app U (tensorPowSection s (p ^ m)) =
      (pullbackIterateFrobeniusIso hX L (n + m)).hom.app U
        ((pullbackFrobeniusRootIso hX L h).hom.app U
          ((X.iterateFrobenius p hX m).pullbackSectionsLE _ U U
            (iterateFrobenius_preimage hX m U).ge s)) := by
  rw [← pullbackIterateFrobeniusIso_inv_app_tensorPowSection]
  -- The value of a composite of morphisms of modules on a section is the iterated value.
  rfl

/-- The isomorphism `(L^{⊗ p ^ n})^{⊗ p ^ m} ≅ L^{⊗ p ^ (n + m)}` sends `(s ^ (p ^ n)) ^ (p ^ m)` to
`s ^ (p ^ (n + m))`. -/
@[simp]
theorem tensorPowPrimePowIso_hom_app_tensorPowSection (n m : ℕ) {U : X.Opens} (s : Γ(L, U)) :
    (tensorPowPrimePowIso hX L n m).hom.app U
        (tensorPowSection (tensorPowSection s (p ^ n)) (p ^ m)) =
      tensorPowSection s (p ^ (n + m)) := by
  rw [tensorPowPrimePowIso_hom_app hX L n m _ (by rw [Nat.add_comm n m, iterateFrobenius_add]),
    pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE hX L _ _
      (iterateFrobenius_preimage hX _ U).ge,
    ← pullbackIterateFrobeniusIso_inv_app_tensorPowSection]
  exact Iso.modules_inv_hom_id_app_apply _ _ _

/-- **The isomorphisms `g^* (L^{⊗ p ^ n}) ≅ f^* L` are compatible with powers.** Let `f = g ≫ F^n`
and `g = g' ≫ F^m`, and let `s` be a section of `L^{⊗ p ^ n}`. The pullback of `s` along `g` and the
pullback along `g'` of `s ^ (p ^ m)`, as a section of `L^{⊗ p ^ (n + m)}`, define the same section
of `f^* L`. -/
theorem pullbackFrobeniusRootIso_hom_app_tensorPowPrimePowIso {n m : ℕ} {f g g' : P ⟶ X}
    (h : g ≫ X.iterateFrobenius p hX n = f) (h' : g' ≫ X.iterateFrobenius p hX m = g)
    (h'' : g' ≫ X.iterateFrobenius p hX (n + m) = f) {U : X.Opens} {V : P.Opens}
    (hV : V ≤ g ⁻¹ᵁ U) (hV' : V ≤ g' ⁻¹ᵁ U) (s : Γ(TauCeti.tensorPow L (p ^ n), U)) :
    (pullbackFrobeniusRootIso hX L h'').hom.app V (g'.pullbackSectionsLE _ U V hV'
        ((tensorPowPrimePowIso hX L n m).hom.app U (tensorPowSection s (p ^ m)))) =
      (pullbackFrobeniusRootIso hX L h).hom.app V (g.pullbackSectionsLE _ U V hV s) := by
  -- The left hand side is the value on the pullback of `s` along `g` of a morphism `Ψ`.
  let Ψ : (pullback g).obj (TauCeti.tensorPow L (p ^ n)) ⟶ (pullback f).obj L :=
    (pullbackFrobeniusRootIso hX (TauCeti.tensorPow L (p ^ n)) h').inv ≫
      (pullback g').map (tensorPowPrimePowIso hX L n m).hom ≫
        (pullbackFrobeniusRootIso hX L h'').hom
  have hΨ {U : X.Opens} {V : P.Opens} (hV : V ≤ g ⁻¹ᵁ U) (hV' : V ≤ g' ⁻¹ᵁ U)
      (s : Γ(TauCeti.tensorPow L (p ^ n), U)) :
      Ψ.app V (g.pullbackSectionsLE _ U V hV s) = (pullbackFrobeniusRootIso hX L h'').hom.app V
        (g'.pullbackSectionsLE _ U V hV'
          ((tensorPowPrimePowIso hX L n m).hom.app U (tensorPowSection s (p ^ m)))) := by
    simp only [Ψ, Hom.comp_app, ConcreteCategory.comp_apply]
    rw [pullbackFrobeniusRootIso_inv_app_pullbackSectionsLE hX _ h' hV' hV,
      Scheme.Hom.pullbackSectionsLE_naturality]
  -- Both sides agree on the powers of sections of `L`, hence everywhere.
  have key : Ψ = (pullbackFrobeniusRootIso hX L h).hom := by
    refine pullback_tensorPow_hom_ext fun U s ↦ ?_
    have hV' : g ⁻¹ᵁ U ≤ g' ⁻¹ᵁ U := (preimage_eq_of_comp_iterateFrobenius hX h' U).le
    have hf : g ⁻¹ᵁ U ≤ f ⁻¹ᵁ U := (preimage_eq_of_comp_iterateFrobenius hX h U).ge
    rw [← Scheme.Hom.pullbackSectionsLE_self, hΨ le_rfl hV',
      tensorPowPrimePowIso_hom_app_tensorPowSection,
      pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE hX L h'' hV' hf,
      pullbackFrobeniusRootIso_hom_app_pullbackSectionsLE hX L h le_rfl hf]
  rw [← hΨ hV hV', key]

/-- For a section `s` of `L^{⊗ p ^ n}`, the `p`-th power of `s ^ (p ^ m)`, viewed as a section of
`L^{⊗ p ^ (n + m)}`, is `s ^ (p ^ (m + 1))` as a section of `L^{⊗ p ^ (n + m + 1)}`. -/
theorem tensorPowPrimePowIso_hom_app_succ (n m : ℕ) {U : X.Opens}
    (s : Γ(TauCeti.tensorPow L (p ^ n), U)) :
    (tensorPowPrimePowIso hX L (n + m) 1).hom.app U (tensorPowSection
      ((tensorPowPrimePowIso hX L n m).hom.app U (tensorPowSection s (p ^ m))) (p ^ 1)) =
      (tensorPowPrimePowIso hX L n (m + 1)).hom.app U (tensorPowSection s (p ^ (m + 1))) := by
  have h : X.iterateFrobenius p hX (m + 1) ≫ X.iterateFrobenius p hX n =
      X.iterateFrobenius p hX (n + (m + 1)) := by rw [← iterateFrobenius_add, Nat.add_comm n]
  have h' : X.iterateFrobenius p hX 1 ≫ X.iterateFrobenius p hX m =
      X.iterateFrobenius p hX (m + 1) := by rw [← iterateFrobenius_add, Nat.add_comm m]
  have h'' : X.iterateFrobenius p hX 1 ≫ X.iterateFrobenius p hX (n + m) =
      X.iterateFrobenius p hX (n + (m + 1)) := by
    rw [← iterateFrobenius_add, Nat.add_comm 1, Nat.add_assoc]
  rw [tensorPowPrimePowIso_hom_app hX L _ _ _ h, tensorPowPrimePowIso_hom_app hX L _ _ _ h'']
  exact congrArg _ (pullbackFrobeniusRootIso_hom_app_tensorPowPrimePowIso hX L h h' h'' _ _ s)

end

end AlgebraicGeometry.Scheme.Modules
