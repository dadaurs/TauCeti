/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Frobenius factors through thickenings

Let `X` be a scheme in characteristic `p` and `J` an ideal sheaf on `X`.  A section of `J` raised
to the power `p ^ e` lies in `J ^ n` whenever `n ≤ p ^ e`, so the `e`-fold absolute Frobenius of
`X` carries the thickening `V(J ^ n)` into `V(J)`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.subschemePowFrobenius`: the morphism
  `V(J ^ n) ⟶ V(J)` induced by the `e`-fold absolute Frobenius of `X`, for `n ≤ p ^ e`.

## Main results

* `AlgebraicGeometry.Scheme.iterateFrobenius_appLE_apply`: the `e`-fold absolute Frobenius raises
  sections over every open to their `p ^ e`-th powers.
* `AlgebraicGeometry.Scheme.IdealSheafData.le_map_pow_iterateFrobenius`: the kernel inequality
  `J ≤ (J ^ n).map (X.iterateFrobenius p hX e)` behind the factorization.
* `AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_comp_subschemeι_eq_iterateFrobenius`:
  there is exactly one `ρ : V(J ^ n) ⟶ V(J)` lying over the `e`-fold absolute Frobenius of `X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.subschemePowFrobenius_naturality`,
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemePowFrobenius_subschemeMap`: the factorization
  is natural in `X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.inclusion_subschemePowFrobenius`,
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemePowFrobenius_inclusion`: composing with the
  inclusion `V(J) ⟶ V(J ^ n)` on either side gives the `e`-fold absolute Frobenius of `V(J)` and
  of `V(J ^ n)`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} {p : ℕ} [Fact p.Prime]

/-- Every absolute Frobenius iterate pulls back every open to itself. -/
theorem iterateFrobenius_preimage (hX : (p : Γ(X, ⊤)) = 0) (e : ℕ) (U : X.Opens) :
    X.iterateFrobenius p hX e ⁻¹ᵁ U = U := by
  ext x
  simp

/-- The `e`-fold absolute Frobenius is the `p ^ e`-th power map on sections: the section over `V`
induced by a section `s` over `U ⊇ V` is the `p ^ e`-th power of the restriction of `s`. -/
theorem iterateFrobenius_appLE_apply (hX : (p : Γ(X, ⊤)) = 0) (e : ℕ) (U V : X.Opens)
    (h : V ≤ X.iterateFrobenius p hX e ⁻¹ᵁ U) (s : Γ(X, U)) :
    (X.iterateFrobenius p hX e).appLE U V h s =
      X.presheaf.map (homOfLE (h.trans (iterateFrobenius_preimage hX e U).le)).op s ^ p ^ e := by
  induction e generalizing s with
  | zero =>
    have key : (X.iterateFrobenius p hX 0).appLE U V h =
        Hom.appLE (𝟙 X) U V (by simpa using h) := by
      simp only [iterateFrobenius_zero]
    rw [key, pow_zero, pow_one, Hom.appLE, Hom.id_app]
    exact congr($(Category.id_comp (X.presheaf.map (homOfLE _).op)) s)
  | succ e ih =>
    have h' : V ≤ X.iterateFrobenius p hX e ⁻¹ᵁ U :=
      (h.trans (iterateFrobenius_preimage hX (e + 1) U).le).trans
        (iterateFrobenius_preimage hX e U).ge
    have key : (X.iterateFrobenius p hX (e + 1)).appLE U V h =
        (X.frobenius p hX).appLE U U (frobenius_preimage hX U).ge ≫
          (X.iterateFrobenius p hX e).appLE U V h' := by
      simp only [iterateFrobenius_succ, Hom.appLE_comp_appLE]
    rw [key, CommRingCat.comp_apply, ih h', frobenius_appLE_apply, map_pow, ← pow_mul,
      pow_succ', ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl

namespace IdealSheafData

/-- The `e`-fold absolute Frobenius sends the closed subscheme cut out by `J ^ n` into the one cut
out by `J`, as soon as `n ≤ p ^ e`: a section of `J` raised to the power `p ^ e` lies in
`J ^ n`. -/
theorem le_map_pow_iterateFrobenius (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData) {n e : ℕ}
    (hn : n ≤ p ^ e) : J ≤ (J ^ n).map (X.iterateFrobenius p hX e) := by
  intro U s hs
  rw [ideal_map_of_isAffineHom, Ideal.mem_comap, Hom.app_eq_appLE,
    iterateFrobenius_appLE_apply, ideal_pow, Pi.pow_apply]
  refine Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow ?_ _)
  exact J.ideal_le_comap_ideal (U := ⟨_, U.property.preimage _⟩) (V := U)
    (iterateFrobenius_preimage hX e U.val).le hs

/-- **Frobenius factors through thickenings.** For `n ≤ p ^ e`, the `e`-fold absolute Frobenius of
a scheme `X` in characteristic `p` restricts to a morphism from the closed subscheme cut out by
`J ^ n` to the one cut out by `J`. -/
noncomputable def subschemePowFrobenius (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData)
    {n e : ℕ} (hn : n ≤ p ^ e) : (J ^ n).subscheme ⟶ J.subscheme :=
  subschemeMap (J ^ n) J (X.iterateFrobenius p hX e) (J.le_map_pow_iterateFrobenius hX hn)

/-- The morphism `V(J ^ n) ⟶ V(J)` induced by Frobenius lies over the `e`-fold absolute Frobenius
of the ambient scheme. -/
@[reassoc (attr := simp)]
theorem subschemePowFrobenius_subschemeι (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData)
    {n e : ℕ} (hn : n ≤ p ^ e) :
    J.subschemePowFrobenius hX hn ≫ J.subschemeι =
      (J ^ n).subschemeι ≫ X.iterateFrobenius p hX e :=
  subschemeMap_subschemeι _ _ _ _

/-- A morphism `V(J ^ n) ⟶ V(J)` lying over the `e`-fold absolute Frobenius of the ambient scheme
is the one induced by Frobenius. -/
theorem eq_subschemePowFrobenius (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData)
    {n e : ℕ} (hn : n ≤ p ^ e) (ρ : (J ^ n).subscheme ⟶ J.subscheme)
    (hρ : ρ ≫ J.subschemeι = (J ^ n).subschemeι ≫ X.iterateFrobenius p hX e) :
    ρ = J.subschemePowFrobenius hX hn := by
  rw [← cancel_mono J.subschemeι, hρ, subschemePowFrobenius_subschemeι]

/-- **Frobenius factors through thickenings.** For `n ≤ p ^ e` there is exactly one morphism
`V(J ^ n) ⟶ V(J)` lying over the `e`-fold absolute Frobenius of the ambient scheme. -/
theorem existsUnique_comp_subschemeι_eq_iterateFrobenius (hX : (p : Γ(X, ⊤)) = 0)
    (J : X.IdealSheafData) {n e : ℕ} (hn : n ≤ p ^ e) :
    ∃! ρ : (J ^ n).subscheme ⟶ J.subscheme,
      ρ ≫ J.subschemeι = (J ^ n).subschemeι ≫ X.iterateFrobenius p hX e :=
  ⟨J.subschemePowFrobenius hX hn, J.subschemePowFrobenius_subschemeι hX hn,
    fun ρ hρ ↦ J.eq_subschemePowFrobenius hX hn ρ hρ⟩

/-- The factorization of Frobenius through thickenings is natural: for `f : X ⟶ Y` and morphisms
`g : V(I) ⟶ V(J)` and `gₙ : V(I ^ n) ⟶ V(J ^ n)` lying over `f`, the square formed with the
morphisms induced by Frobenius commutes. -/
@[reassoc]
theorem subschemePowFrobenius_naturality (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (f : X ⟶ Y) (I : X.IdealSheafData) (J : Y.IdealSheafData) {n e : ℕ} (hn : n ≤ p ^ e)
    (g : I.subscheme ⟶ J.subscheme) (gₙ : (I ^ n).subscheme ⟶ (J ^ n).subscheme)
    (hg : g ≫ J.subschemeι = I.subschemeι ≫ f)
    (hgₙ : gₙ ≫ (J ^ n).subschemeι = (I ^ n).subschemeι ≫ f) :
    I.subschemePowFrobenius hX hn ≫ g = gₙ ≫ J.subschemePowFrobenius hY hn := by
  rw [← cancel_mono J.subschemeι, Category.assoc, hg, subschemePowFrobenius_subschemeι_assoc,
    Category.assoc, subschemePowFrobenius_subschemeι, reassoc_of% hgₙ,
    iterateFrobenius_naturality hX hY]

/-- The factorization of Frobenius through thickenings commutes with the morphisms of closed
subschemes induced by a morphism `f : X ⟶ Y` carrying `V(I)` into `V(J)`. -/
@[reassoc]
theorem subschemePowFrobenius_subschemeMap (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (f : X ⟶ Y) (I : X.IdealSheafData) (J : Y.IdealSheafData) {n e : ℕ} (hn : n ≤ p ^ e)
    (H : J ≤ I.map f) :
    I.subschemePowFrobenius hX hn ≫ subschemeMap I J f H =
      subschemeMap (I ^ n) (J ^ n) f (pow_le_map_pow (le_map_iff_comap_le.mp H) n) ≫
        J.subschemePowFrobenius hY hn :=
  subschemePowFrobenius_naturality hX hY f I J hn _ _ (subschemeMap_subschemeι ..)
    (subschemeMap_subschemeι ..)

/-- Restricted along the inclusion `V(J) ⟶ V(J ^ n)`, the morphism `V(J ^ n) ⟶ V(J)` induced by
Frobenius is the `e`-fold absolute Frobenius of `V(J)`. -/
@[reassoc]
theorem inclusion_subschemePowFrobenius (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData)
    {n e : ℕ} (hn : n ≤ p ^ e) (h : J ^ n ≤ J) :
    inclusion h ≫ J.subschemePowFrobenius hX hn =
      J.subscheme.iterateFrobenius p (natCast_eq_zero_of_hom J.subschemeι hX) e := by
  rw [← cancel_mono J.subschemeι, Category.assoc, subschemePowFrobenius_subschemeι,
    inclusion_subschemeι_assoc, iterateFrobenius_naturality _ hX]

/-- Followed by the inclusion `V(J) ⟶ V(J ^ n)`, the morphism `V(J ^ n) ⟶ V(J)` induced by
Frobenius is the `e`-fold absolute Frobenius of `V(J ^ n)`. -/
@[reassoc]
theorem subschemePowFrobenius_inclusion (hX : (p : Γ(X, ⊤)) = 0) (J : X.IdealSheafData)
    {n e : ℕ} (hn : n ≤ p ^ e) (h : J ^ n ≤ J) :
    J.subschemePowFrobenius hX hn ≫ inclusion h =
      (J ^ n).subscheme.iterateFrobenius p (natCast_eq_zero_of_hom (J ^ n).subschemeι hX) e := by
  rw [← cancel_mono (J ^ n).subschemeι, Category.assoc, inclusion_subschemeι,
    subschemePowFrobenius_subschemeι, iterateFrobenius_naturality _ hX]

end IdealSheafData

end AlgebraicGeometry.Scheme
