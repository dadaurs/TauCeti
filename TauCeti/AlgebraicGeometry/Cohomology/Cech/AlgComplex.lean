/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.IsPerfectClosure
public import TauCeti.Topology.Sheaves.Cech.AlgComplex

import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Perfect.IsPRadical.Basic
import TauCeti.RingTheory.Perfect.IsPRadical.Pi

/-!
# Pullback of the augmented Čech complex of the structure sheaf

Let `g : X' ⟶ X` be a morphism of schemes and `U` a family of opens of `X`. Let `L` be the augmented
Čech complex `0 → A → ∏ Γ(X, U i) → ⋯` of the structure sheaf of `X` for the family `U`, where the
ring `A` maps to the functions on an open which contains all `U i`, and let `L'` be such a complex
for the family of the opens `g⁻¹ (U i)` of `X'` and a ring `A'`. A homomorphism `t : A → A'` over
the pullback of functions gives a homomorphism of complexes of rings `L → L'`, which is the pullback
of functions in each coordinate.

This is used for a point of `X` with values in a ring `V`, where `L'` is a complex over `V`, and for
the perfection `X^perf ⟶ X`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.cechPullback`: the homomorphisms of rings `L → L'`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.cechPullback_algebraMap`,
  `AlgebraicGeometry.Scheme.Hom.cechPullback_d`: they are compatible with the structures of algebras
  over `A` and `A'` and with the differentials.
* `AlgebraicGeometry.Scheme.Hom.isPRadical_cechPullback`: they are `p`-radical if the pullback of
  functions is, on `A` and on the finite intersections of the opens `U i`.
* `AlgebraicGeometry.Scheme.Hom.comap_cechPullback_cechIdeal`: the inverse images of the ideals
  `TauCeti.Topology.cechIdeal`.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.Topology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X X' : Scheme.{u}} (g : X' ⟶ X)

/-- The inverse image of opens under a morphism of schemes commutes with finite intersections. -/
@[simp]
theorem preimage_iInf {κ : Type*} [Finite κ] (U : κ → X.Opens) :
    g ⁻¹ᵁ ⨅ k, U k = ⨅ k, g ⁻¹ᵁ U k := by
  cases nonempty_fintype κ
  simpa only [Finset.inf_univ_eq_iInf] using g.preimage_finset_inf .univ U

section Definition

variable {W : X.Opens} {W' : X'.Opens} {A A' : Type u} [CommRing A] [CommRing A']
  (r : A →+* Γ(X, W)) (r' : A' →+* Γ(X', W')) {ι : Type u} (U : ι → X.Opens) (hU : ∀ i, U i ≤ W)
  (hU' : ∀ i, g ⁻¹ᵁ U i ≤ W') (t : A →+* A')

/-- The pullback of the augmented Čech complex of the structure sheaf of `X` for the family `U`
along `g : X' ⟶ X`, as homomorphisms of rings to the terms of the augmented Čech complex of `X'` for
the family of the opens `g ⁻¹ᵁ U i`. It is a given homomorphism `t` in degree `1`, and the pullback
of functions in each coordinate of the Čech cochains. -/
def cechPullback : ∀ n, (cechAlgComplex r U hU).K n →+*
      (cechAlgComplex r' (fun i ↦ g ⁻¹ᵁ U i) hU').K n
  | 0 => RingHom.id PUnit
  | 1 => t
  | m + 2 => (CechCochain.equivPi r' _ hU' m).symm.toRingHom.comp <| RingHom.pi fun σ ↦
      (g.appLE (⨅ k, U (σ k)) (⨅ k, g ⁻¹ᵁ U (σ k)) (g.preimage_iInf _).ge).hom.comp <|
        (Pi.evalRingHom (fun σ : Fin (m + 1) → ι ↦ Γ(X, ⨅ k, U (σ k))) σ).comp
          (CechCochain.equivPi r U hU m).toRingHom

@[simp]
theorem cechPullback_one : g.cechPullback r r' U hU hU' t 1 = t := (rfl)

/-- The coordinates of the pullback of a Čech cochain are the pullbacks of its coordinates. -/
@[simp]
theorem equivPi_cechPullback (m : ℕ) (x : CechCochain r U hU m) (σ : Fin (m + 1) → ι) :
    CechCochain.equivPi r' _ hU' m (g.cechPullback r r' U hU hU' t (m + 2) x) σ =
      g.appLE (⨅ k, U (σ k)) (⨅ k, g ⁻¹ᵁ U (σ k)) (g.preimage_iInf _).ge
        (CechCochain.equivPi r U hU m x σ) :=
  congr_fun ((CechCochain.equivPi r' (fun i ↦ g ⁻¹ᵁ U i) hU' m).apply_symm_apply _) σ

end Definition

variable {W : X.Opens} {W' : X'.Opens} {A A' : Type u} [CommRing A] [CommRing A']
  {r : A →+* Γ(X, W)} {r' : A' →+* Γ(X', W')} {ι : Type u} (U : ι → X.Opens) (hU : ∀ i, U i ≤ W)
  (hU' : ∀ i, g ⁻¹ᵁ U i ≤ W') {t : A →+* A'}

/-! ### Compatibility with the structure of a complex of algebras -/

section Differential

variable {hW : W' ≤ g ⁻¹ᵁ W} (ht : r'.comp t = (g.appLE W W' hW).hom.comp r)

include ht

/-- If `t : A → A'` lies over the pullback of functions, then the pullback of the augmented Čech
complex is compatible with the structures of algebras over `A` and `A'`. -/
theorem cechPullback_algebraMap (n : ℕ) (a : A) :
    g.cechPullback r r' U hU hU' t n (algebraMap A _ a) = algebraMap A' _ (t a) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    refine CechCochain.ext fun σ ↦ ?_
    have h : r' (t a) = g.appLE W W' hW (r a) := congr($ht a)
    rw [equivPi_cechPullback, CechCochain.equivPi_algebraMap, CechCochain.equivPi_algebraMap, h,
      ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, g.map_appLE, g.appLE_map]

/-- If `t : A → A'` lies over the pullback of functions, then the pullback of the augmented Čech
complex commutes with the differentials. -/
theorem cechPullback_d (n : ℕ) (x : (cechAlgComplex r U hU).K n) :
    g.cechPullback r r' U hU hU' t (n + 1) ((cechAlgComplex r U hU).d n x) =
      (cechAlgComplex r' (fun i ↦ g ⁻¹ᵁ U i) hU').d n (g.cechPullback r r' U hU hU' t n x) := by
  match n with
  | 0 => exact (map_zero _).trans (map_zero _).symm
  | 1 => exact g.cechPullback_algebraMap U hU hU' ht 2 x
  | m + 2 =>
    refine CechCochain.ext fun σ ↦ (equivPi_cechPullback ..).trans ?_
    dsimp only
    rw [CechCochain.equivPi_d_apply, CechCochain.equivPi_d_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, equivPi_cechPullback, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      g.map_appLE, g.appLE_map]
    -- the two sides differ by `(σ ∘ j.succAbove) k = σ (j.succAbove k)`
    rfl

end Differential

/-! ### `p`-radical pullbacks -/

/-- Being `p`-radical is invariant under isomorphisms of the source and of the target. -/
private theorem isPRadical_symm_comp_comp {K K' L L' : Type*} [CommRing K] [CommRing K']
    [CommRing L] [CommRing L'] (e : K ≃+* K') (e' : L ≃+* L') {φ : K' →+* L'} {p : ℕ}
    (_ : IsPRadical φ p) : IsPRadical (e'.symm.toRingHom.comp (φ.comp e.toRingHom)) p :=
  have : IsPRadical e.toRingHom p := .of_bijective e.bijective
  have : IsPRadical e'.symm.toRingHom p := .of_bijective e'.symm.bijective
  have := IsPRadical.trans e.toRingHom φ p
  IsPRadical.trans _ e'.symm.toRingHom p

/-- For a finite family of opens, the pullback of the augmented Čech complex is `p`-radical in each
degree if the homomorphism `t` and the pullback of functions on the intersections of members of the
family are `p`-radical. -/
theorem isPRadical_cechPullback [Finite ι] {p : ℕ} [IsPRadical t p]
    (h : ∀ (m : ℕ) (σ : Fin (m + 1) → ι), IsPRadical (g.app (⨅ k, U (σ k))).hom p) (n : ℕ) :
    IsPRadical (g.cechPullback r r' U hU hU' t n) p := by
  match n with
  | 0 => exact IsPRadical.of_id PUnit p
  | 1 => assumption
  | m + 2 =>
    have (σ : Fin (m + 1) → ι) : IsPRadical
        (g.appLE (⨅ k, U (σ k)) (⨅ k, g ⁻¹ᵁ U (σ k)) (g.preimage_iInf _).ge).hom p := by
      generalize_proofs hσ
      revert hσ
      rw [← g.preimage_iInf]
      intro hσ
      rw [g.appLE_eq_app]
      exact h m σ
    exact isPRadical_symm_comp_comp (CechCochain.equivPi r U hU m)
      (CechCochain.equivPi r' (fun i ↦ g ⁻¹ᵁ U i) hU' m) <| .pi
        (K := fun σ : Fin (m + 1) → ι ↦ Γ(X, ⨅ k, U (σ k)))
        (L := fun σ : Fin (m + 1) → ι ↦ Γ(X', ⨅ k, g ⁻¹ᵁ U (σ k)))
        (fun σ ↦ (g.appLE (⨅ k, U (σ k)) (⨅ k, g ⁻¹ᵁ U (σ k)) (g.preimage_iInf _).ge).hom) p

/-! ### Ideals -/

/-- The inverse image of an ideal of the augmented Čech complex of `X'` under the pullback along `g`
is given by the inverse images of the ideals in the coordinates. -/
theorem comap_cechPullback_cechIdeal {I : Ideal A} {J : ∀ V : X.Opens, Ideal Γ(X, V)}
    {I' : Ideal A'} {J' : ∀ V : X'.Opens, Ideal Γ(X', V)} (hI : I'.comap t = I)
    (hJ : ∀ (m : ℕ) (σ : Fin (m + 1) → ι), (J' (⨅ k, g ⁻¹ᵁ U (σ k))).comap
      (g.appLE (⨅ k, U (σ k)) (⨅ k, g ⁻¹ᵁ U (σ k)) (g.preimage_iInf _).ge).hom = J (⨅ k, U (σ k)))
    (n : ℕ) : (cechIdeal r' (fun i ↦ g ⁻¹ᵁ U i) hU' I' J' n).comap
      (g.cechPullback r r' U hU hU' t n) = cechIdeal r U hU I J n := by
  match n with
  | 0 => rw [cechIdeal_zero, cechIdeal_zero, Ideal.comap_top]
  | 1 => rw [cechIdeal_one, cechIdeal_one, cechPullback_one, hI]
  | m + 2 =>
    ext x
    rw [Ideal.mem_comap, mem_cechIdeal_add_two, mem_cechIdeal_add_two]
    refine forall_congr' fun σ ↦ ?_
    rw [equivPi_cechPullback, ← hJ, Ideal.mem_comap]

end AlgebraicGeometry.Scheme.Hom
