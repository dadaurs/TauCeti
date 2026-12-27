/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.WeightDecalage
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Splitting off nonintegral weights after décalage

If a representation splits into an integral part and a completed sum of nontrivial
prime-power weight spaces, projection to and inclusion of the integral part are
quasi-isomorphisms after décalage by a primitive prime-order root minus one.
-/

public section

namespace TopRep

open CategoryTheory ComplexShape HomologicalComplex CochainComplex

universe u v w

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {A B X : TopRep.{max v w} k G} {a : k}
  (hA : Continuous fun q : G × A.V ↦ A.ρ q.1 q.2)
  (hB : Continuous fun q : G × B.V ↦ B.ρ q.1 q.2)
  (ha : IsSMulRegular A.V a) (hb : IsSMulRegular B.V a)

/-- The map of principal décalage complexes induced by a coefficient homomorphism. -/
noncomputable abbrev continuousDecalageMap (u : A ⟶ B) :=
  principalDecalageMap (regular_continuousCochains_extend hA ha)
    (regular_continuousCochains_extend hB hb)
    (extendMap (continuousInhomogeneousCochainsMap A B (.id G) u hA hB) embeddingUpNat)

private theorem coeff_apply (u : A ⟶ B) (n : ℕ) (c : C(Fin n → G, A.V)) (g : Fin n → G) :
    ((continuousInhomogeneousCochainsMap A B (.id G) u hA hB).f n).hom c g = u.hom (c g) :=
  continuousInhomogeneousCochainsMap_f_apply (.id G) u hA hB n c g

/-- A split inclusion with a complement having acyclic décalage induces a
quasi-isomorphism after décalage, as does its projection. -/
theorem quasiIso_continuousDecalageMap_of_split
    (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (hx : IsSMulRegular X.V a)
    (u : A ⟶ B) (v : B ⟶ A) (s : B ⟶ X) (t : X ⟶ B)
    (hu : ∀ x, v.hom (u.hom x) = x)
    (hv : ∀ y, u.hom (v.hom y) + t.hom (s.hom y) = y)
    (hc : (principalDecalage ((continuousInhomogeneousCochains X hX).extend embeddingUpNat) a
      (regular_continuousCochains_extend hX hx)).Acyclic) :
    QuasiIso (continuousDecalageMap hA hB ha hb u) ∧
      QuasiIso (continuousDecalageMap hB hA hb ha v) := by
  let U := continuousDecalageMap hA hB ha hb u
  let V := continuousDecalageMap hB hA hb ha v
  let S := continuousDecalageMap hB hX hb hx s
  let T := continuousDecalageMap hX hB hx hb t
  have left : U ≫ V = 𝟙 _ := by
    unfold U V continuousDecalageMap
    rw [← principalDecalageMap_comp, ← extendMap_comp]
    conv_rhs => rw [← principalDecalageMap_id (regular_continuousCochains_extend hA ha)]
    congr 1
    rw [← extendMap_id]
    congr 1
    ext n c g
    simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      id_f, ModuleCat.hom_id, LinearMap.id_apply]
    exact (coeff_apply hB hA v n _ g).trans
      ((congrArg v.hom (coeff_apply hA hB u n c g)).trans (hu (c g)))
  have right : V ≫ U + S ≫ T = 𝟙 _ := by
    have eq : continuousInhomogeneousCochainsMap B A (.id G) v hB hA ≫
        continuousInhomogeneousCochainsMap A B (.id G) u hA hB +
        continuousInhomogeneousCochainsMap B X (.id G) s hB hX ≫
        continuousInhomogeneousCochainsMap X B (.id G) t hX hB = 𝟙 _ := by
      ext n c g
      simp only [add_f_apply, ModuleCat.hom_add, LinearMap.add_apply, add_apply,
        comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        id_f, ModuleCat.hom_id, LinearMap.id_apply]
      exact (congrArg₂ (· + ·)
        ((coeff_apply hA hB u n _ g).trans (congrArg u.hom (coeff_apply hB hA v n c g)))
        ((coeff_apply hX hB t n _ g).trans (congrArg t.hom (coeff_apply hB hX s n c g)))).trans
        (hv (c g))
    have he := congrArg (fun f ↦ extendMap f embeddingUpNat) eq
    rw [extendMap_add, extendMap_comp, extendMap_comp, extendMap_id] at he
    unfold V U S T continuousDecalageMap
    rw [← principalDecalageMap_comp, ← principalDecalageMap_comp]
    ext i : 1
    let K := (continuousInhomogeneousCochains B hB).extend embeddingUpNat
    rw [← cancel_mono (principalDecalageι K a (regular_continuousCochains_extend hB hb) i),
      add_f_apply, Preadditive.add_comp, principalDecalageMap_f_comp_principalDecalageι,
      principalDecalageMap_f_comp_principalDecalageι, ← Preadditive.comp_add, ← add_f_apply,
      he, id_f, id_f, Category.comp_id, Category.id_comp]
  have h₁ (n : ℤ) : homologyMap U n ≫ homologyMap V n = 𝟙 _ := by
    rw [← homologyMap_comp, left, homologyMap_id]
  have h₂ (n : ℤ) : homologyMap V n ≫ homologyMap U n = 𝟙 _ := by
    have hz := (exactAt_iff_isZero_homology _ _).mp (hc n)
    have hn := congrArg (fun f ↦ homologyMap f n) right
    rw [homologyMap_add, homologyMap_comp, homologyMap_comp, hz.eq_of_tgt (homologyMap S n) 0,
      Limits.zero_comp, add_zero, homologyMap_id] at hn
    exact hn
  exact ⟨⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ⟨_, h₁ n, h₂ n⟩⟩,
    ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ⟨_, h₂ n, h₁ n⟩⟩⟩

/-- Integral-part comparison for a split coefficient representation with a completed
nonintegral part. The scalar order and central direction may depend on the weight.
The two maps are induced by the given inclusion and retraction on coefficients. -/
theorem quasiIso_continuousDecalageMap_of_prime_power_weights
    [IsDomain k] [CompactSpace G] {J : Type*} {Y : J → TopRep.{max v w} k G}
    [∀ j, T2Space (Y j).V] {π : ∀ j, X ⟶ Y j} {l : ℕ} (hl : l.Prime)
    {ζ : k} (hζ : IsPrimitiveRoot ζ l)
    (h : IsAdicSum (l : k) π) (hr : ∀ j, IsSMulRegular (Y j).V (l : k))
    (hY : ∀ j, Continuous fun q : G × (Y j).V ↦ (Y j).ρ q.1 q.2)
    (hw : ∀ j, ∃ (g : G) (r : k) (n : ℕ), (∀ z, Commute g z) ∧
      (∀ x, (Y j).ρ g x = r • x) ∧ r ^ (l ^ n) = 1 ∧ r ≠ 1)
    (h₁ : IsSMulRegular A.V (ζ - 1)) (h₂ : IsSMulRegular B.V (ζ - 1))
    (u : A ⟶ B) (v : B ⟶ A) (s : B ⟶ X) (t : X ⟶ B)
    (hu : ∀ x, v.hom (u.hom x) = x)
    (hv : ∀ y, u.hom (v.hom y) + t.hom (s.hom y) = y) :
    QuasiIso (continuousDecalageMap hA hB h₁ h₂ u) ∧
      QuasiIso (continuousDecalageMap hB hA h₂ h₁ v) :=
  quasiIso_continuousDecalageMap_of_split hA hB h₁ h₂ (h.continuous_action hY)
    (h.regular_of_dvd_pow hr (e := 1) (by rw [pow_one]; exact hζ.sub_one_dvd_natCast hl.one_lt))
    u v s t hu hv (h.acyclic_decalage_prime_power_weights hr hY hl hζ dvd_rfl hw)

end TopRep
