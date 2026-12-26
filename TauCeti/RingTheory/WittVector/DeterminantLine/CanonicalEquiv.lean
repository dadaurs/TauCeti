/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.DeterminantLine.Existence
import TauCeti.RingTheory.Perfect.Basic

/-!
# The canonical isomorphism of determinant lines over Witt vectors

Let `A` be a perfect ring with `p = 0` and `Q` a module over `W(A)`. Any two Demazure filtrations
`F` and `G` of `Q` for the ideal `(p)`, possibly of different types, have a unique canonical
isomorphism of their determinant lines
(`TauCeti.WittVector.existsUnique_isCanonicalDetLineEquiv`). This file gives it the name
`TauCeti.WittVector.canonicalDetLineEquiv` and records that these isomorphisms satisfy the cocycle
condition and commute with base change. So the determinant line of `Q` can be treated as independent
of the filtration, also in families.

## Main declarations

* `TauCeti.WittVector.canonicalDetLineEquiv hA hI F G`: the canonical isomorphism.
* `TauCeti.WittVector.IsCanonicalDetLineEquiv.eq_canonicalDetLineEquiv`: it is the only one.
* `TauCeti.WittVector.canonicalDetLineEquiv_self`,
  `TauCeti.WittVector.canonicalDetLineEquiv_canonicalDetLineEquiv`: the cocycle condition.
* `TauCeti.WittVector.canonicalDetLineEquiv_detLineBaseChangeEquiv`: base change.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 6.11 and 8.8.
-/

public section

open Finset TensorProduct

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A] [PerfectRing A p]
  {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q] [Module (WittVector p A) Q]
  {κ κ' κ'' : Type*} [Fintype κ] [Fintype κ'] [Fintype κ''] {μ : κ → ℕ} {ν : κ' → ℕ} {ξ : κ'' → ℕ}

local notation "𝕎" => WittVector p

/-- **The canonical isomorphism** of the determinant lines of two Demazure filtrations of a
`W(A)`-module for the ideal `(p)`, for a perfect ring `A` with `p = 0`. -/
noncomputable def canonicalDetLineEquiv (hA : (p : A) = 0) (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) :
    F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine :=
  (existsUnique_isCanonicalDetLineEquiv hA hI F G).choose

variable (hA : (p : A) = 0) (hI : I = Ideal.span {(p : WittVector p A)})
  (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) (H : I.DemazureFiltration ξ Q)

/-- The canonical isomorphism is canonical. -/
theorem isCanonicalDetLineEquiv_canonicalDetLineEquiv :
    IsCanonicalDetLineEquiv hI F G (canonicalDetLineEquiv hA hI F G) :=
  (existsUnique_isCanonicalDetLineEquiv hA hI F G).choose_spec.1

variable {hI F G} in
/-- An isomorphism which is canonical is the canonical isomorphism. -/
theorem IsCanonicalDetLineEquiv.eq_canonicalDetLineEquiv
    {e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine} (he : IsCanonicalDetLineEquiv hI F G e) :
    e = canonicalDetLineEquiv hA hI F G :=
  he.eq hA (isCanonicalDetLineEquiv_canonicalDetLineEquiv hA hI F G)

/-- The canonical isomorphism of the determinant line of `F` with itself is the identity. -/
@[simp]
theorem canonicalDetLineEquiv_self (x : F.detLine) : canonicalDetLineEquiv hA hI F F x = x :=
  congr($((IsCanonicalDetLineEquiv.refl hI F).eq_canonicalDetLineEquiv hA) x).symm

/-- **The cocycle condition**: the canonical isomorphisms of the determinant lines of three
filtrations compose. -/
@[simp]
theorem canonicalDetLineEquiv_canonicalDetLineEquiv (x : F.detLine) :
    canonicalDetLineEquiv hA hI G H (canonicalDetLineEquiv hA hI F G x) =
      canonicalDetLineEquiv hA hI F H x :=
  congr($(((isCanonicalDetLineEquiv_canonicalDetLineEquiv hA hI F G).trans
    (isCanonicalDetLineEquiv_canonicalDetLineEquiv hA hI G H)).eq_canonicalDetLineEquiv hA) x)

section BaseChange

/-- For a perfect ring `B` with `p = 0` and the ideal `I = (p)` of `W(A)`, the map
`W(B) ⊗ I → W(B) ⊗ W(A)` is injective. This is
`TauCeti.WittVector.lTensor_subtype_injective_of_eq_span_p`, as `B` is reduced. -/
theorem lTensor_subtype_injective_of_perfectRing {A : Type*} [CommRing A] {I : Ideal (𝕎 A)}
    (hI : I = Ideal.span {(p : 𝕎 A)}) {B : Type*} [CommRing B] [PerfectRing B p]
    (hB : (p : B) = 0) [Algebra (𝕎 A) (𝕎 B)] :
    Function.Injective (I.subtype.lTensor (𝕎 B)) :=
  have := isReduced_of_perfectRing_of_natCast_eq_zero hB
  lTensor_subtype_injective_of_eq_span_p hI B

variable {B : Type u} [CommRing B] [PerfectRing B p] (hB : (p : B) = 0)
  [Algebra (WittVector p A) (WittVector p B)] {J : Ideal (WittVector p B)}
  (hJ : J = Ideal.span {(p : WittVector p B)})
  [Algebra (WittVector p A ⧸ I) (WittVector p B ⧸ J)]
  [IsScalarTower (WittVector p A) (WittVector p A ⧸ I) (WittVector p B ⧸ J)]
  {Q' : Type*} [AddCommGroup Q'] [Module (WittVector p B) Q'] {f : A →+* B}
  (halg : algebraMap (WittVector p A) (WittVector p B) = WittVector.map f)
  {F G} {ε : WittVector p B ⊗[WittVector p A] Q ≃ₗ[WittVector p B] Q'}
  {F' : J.DemazureFiltration μ Q'} {G' : J.DemazureFiltration ν Q'}
  (hF' : ∀ i ≤ univ.sup μ, ((F.N i).baseChange (WittVector p B)).map ε.toLinearMap = F'.N i)
  (hG' : ∀ i ≤ univ.sup ν, ((G.N i).baseChange (WittVector p B)).map ε.toLinearMap = G'.N i)

include halg in
/-- **Canonical isomorphisms commute with base change.** Let `A → B` be a homomorphism of perfect
rings with `p = 0`, and let `F'` and `G'` be filtrations of `Q' ≃ W(B) ⊗ Q` whose steps are the base
changes of those of `F` and `G`. The canonical isomorphism for `F'` and `G'` is the base change of
that for `F` and `G`. -/
theorem canonicalDetLineEquiv_detLineBaseChangeEquiv (x : F.detLine) :
    canonicalDetLineEquiv hB hJ F' G' (Ideal.Filtration.detLineBaseChangeEquiv ε hF'
        (fun i _ ↦ F.lTensor_subtype_N_injective
          (lTensor_subtype_injective_of_perfectRing hI hB) i) (1 ⊗ₜ x)) =
      Ideal.Filtration.detLineBaseChangeEquiv ε hG'
        (fun i _ ↦ G.lTensor_subtype_N_injective
          (lTensor_subtype_injective_of_perfectRing hI hB) i)
          (1 ⊗ₜ canonicalDetLineEquiv hA hI F G x) := by
  have hinj := lTensor_subtype_injective_of_perfectRing hI hB
  let eF := Ideal.Filtration.detLineBaseChangeEquiv ε hF'
    (fun i _ ↦ F.lTensor_subtype_N_injective hinj i)
  let eG := Ideal.Filtration.detLineBaseChangeEquiv ε hG'
    (fun i _ ↦ G.lTensor_subtype_N_injective hinj i)
  let e : F'.detLine ≃ₗ[𝕎 B ⧸ J] G'.detLine := eF.symm ≪≫ₗ
    (canonicalDetLineEquiv hA hI F G).baseChange (𝕎 A ⧸ I) (𝕎 B ⧸ J) _ _ ≪≫ₗ eG
  have he (x) : e (eF (1 ⊗ₜ x)) = eG (1 ⊗ₜ canonicalDetLineEquiv hA hI F G x) := by simp [e]
  have := (isCanonicalDetLineEquiv_canonicalDetLineEquiv hA hI F
    G).of_forall_detLineBaseChangeEquiv halg hinj hF' hG' (hJ := hJ) he
  exact congr($(this.eq_canonicalDetLineEquiv hB) _).symm.trans (he x)

end BaseChange

end TauCeti.WittVector
