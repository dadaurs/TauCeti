/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.SquareTwist

/-!
# Relative Frobenius for a completed square over perfect rings

Suppose a square exhibits `B` as the completed scalar extension
of `S` along `R → A`. Endomorphisms of all four vertices commute
with this square and are invertible on `R` and `S`. The induced
Frobenius square on `A → B` is again a completed square on H⁰.

The pairing is extended with the inverse endomorphism of `S`.
To prove the full scalar law it suffices first to test it on
elements of `S` and then to use uniqueness a second time.
-/

public noncomputable section

open CategoryTheory ModuleCat

universe w u

namespace TauCeti.IsCompleteSquare

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {i : R →+* A} {j : S →+* B} {k : R →+* S} {f : A →+* B}
  {I : Ideal A} {h : f.comp i = j.comp k} (hs : IsCompleteSquare I h)
  [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {φ : A →+* A} {ψ : B →+* B} (hr : I ≤ (I.map φ).radical)
  (hf : f.comp φ = ψ.comp f) (σ : S ≃+* S)
  (hj : ∀ s : S, ψ (j s) = j (σ s)) {Z : ModuleCat.{u} B}
  (hz : IsDerivedComplete I ((restrictScalars f).obj Z))

omit [HasDerivedCategory (ModuleCat A)] in
include hs hz in
private theorem ext_scalar (g g' : B →+ Z)
    (hg : ∀ a b, g (f a * b) = f a • g b)
    (hg' : ∀ a b, g' (f a * b) = f a • g' b)
    (he : ∀ s, g (j s) = g' (j s)) : g = g' := by
  let u : viaRing f →ₗ[A] (restrictScalars f).obj Z :=
    { toFun := g
      map_add' := map_add g
      map_smul' := hg }
  let v : viaRing f →ₗ[A] (restrictScalars f).obj Z :=
    { toFun := g'
      map_add' := map_add g'
      map_smul' := hg' }
  exact AddMonoidHom.ext fun b ↦ LinearMap.congr_fun (hs.ext hz u v he) b

include hs hr hz in
private theorem scalar_from_base (g : B →+ Z)
    (hg : ∀ a b, g (f (φ a) * b) = f a • g b)
    (hl : ∀ (s : S) (x : A), g (f x * j (σ s)) = j s • g (f x))
    (s : S) (b : B) : g (j (σ s) * b) = j s • g b := by
  let u : B →+ Z := g.comp (AddMonoidHom.mulLeft (j (σ s)))
  let v : B →+ Z := j s • g
  have he : u = v := by
    refine hs.ext_twist hr hz u v ?_ ?_ ?_
    · intro a y
      change g (j (σ s) * (f (φ a) * y)) = f a • g (j (σ s) * y)
      rw [mul_left_comm, hg]
    · intro a y
      change j s • g (f (φ a) * y) = f a • j s • g y
      rw [hg, smul_comm]
    · intro t x
      obtain ⟨t, rfl⟩ := σ.surjective t
      change g (j (σ s) * (f x * j (σ t))) = j s • g (f x * j (σ t))
      rw [mul_left_comm, ← map_mul j, ← map_mul σ, hl, hl, map_mul, mul_smul]
  exact DFunLike.congr_fun he b

include hs hr hz hf hj in
theorem scalar_of_base (g : B →+ Z)
    (hg : ∀ a b, g (f (φ a) * b) = f a • g b)
    (hl : ∀ (s : S) (x : A), g (f x * j (σ s)) = j s • g (f x))
    (b y : B) : g (ψ b * y) = b • g y := by
  let u : B →+ Z := g.comp ((AddMonoidHom.mulRight y).comp ψ.toAddMonoidHom)
  let v : B →+ Z := { toFun := fun b ↦ b • g y
                      map_zero' := zero_smul _ _
                      map_add' := fun _ _ ↦ add_smul _ _ _ }
  have he : u = v := by
    refine hs.ext_scalar hz u v ?_ ?_ ?_
    · intro a c
      change g (ψ (f a * c) * y) = f a • g (ψ c * y)
      rw [map_mul ψ, mul_assoc, ← show f (φ a) = ψ (f a) from RingHom.congr_fun hf a, hg]
    · exact fun a c ↦ mul_smul (f a) c (g y)
    · intro s
      change g (ψ (j s) * y) = j s • g y
      rw [hj, hs.scalar_from_base hr σ hz g hg hl]
  exact DFunLike.congr_fun he b

variable (hinv : ∀ r, ∃ t, φ (i t) = i r ∧ σ (k t) = k r)

omit [HasDerivedCategory (ModuleCat A)] in
include h hinv in
private theorem balanced_pairing (g : viaRing φ ⟶ (restrictScalars f).obj Z) :
    ∃ l : S →+ (viaRing φ →ₗ[A] (restrictScalars f).obj Z),
      (∀ r s (x : A), l (k r * s) x = l s (x * i r)) ∧
        ∀ (s : S) (x : A), l (σ s) x = j s • (show Z from g x) := by
  let l : S →+ (viaRing φ →ₗ[A] (restrictScalars f).obj Z) :=
    { toFun := fun s ↦
        { toFun := fun x ↦ j (σ.symm s) • (show Z from g x)
          map_add' := fun x y ↦ by
            change j (σ.symm s) • (show Z from g.hom (x + y)) = _
            rw [map_add]
            exact smul_add (j (σ.symm s)) (show Z from g x) (show Z from g y)
          map_smul' := fun a x ↦ by
            change j (σ.symm s) • (show Z from g.hom (a • x)) = _
            rw [map_smul]
            exact smul_comm (j (σ.symm s)) (f a) (show Z from g x) }
      map_zero' := by
        apply LinearMap.ext
        intro x
        change j (σ.symm 0) • (show Z from g x) = (0 : Z)
        rw [map_zero, map_zero, zero_smul]
      map_add' := fun s t ↦ by
        apply LinearMap.ext
        intro x
        change j (σ.symm (s + t)) • (show Z from g x) =
          j (σ.symm s) • (show Z from g x) + j (σ.symm t) • (show Z from g x)
        rw [map_add, map_add, add_smul] }
  refine ⟨l, ?_, ?_⟩
  · intro r s x
    obtain ⟨t, ht, ht'⟩ := hinv r
    have he : g (x * i r) = f (i t) • (show Z from g x) := by
      rw [mul_comm, ← ht]
      exact map_smul g.hom (i t) (show viaRing φ from x)
    change j (σ.symm (k r * s)) • (show Z from g x) =
      j (σ.symm s) • (show Z from g (x * i r))
    rw [← ht', map_mul, σ.symm_apply_apply, map_mul, mul_smul, he,
      show f (i t) = j (k t) from RingHom.congr_fun h t, smul_comm]
  · intro s x
    change j (σ.symm (σ s)) • (show Z from g x) = _
    rw [σ.symm_apply_apply]

include hs hr hf hj hinv hz in
private theorem lift_frobenius (g : viaRing φ ⟶ (restrictScalars f).obj Z) :
    ∃ u : viaRing ψ ⟶ Z, ∀ x : A, u (f x) = g x := by
  obtain ⟨l, hl, he⟩ := balanced_pairing (h := h) σ hinv g
  obtain ⟨v, hv, hv'⟩ := hs.lift_twist hr hz l hl
  have he' (x : A) : v (f x) = g x := by
    have hx : v (f x * j (σ 1)) = j 1 • (show Z from g x) :=
      (hv' (σ 1) x).trans (he 1 x)
    rw [map_one, map_one, mul_one] at hx
    exact hx.trans (one_smul B (show Z from g x))
  have ha (s : S) (x : A) : v (f x * j (σ s)) = j s • v (f x) := by
    rw [he']
    exact (hv' (σ s) x).trans (he s x)
  refine ⟨ModuleCat.ofHom (X := viaRing ψ) (Y := Z)
    { toFun := v
      map_add' := map_add v
      map_smul' := hs.scalar_of_base hr hf σ hj hz v hv ha }, he'⟩

include hs hr hf hj hz in
private theorem ext_frobenius (u v : viaRing ψ ⟶ Z)
    (he : ∀ x : A, u (f x) = v (f x)) : u = v := by
  have law (w : viaRing ψ ⟶ Z) (a : A) (b : B) :
      w (f (φ a) * b) = f a • w b := by
    rw [show f (φ a) = ψ (f a) from RingHom.congr_fun hf a]
    exact map_smul w.hom (f a) (show viaRing ψ from b)
  have hs' (w : viaRing ψ ⟶ Z) (s : S) (x : A) :
      w (f x * j (σ s)) = j s • w (f x) := by
    rw [← hj, mul_comm]
    exact map_smul w.hom (j s) (show viaRing ψ from f x)
  have hh : (show B →+ Z from u.hom.toAddMonoidHom) = v.hom.toAddMonoidHom := by
    apply hs.ext_twist hr hz _ _ (law u) (law v)
    intro s x
    obtain ⟨t, rfl⟩ := σ.surjective s
    exact (hs' u t x).trans ((congrArg (j t • ·) (he x)).trans (hs' v t x).symm)
  ext b
  exact DFunLike.congr_fun hh b

include hs hr hj hinv in
/-- Base change from automorphisms makes the relative Frobenius square
a completed scalar extension square. -/
theorem frobenius {J : Ideal B} (hc : I.map f ≤ J) :
    IsCompleteSquare J hf.symm := by
  intro Z hZ
  have hz := IsDerivedComplete.restrict f hc hZ
  constructor
  · intro u v he
    apply hs.ext_frobenius hr hf σ hj hz
    intro x
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x
  · intro g
    obtain ⟨u, hu⟩ := hs.lift_frobenius hr hf σ hj hz hinv g
    refine ⟨u, ?_⟩
    ext x
    exact hu x

end TauCeti.IsCompleteSquare
