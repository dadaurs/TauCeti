/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.BaseChange
public import TauCeti.RingTheory.Grassmannian.ValuationRing

/-!
# Points of the Grassmannian over a product of rings

Let `R` be a commutative ring which is the product of a family of `R`-algebras `S i`, possibly
infinite, and let `M` be a finite `R`-module. This file glues points of the Grassmannians of
`S i ⊗[R] M` over the `S i` to a point of the Grassmannian of `M` over `R`, if the `S i` are local
rings. The quotient by the glued point is the product of the given quotients, which are free of the
same rank `k`. The map from `M` to this product is surjective because `M` is finite; it need not be
so for other modules.

If the factors are valuation rings `V i` with fields of fractions `K i`, a family of points over
the `K i` extends to a point over `R`. This is the algebraic content of the valuative criterion of
properness for the Grassmannian, for products of valuation rings.

## Main results

* `Module.Grassmannian.exists_forall_baseChange_eq_of_isLocalRing`: points over the factors of a
  product of local rings come from a point over the product.
* `Module.Grassmannian.exists_forall_baseChange_eq_of_valuationRing`: points over the fraction
  fields of the factors of a product of valuation rings come from a point over the product.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), §3 and §7, for the use of products of valuation rings.
* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor.
-/

public section

universe w

open TensorProduct

namespace Module.Grassmannian

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
  {k : ℕ} {ι : Type*}

/-- Surjective linear maps from a finite module over a product of rings `S i` to `S i`-modules are
jointly surjective. -/
private theorem surjective_pi_of_surjective {S T : ι → Type*} [∀ i, CommRing (S i)]
    [∀ i, Algebra R (S i)] [∀ i, AddCommGroup (T i)] [∀ i, Module R (T i)] [∀ i, Module (S i) (T i)]
    [∀ i, IsScalarTower R (S i) (T i)]
    (hS : Function.Surjective (RingHom.pi fun i ↦ algebraMap R (S i))) {f : ∀ i, M →ₗ[R] T i}
    (hf : ∀ i, Function.Surjective (f i)) : Function.Surjective (LinearMap.pi f) := by
  intro y
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  choose m hm using fun i ↦ hf i (y i)
  -- Write preimages of the `y i` in the generators `v`, and glue the coefficients.
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun R).1
    (hv.ge (Submodule.mem_top (x := m i)))
  choose r hr using fun l ↦ hS fun i ↦ algebraMap R (S i) (c i l)
  refine ⟨∑ l, r l • v l, funext fun i ↦ ?_⟩
  rw [LinearMap.pi_apply, ← hm, ← hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h : algebraMap R (S i) (r l) = algebraMap R (S i) (c i l) := congrFun (hr l) i
  rw [map_smul, map_smul, ← algebraMap_smul (S i) (r l), h, algebraMap_smul]

/-- **Points over the factors of a product of local rings glue.** Let `R` be the product of a family
of local `R`-algebras `S i`, and let `M` be a finite `R`-module. For every family of points
`N i ∈ G(k, S i ⊗[R] M; S i)` there is a point of `G(k, M; R)` with base changes `N i`. -/
theorem exists_forall_baseChange_eq_of_isLocalRing {S : ι → Type w} [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] [∀ i, Algebra R (S i)]
    (hS : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (S i)))
    (N : ∀ i, G(k, S i ⊗[R] M; S i)) :
    ∃ N₀ : G(k, M; R), ∀ i, N₀.baseChange (S i) = N i := by
  have hsurj (i : ι) : Function.Surjective (algebraMap R (S i)) := fun s ↦ by
    classical
    obtain ⟨r, hr⟩ := hS.2 (Pi.single i s)
    exact ⟨r, (congrFun hr i).trans (Pi.single_eq_same i s)⟩
  -- The quotients by the `N i` are free of rank `k`, so their product is `Rᵏ`.
  have (i : ι) : Module.Free (S i) ((S i ⊗[R] M) ⧸ (N i).toSubmodule) :=
    Module.free_of_flat_of_isLocalRing
  let b (i : ι) : ((S i ⊗[R] M) ⧸ (N i).toSubmodule) ≃ₗ[S i] (Fin k → S i) :=
    (Module.finBasisOfFinrankEq _ _ (by
      simpa using (N i).rankAtStalk_eq (IsLocalRing.closedPoint (S i)))).equivFun
  let e : (∀ i, Fin k → S i) ≃ₗ[R] (Fin k → R) :=
    (Equiv.piComm _).toLinearEquiv ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ ≪≫ₗ (LinearEquiv.piCongrRight fun _ ↦
      LinearEquiv.ofBijective (LinearMap.pi fun i ↦ Algebra.linearMap R (S i)) hS).symm
  let f (i : ι) : M →ₗ[R] (Fin k → S i) :=
    ((b i).toLinearMap ∘ₗ (N i).toSubmodule.mkQ).restrictScalars R ∘ₗ TensorProduct.mk R (S i) M 1
  have hf : Function.Surjective (e.toLinearMap ∘ₗ LinearMap.pi f) :=
    e.surjective.comp <| surjective_pi_of_surjective hS.2 fun i ↦
      ((b i).surjective.comp (Submodule.mkQ_surjective _)).comp
        (TensorProduct.mk_surjective _ _ _ (hsurj i))
  refine ⟨ofSurjective _ hf fun p ↦ ?_, fun i ↦ eq_of_le ?_⟩
  · have := p.nontrivial
    simp
  · rw [toSubmodule_baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rw [toSubmodule_ofSurjective, SetLike.mem_coe, LinearMap.mem_ker] at hm
    have h : f i m = 0 := congrFun (e.map_eq_zero_iff.1 hm) i
    simpa [f] using h

/-- **Points over the fraction fields of a product of valuation rings extend.** Let `R` be the
product of a family of valuation rings `V i` with fields of fractions `K i`, and let `M` be a finite
`R`-module. For every family of points `N i ∈ G(k, K i ⊗[R] M; K i)` there is a point of
`G(k, M; R)` with base changes `N i`. -/
theorem exists_forall_baseChange_eq_of_valuationRing {V K : ι → Type w} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, CommRing (K i)] [∀ i, Algebra R (V i)]
    [∀ i, Algebra R (K i)] [∀ i, Algebra (V i) (K i)] [∀ i, IsScalarTower R (V i) (K i)]
    [∀ i, IsFractionRing (V i) (K i)]
    (hV : Function.Bijective (RingHom.pi fun i ↦ algebraMap R (V i)))
    (N : ∀ i, G(k, K i ⊗[R] M; K i)) :
    ∃ N₀ : G(k, M; R), ∀ i, N₀.baseChange (K i) = N i := by
  choose N' hN' using fun i ↦
    letI := IsFractionRing.toField (V i) (K := K i)
    exists_map_eq_of_valuationRing (V := V i) (N i)
  obtain ⟨N₀, hN₀⟩ := exists_forall_baseChange_eq_of_isLocalRing hV N'
  exact ⟨N₀, fun i ↦ by
    rw [← map_baseChange (IsScalarTower.toAlgHom R (V i) (K i)), hN₀, hN']⟩

end Module.Grassmannian
