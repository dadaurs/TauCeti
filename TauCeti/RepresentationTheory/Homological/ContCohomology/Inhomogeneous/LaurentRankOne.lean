/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.ProcyclicAdic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.LaurentCohomology

/-!
# Vanishing above degree one for a one-dimensional Laurent tower

The integral torus comparison transfers procyclic exactness to the divided
complex of the entire completed tower of roots.
-/

public section

namespace TopRep

open CategoryTheory HomologicalComplex CochainComplex ComplexShape Multiplicative

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [TopologicalSpace k]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : TopRep k G} [T2Space X.V] {I : Ideal k} [IsAdicComplete I X.V]
  (hX : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2)
  (hM : (inferInstance : TopologicalSpace X.V) = I.adicModuleTopology X.V)
  (hI : I.FG) (hp : (p : k) ∈ I)
  (e : ℤ_[p] ≃ₜ G) (he : ∀ x y, e (x + y) = e x * e y)

include hM hI hp he in
theorem exactAt_continuousDecalage_padic [CompactSpace G] [T2Space G]
    {a : k} (ha : IsSMulRegular X.V a) (n : ℤ) (hn : 1 < n) :
    (continuousDecalage hX ha).ExactAt n := by
  let K := continuousInhomogeneousCochains X hX
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ↑(j + 2) := ⟨(n - 2).toNat, by omega⟩
  have hex := (K.extend_exactAt_iff embeddingUpNat (j := j + 2) rfl).mpr
    (exactAt_padic_succ_succ hX hM hI hp e he j)
  apply (exactAt_principalDecalage_iff _).mpr
  intro x
  exact (ModuleCat.isZero_iff_subsingleton.mp hex.isZero_homology).elim _ _

variable (ι : Type) [Fintype ι] [Unique ι]
  {R : Type*} [CommRing R] [t : TopologicalSpace R] [IsTopologicalRing R]
  {ζ : ℕ → R} (hR : t = (Ideal.span {(p : R)}).adicTopology)
  (hζ : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) (hc : ∀ n, ζ (n + 1) ^ p = ζ n)
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [CharZero R] [T2Space R]
  {ξ : R} (hξ : IsPrimitiveRoot ξ p)

local notation "P" => Ideal.span {(p : R)}
local notation "A" => Ideal.extendedIdealCompletion P (AddMonoidAlgebra R (ι → ℤ))

/-- Higher vanishing for the continuous model of the divided one-dimensional torus. -/
theorem laurentTowerDecalage_exactAt_of_unique (n : ℤ) (hn : 1 < n) :
    (laurentTowerDecalage ι hR hζ hc hξ).ExactAt n := by
  have : IsAdicComplete P A :=
    Ideal.isAdicComplete_extendedIdealCompletion P (Submodule.fg_span_singleton _)
  have : T2Space (integralLaurent ι hR).V := Ideal.t2Space_adicModuleTopology (M := A) P
  have : IsAdicComplete P (integralLaurent ι hR).V := inferInstanceAs (IsAdicComplete P A)
  let E : ℤ_[p] ≃ₜ Multiplicative (ι → ℤ_[p]) :=
    (Homeomorph.funUnique ι ℤ_[p]).symm.trans
      { toEquiv := ofAdd, continuous_toFun := continuous_ofAdd,
        continuous_invFun := continuous_toAdd }
  rw [exactAt_iff_isZero_homology, (laurentTowerDecalageIso ι hR hζ hc hξ n).isZero_iff]
  exact (exactAt_continuousDecalage_padic (continuous_integralLaurent ι hR)
    (I := P) rfl (Submodule.fg_span_singleton _) (Ideal.subset_span (Set.mem_singleton _))
    E (fun _ _ ↦ rfl) (integralLaurent_regular ι hR hξ) n hn).isZero_homology

end TopRep
