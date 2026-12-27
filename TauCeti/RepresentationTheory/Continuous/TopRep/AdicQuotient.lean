/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import Mathlib.RingTheory.AdicCompletion.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Module

/-!
# Reductions of a representation modulo ideal powers

For a representation with the adic topology, reduction modulo powers
of the ideal gives a tower of discrete representations. Joint continuity
passes to every reduction.
-/

public noncomputable section

namespace TopRep.AdicQuotient

open CategoryTheory Limits Topology

variable {R G : Type*} [CommRing R] [TopologicalSpace R] [Monoid G]
  (I : Ideal R) (X : TopRep R G)

local notation "W" n => (I ^ (n : ℕ) • (⊤ : Submodule R X.V))

theorem stable (n : ℕ) (g : G) (x : X.V) (hx : x ∈ W n) : X.ρ g x ∈ W n :=
  Submodule.smul_top_le_comap_smul_top (I ^ n) (X.ρ g).toLinearMap hx

/-- Reduction modulo the n-th ideal power. -/
abbrev obj (n : ℕ) := quotient X (W n) (stable I X n)

/-- The canonical equivariant quotient map. -/
abbrev proj (n : ℕ) : X ⟶ obj I X n := quotientπ X (W n) (stable I X n)

variable (ht : inferInstanceAs (TopologicalSpace X.V) = I.adicModuleTopology X.V)

include ht in
theorem discrete (n : ℕ) : DiscreteTopology (obj I X n).V := by
  apply discreteTopology_quotient
  apply (W n).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  have h : (↑(W n) : Set X.V) ∈ 𝓝 (0 : X.V) := by
    rw [ht]
    exact I.hasBasis_nhds_zero_adicModule.mem_of_mem (i := n) trivial
  exact h

include ht in
theorem continuous_action [TopologicalSpace G]
    (h : Continuous fun q : G × X.V ↦ X.ρ q.1 q.2) (n : ℕ) :
    Continuous fun q : G × (obj I X n).V ↦ (obj I X n).ρ q.1 q.2 := by
  have := discrete I X ht n
  have hs := quotientπ_surjective X (W n) (stable I X n)
  have hc : Continuous (Function.surjInv hs) := continuous_of_discreteTopology
  refine ((proj I X n).hom.continuous.comp
    (h.comp (continuous_fst.prodMk (hc.comp continuous_snd)))).congr ?_
  intro q
  exact (hom_comm_apply (proj I X n) q.1 _).trans
    (congrArg ((obj I X n).ρ q.1) (Function.surjInv_eq hs q.2))

/-- The reduction from level n to level m. -/
def map {m n : ℕ} (h : m ≤ n) : obj I X n ⟶ obj I X m :=
  ofHom
    { toContinuousLinearMap := ⟨Submodule.factorPow I X.V h, by
        have := discrete I X ht n
        exact continuous_of_discreteTopology⟩
      isIntertwining' g := by
        apply ContinuousLinearMap.ext
        intro x
        obtain ⟨y, rfl⟩ := quotientπ_surjective X (W n) (stable I X n) x
        change Submodule.factorPow I X.V h ((obj I X n).ρ g ((proj I X n).hom y)) =
          (obj I X m).ρ g (Submodule.factorPow I X.V h ((proj I X n).hom y))
        rw [← hom_comm_apply, show Submodule.factorPow I X.V h ((proj I X n).hom y) =
            (proj I X m).hom y by rw [quotientπ_apply, quotientπ_apply]; rfl,
          ← hom_comm_apply, quotientπ_apply, quotientπ_apply]
        rfl }

theorem map_apply {m n : ℕ} (h : m ≤ n) (x : (obj I X n).V) :
    (map I X ht h).hom x = Submodule.factorPow I X.V h x := by rfl

/-- The tower of reductions. -/
abbrev diagram : ℕᵒᵖ ⥤ TopRep R G where
  obj i := obj I X i.unop
  map u := map I X ht (leOfHom u.unop)
  map_id i := by
    ext x
    obtain ⟨y, rfl⟩ := quotientπ_surjective X (W i.unop) (stable I X i.unop) x
    rw [quotientπ_apply]
    rfl
  map_comp {i j k} u v := by
    ext x
    obtain ⟨y, rfl⟩ := quotientπ_surjective X (W i.unop) (stable I X i.unop) x
    rw [quotientπ_apply]
    rfl

/-- The cone of quotient maps. -/
abbrev cone : Cone (diagram I X ht) where
  pt := X
  π :=
    { app i := proj I X i.unop
      naturality i j u := by
        ext x
        change (proj I X j.unop).hom x = (map I X ht (leOfHom u.unop)).hom
          ((proj I X i.unop).hom x)
        rw [quotientπ_apply, quotientπ_apply]
        rfl }

theorem killed {p e : ℕ} (hp : (p : R) ^ e ∈ I) (n : ℕ) (x : (obj I X n).V) :
    p ^ (e * n) • x = 0 := by
  obtain ⟨y, rfl⟩ := quotientπ_surjective X (W n) (stable I X n) x
  rw [quotientπ_apply, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow, pow_mul,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) Submodule.mem_top

end TopRep.AdicQuotient
