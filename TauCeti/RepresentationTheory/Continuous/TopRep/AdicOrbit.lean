/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.AdicAlgebra
public import TauCeti.RingTheory.AdicCompletion.Filtered
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# Joint continuity from orbits of algebraic elements

Linear operators preserve all powers of the scalar ideal uniformly.
On an adic completion it therefore suffices to check continuity in the
group variable on elements coming from the uncompleted algebra.
-/

public section

namespace TopRep

open Filter Topology

variable {R G M : Type*} [CommRing R] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  (I : Ideal R)

theorem continuous_adic_of_orbits (u : G → Module.End R M)
    (h : ∀ (x : M) (n : ℕ), ∃ y, x - y ∈ I ^ n • (⊤ : Submodule R M) ∧
      @Continuous G M _ (I.adicModuleTopology M) (fun g ↦ u g y)) :
    let _ := I.adicModuleTopology M
    Continuous fun a : G × M ↦ u a.1 a.2 := by
  let _ := I.adicModuleTopology M
  rw [continuous_iff_continuousAt]
  rintro ⟨g, x⟩
  refine (I.hasBasis_nhds_adicModule (u g x)).tendsto_right_iff.mpr fun n _ ↦ ?_
  obtain ⟨y, hy, hc⟩ := h x n
  have h₁ := (I.hasBasis_nhds_adicModule (u g y)).tendsto_right_iff.mp
    ((hc.comp continuous_fst).continuousAt (x := (g, x))) n trivial
  have h₂ := (I.hasBasis_nhds_adicModule x).tendsto_right_iff.mp
    (continuous_snd.continuousAt (x := (g, x))) n trivial
  let N := I ^ n • (⊤ : Submodule R M)
  have hu (a : G) {z : M} (hz : z ∈ N) : u a z ∈ N :=
    Submodule.smul_top_le_comap_smul_top _ (u a) hz
  filter_upwards [h₁, h₂] with a ha hb
  obtain ⟨e, he, heq⟩ := ha
  obtain ⟨b, hb, hbq⟩ := hb
  change u g y + e = u a.1 y at heq
  change x + b = a.2 at hbq
  refine ⟨u a.1 b + u a.1 (x - y) + e - u g (x - y),
    N.sub_mem (N.add_mem (N.add_mem (hu _ hb) (hu _ hy)) he) (hu _ hy), ?_⟩
  change u g x + _ = u a.1 a.2
  rw [← hbq, map_add, map_sub, map_sub, ← heq]
  abel

variable {A : Type*} [Ring A] [Algebra R A]

theorem exists_approx_extendedIdealCompletion (hI : I.FG)
    (x : I.extendedIdealCompletion A) (n : ℕ) :
    ∃ a : A, x - I.extendedIdealToCompletionₐ A a ∈
      I ^ n • (⊤ : Submodule R (I.extendedIdealCompletion A)) := by
  let e := I.extendedIdealCompletionEquiv (A := A)
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I A n y)
  refine ⟨a, ?_⟩
  rw [← Ideal.extendedIdealCompletionEquiv_of]
  change e y - e (AdicCompletion.of I A a) ∈ _
  rw [← map_sub]
  apply Submodule.smul_top_le_comap_smul_top _ e.toLinearMap
  rw [AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, map_sub,
    AdicCompletion.eval_of, sub_eq_zero]
  exact ha.symm

variable [Group G] [t : TopologicalSpace R] (hR : t = I.adicTopology)
  (f : G →* (I.extendedIdealCompletion A →ₐ[R] I.extendedIdealCompletion A))

theorem continuous_completedAdicAction (hI : I.FG)
    (h : ∀ a : A, @Continuous G (I.extendedIdealCompletion A) _
      (I.adicModuleTopology _) (fun g ↦ f g (I.extendedIdealToCompletionₐ A a))) :
    Continuous fun x : G × (adicAlgebraAction I hR f).V ↦
      (adicAlgebraAction I hR f).ρ x.1 x.2 := by
  refine continuous_adic_of_orbits I (fun g ↦ (f g).toLinearMap) fun x n ↦ ?_
  obtain ⟨a, ha⟩ := exists_approx_extendedIdealCompletion I hI x n
  exact ⟨_, ha, h a⟩

end TopRep
