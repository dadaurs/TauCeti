/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Extending integer lattice homomorphisms to pro-p targets

Every abstract homomorphism from a finite free abelian group into a profinite
pro-p group extends uniquely over the p-adic lattice. The target may be
noncommutative, as occurs for semidirect products arising from group actions.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative
open scoped IsMulCommutative

variable (p : ℕ) [Fact p.Prime] (ι : Type*)

/-- The coordinatewise dense map from the abstract lattice to the p-adic lattice. -/
def padicLatticeCast : Multiplicative (ι → ℤ) →* Multiplicative (ι → ℤ_[p]) :=
  MonoidHom.mk' (fun a ↦ ofAdd (fun i ↦ (a.toAdd i : ℤ_[p]))) fun a b ↦ by
    apply toAdd.injective
    ext i
    simp

@[simp]
theorem padicLatticeCast_apply (a : Multiplicative (ι → ℤ)) (i : ι) :
    (padicLatticeCast p ι a).toAdd i = a.toAdd i := (rfl)

theorem denseRange_padicLatticeCast : DenseRange (padicLatticeCast p ι) := by
  have hd := DenseRange.piMap (ι := ι) (X := fun _ ↦ ℤ) (Y := fun _ ↦ ℤ_[p])
    (f := fun _ ↦ Int.cast) (fun _ ↦ PadicInt.denseRange_intCast)
  exact fun x ↦ hd x.toAdd

variable {p ι} {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [TotallyDisconnectedSpace E] [T2Space E] [Finite ι]

theorem existsUnique_padicLattice_extension (hE : IsProP p E)
    (u : Multiplicative (ι → ℤ) →* E) :
    ∃! v : Multiplicative (ι → ℤ_[p]) →ₜ* E, ∀ a, v (padicLatticeCast p ι a) = u a := by
  classical
  let := Fintype.ofFinite ι
  have : IsMulCommutative u.range := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := u.rangeRestrict_surjective a
    obtain ⟨y, rfl⟩ := u.rangeRestrict_surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  let S := u.range.topologicalClosure
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    u.range.isClosed_topologicalClosure.isCompact
  let hS := hE.subgroup S
  let w : Multiplicative (ι → ℤ) →* S :=
    u.codRestrict S (fun x ↦ u.range.le_topologicalClosure ⟨x, rfl⟩)
  let a : ι → S := fun i ↦ w (ofAdd (Pi.single i 1))
  let v : Multiplicative (ι → ℤ_[p]) →ₜ* S :=
    { toFun x := ∏ i, hS.padicPow (a i) (x.toAdd i)
      map_one' := by simp
      map_mul' x y := by
        simp only [toAdd_mul, Pi.add_apply, hS.padicPow_add, Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ fun i _ ↦ hS.continuous_padicPow.comp
        (show Continuous (fun x : Multiplicative (ι → ℤ_[p]) ↦ (x.toAdd i, a i)) from
          ((continuous_apply i).comp continuous_toAdd).prodMk continuous_const) }
  let j : S →ₜ* E := ⟨S.subtype, continuous_subtypeVal⟩
  have hv (x) : v (padicLatticeCast p ι x) = w x := by
    change ∏ i, hS.padicPow (w (ofAdd (Pi.single i 1))) (x.toAdd i : ℤ_[p]) = w x
    simp only [hS.padicPow_intCast, ← map_zpow, ← map_prod]
    congr 1
    apply toAdd.injective
    ext i
    simp [toAdd_prod, Finset.sum_apply, Pi.single_apply]
  refine ⟨j.comp v, fun x ↦ congrArg j (hv x), fun f hf ↦ ?_⟩
  apply DFunLike.ext'
  apply (denseRange_padicLatticeCast p ι).equalizer f.continuous (j.comp v).continuous
  exact funext fun x ↦ (hf x).trans (congrArg j (hv x)).symm

end TauCeti.ContCohomology
