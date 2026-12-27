/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.PadicPrimitive
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Comparing continuous and abstract first cohomology of p-adic lattices

Restriction to the ordinary integer lattice is an additive equivalence on
crossed homomorphisms for compact pro-p coefficients. It identifies the
principal crossed homomorphisms, hence also gives an equivalence on first
cohomology. The coefficient comparison permits any ring of scalars.
-/

public noncomputable section

universe u v

namespace TauCeti.ContCohomology

open _root_.groupCohomology

variable {p : ℕ} [Fact p.Prime] {ι k : Type u} [Finite ι] [CommRing k]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [T2Space M]
  [DistribMulAction (Multiplicative (ι → ℤ_[p])) M]
  [ContinuousSMul (Multiplicative (ι → ℤ_[p])) M]
  (hM : IsProP p (Multiplicative M))
  {A : Rep k (Multiplicative (ι → ℤ))} (e : M ≃+ A)
  (he : ∀ g m, e (padicLatticeCast p ι g • m) = A.ρ g (e m))

local notation "f" => padicLatticeCast p ι

/-- Restriction of continuous crossed homomorphisms to the dense integer lattice. -/
def padicLatticeZ1Restriction :
    Z1 (Multiplicative (ι → ℤ_[p])) M ≃+ cocycles₁ A := by
  let r : Z1 (Multiplicative (ι → ℤ_[p])) M →+ cocycles₁ A :=
    { toFun := fun z ↦ ⟨fun g ↦ e (z.val (f g)), by
        refine (mem_cocycles₁_iff _).mpr fun g h ↦ ?_
        simp only [map_mul, (mem_Z1_iff.mp z.property).2 (f g) (f h), map_add, he]⟩
      map_zero' := Subtype.ext (funext fun _ ↦ map_zero e)
      map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add e _ _) }
  refine AddEquiv.ofBijective r ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · apply Subtype.ext
    refine (denseRange_padicLatticeCast p ι).equalizer
      (mem_Z1_iff.mp a.property).1 (mem_Z1_iff.mp b.property).1 ?_
    exact funext fun g ↦ e.injective (congrFun (congrArg Subtype.val hab) g)
  · have hc (g h) : e.symm (c (g * h)) = f g • e.symm (c h) + e.symm (c g) := by
      apply e.injective
      rw [map_add, he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
        (mem_cocycles₁_iff c).mp c.property]
    obtain ⟨z, hz, -⟩ := existsUnique_continuous_crossed hM (fun g ↦ e.symm (c g)) hc
    refine ⟨z, Subtype.ext (funext fun g ↦ ?_)⟩
    change e (z.val (f g)) = c g
    rw [hz, e.apply_symm_apply]

@[simp]
theorem padicLatticeZ1Restriction_apply (z : Z1 (Multiplicative (ι → ℤ_[p])) M)
    (g : Multiplicative (ι → ℤ)) :
    padicLatticeZ1Restriction hM e he z g = e (z.val (f g)) := (rfl)

/-- Restriction computes continuous first cohomology via the abstract lattice. -/
def padicLatticeH1Restriction :
    H1 (Multiplicative (ι → ℤ_[p])) M ≃+ groupCohomology A 1 := by
  let r := padicLatticeZ1Restriction hM e he
  let q := (H1π A).hom.toAddMonoidHom.comp r.toAddMonoidHom
  have hq : Function.Surjective q := by
    intro x
    refine H1_induction_on x fun c ↦ ⟨r.symm c, ?_⟩
    exact congrArg (H1π A) (r.apply_symm_apply c)
  refine QuotientAddGroup.liftEquiv _ hq ?_
  ext z
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
  change z.val ∈ B1 _ _ ↔ H1π A (r z) = 0
  rw [mem_B1_iff, H1π_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨e m, funext fun g ↦ ?_⟩
    change A.ρ g (e m) - e m = e (z.val (f g))
    rw [← hm, map_sub, he]
  · rintro ⟨m, hm⟩
    refine ⟨e.symm m, ?_⟩
    have h : (fun g ↦ g • e.symm m - e.symm m) = z.val := by
      refine (denseRange_padicLatticeCast p ι).equalizer
        ((continuous_id.smul continuous_const).sub continuous_const)
        (mem_Z1_iff.mp z.property).1 ?_
      funext g
      apply e.injective
      change e (f g • e.symm m - e.symm m) = e (z.val (f g))
      rw [map_sub, he, e.apply_symm_apply]
      exact congrFun hm g
    exact congrFun h

@[simp]
theorem padicLatticeH1Restriction_mk (z : Z1 (Multiplicative (ι → ℤ_[p])) M) :
    padicLatticeH1Restriction hM e he z = H1π A (padicLatticeZ1Restriction hM e he z) := (rfl)

end TauCeti.ContCohomology
