/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# The topological abelian extension attached to a symmetric cocycle

For a trivial action, twisting multiplication on the product by a symmetric
two-cocycle gives a topological abelian group. The cocycle need not be normalized.
Any continuous homomorphic section of the projection gives a continuous primitive.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {G M : Type*} [CommGroup G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] (ht : ∀ (g : G) (m : M), g • m = m)
  (z : Z2 G M) (hs : ∀ g h, z.val (g, h) = z.val (h, g))

/-- The abelian group law twisted by a symmetric continuous two-cocycle. -/
@[instance_reducible]
def symmetricExtensionGroup : CommGroup (M × G) where
  mul a b := (a.1 + b.1 + z.val (a.2, b.2), a.2 * b.2)
  one := (-z.val (1, 1), 1)
  inv a := (-a.1 - z.val (a.2⁻¹, a.2) - z.val (1, 1), a.2⁻¹)
  mul_assoc a b c := by
    refine Prod.ext ?_ (mul_assoc _ _ _)
    have e := (mem_Z2_iff.mp z.property).2 a.2 b.2 c.2
    rw [ht] at e
    change a.1 + b.1 + z.val (a.2, b.2) + c.1 + z.val (a.2 * b.2, c.2) =
      a.1 + (b.1 + c.1 + z.val (b.2, c.2)) + z.val (a.2, b.2 * c.2)
    rw [eq_sub_of_add_eq e]
    abel
  one_mul a := by
    refine Prod.ext ?_ (one_mul _)
    change -z.val (1, 1) + a.1 + z.val (1, a.2) = a.1
    rw [map_one_fst_of_mem_Z2 z.property a.2]
    abel
  mul_one a := by
    refine Prod.ext ?_ (mul_one _)
    change a.1 + -z.val (1, 1) + z.val (a.2, 1) = a.1
    rw [hs a.2, map_one_fst_of_mem_Z2 z.property a.2]
    abel
  inv_mul_cancel a := by
    refine Prod.ext ?_ (inv_mul_cancel _)
    change -a.1 - z.val (a.2⁻¹, a.2) - z.val (1, 1) + a.1 + z.val (a.2⁻¹, a.2) =
      -z.val (1, 1)
    abel
  mul_comm a b := by
    refine Prod.ext ?_ (mul_comm _ _)
    change a.1 + b.1 + z.val (a.2, b.2) = b.1 + a.1 + z.val (b.2, a.2)
    rw [hs, add_comm a.1]


variable [IsTopologicalGroup G]

theorem symmetricExtension_topological :
    letI := symmetricExtensionGroup ht z hs
    IsTopologicalGroup (M × G) := by
  let := symmetricExtensionGroup ht z hs
  have hc := (mem_Z2_iff.mp z.property).1
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · change Continuous fun q : (M × G) × M × G ↦
      (q.1.1 + q.2.1 + z.val (q.1.2, q.2.2), q.1.2 * q.2.2)
    fun_prop
  · change Continuous fun a : M × G ↦
      (-a.1 - z.val (a.2⁻¹, a.2) - z.val (1, 1), a.2⁻¹)
    fun_prop

/-- Project the twisted product to the original group. -/
def symmetricExtensionProjection :
    letI := symmetricExtensionGroup ht z hs
    M × G →ₜ* G :=
  letI := symmetricExtensionGroup ht z hs
  { toFun := Prod.snd
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_snd }

omit [IsTopologicalGroup G] in
theorem symmetricExtensionProjection_surjective :
    Function.Surjective (symmetricExtensionProjection ht z hs) :=
  fun g ↦ ⟨(0, g), rfl⟩

variable [ContinuousSMul G M]

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem H2pi_eq_zero_of_section :
    letI := symmetricExtensionGroup ht z hs
    ∀ s : G →ₜ* M × G, (symmetricExtensionProjection ht z hs).comp s =
      ContinuousMonoidHom.id G → (z : H2 G M) = 0 := by
  let := symmetricExtensionGroup ht z hs
  intro s e
  apply H2pi_eq_zero_iff.mpr
  refine mem_B2_iff'.mpr ⟨fun g ↦ -(s g).1, (continuous_fst.comp s.continuous).neg, ?_⟩
  intro g h
  have he (a : G) : (s a).2 = a := DFunLike.congr_fun e a
  simp only [ht, map_mul]
  change -(s h).1 - -((s g).1 + (s h).1 + z.val ((s g).2, (s h).2)) + -(s g).1 =
    z.val (g, h)
  rw [he, he]
  abel

end TauCeti.ContCohomology
