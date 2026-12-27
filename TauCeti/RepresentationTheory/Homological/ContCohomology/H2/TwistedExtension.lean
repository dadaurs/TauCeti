/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Topological group extension of a continuous two-cocycle

Twisting the semidirect product by a continuous two-cocycle gives a group on
the product space. Continuous primitives are equivalent to continuous sections
which are group homomorphisms. No normalization or triviality of the action is needed.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] (z : Z2 G M)

/-- The extension law attached to an unnormalized cocycle. -/
@[instance_reducible]
def twistedExtensionGroup : Group (M × G) where
  mul a b := (a.1 + a.2 • b.1 + z.val (a.2, b.2), a.2 * b.2)
  one := (-z.val (1, 1), 1)
  inv a := (-(a.2⁻¹ • a.1) - z.val (a.2⁻¹, a.2) - z.val (1, 1), a.2⁻¹)
  mul_assoc a b c := by
    refine Prod.ext ?_ (mul_assoc _ _ _)
    have e := (mem_Z2_iff.mp z.property).2 a.2 b.2 c.2
    change a.1 + a.2 • b.1 + z.val (a.2, b.2) + (a.2 * b.2) • c.1 +
      z.val (a.2 * b.2, c.2) =
        a.1 + a.2 • (b.1 + b.2 • c.1 + z.val (b.2, c.2)) + z.val (a.2, b.2 * c.2)
    rw [eq_sub_of_add_eq e, mul_smul, smul_add, smul_add]
    abel
  one_mul a := by
    refine Prod.ext ?_ (one_mul _)
    change -z.val (1, 1) + (1 : G) • a.1 + z.val (1, a.2) = a.1
    rw [one_smul, map_one_fst_of_mem_Z2 z.property a.2]
    abel
  mul_one a := by
    refine Prod.ext ?_ (mul_one _)
    change a.1 + a.2 • -z.val (1, 1) + z.val (a.2, 1) = a.1
    rw [smul_neg, map_one_snd_of_mem_Z2 z.property a.2]
    abel
  inv_mul_cancel a := by
    refine Prod.ext ?_ (inv_mul_cancel _)
    change -(a.2⁻¹ • a.1) - z.val (a.2⁻¹, a.2) - z.val (1, 1) +
      a.2⁻¹ • a.1 + z.val (a.2⁻¹, a.2) = -z.val (1, 1)
    abel

theorem twistedExtension_mul (x y : M × G) :
    letI := twistedExtensionGroup z
    x * y = (x.1 + x.2 • y.1 + z.val (x.2, y.2), x.2 * y.2) := (rfl)

/-- Projection of the extension onto the original group. -/
def twistedProjection :
    letI := twistedExtensionGroup z
    M × G →ₜ* G :=
  letI := twistedExtensionGroup z
  { toFun := Prod.snd
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := continuous_snd }

theorem twistedProjection_apply (x : M × G) : twistedProjection z x = x.2 := (rfl)

/-- An abstract primitive along a homomorphism gives an abstract lift to the extension. -/
def twistedLift {H : Type*} [Group H] (f : H →* G) (c : H → M)
    (hc : ∀ g h, f g • c h - c (g * h) + c g = z.val (f g, f h)) :
    letI := twistedExtensionGroup z
    H →* M × G :=
  letI := twistedExtensionGroup z
  MonoidHom.mk' (fun g ↦ (-c g, f g)) fun g h ↦ by
    refine Prod.ext ?_ (map_mul f g h)
    change -c (g * h) = -c g + f g • -c h + z.val (f g, f h)
    rw [← hc, smul_neg]
    abel

theorem twistedLift_fst {H : Type*} [Group H] (f : H →* G) (c : H → M)
    (hc : ∀ g h, f g • c h - c (g * h) + c g = z.val (f g, f h)) (g : H) :
    (twistedLift z f c hc g).1 = -c g := (rfl)

theorem twistedProjection_lift {H : Type*} [Group H] (f : H →* G) (c : H → M)
    (hc : ∀ g h, f g • c h - c (g * h) + c g = z.val (f g, f h)) (g : H) :
    twistedProjection z (twistedLift z f c hc g) = f g := (rfl)

variable [IsTopologicalGroup G] [ContinuousSMul G M]

theorem twistedExtension_topological :
    letI := twistedExtensionGroup z
    IsTopologicalGroup (M × G) := by
  let := twistedExtensionGroup z
  have hc := (mem_Z2_iff.mp z.property).1
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · change Continuous fun q : (M × G) × M × G ↦
      (q.1.1 + q.1.2 • q.2.1 + z.val (q.1.2, q.2.2), q.1.2 * q.2.2)
    fun_prop
  · change Continuous fun a : M × G ↦
      (-(a.2⁻¹ • a.1) - z.val (a.2⁻¹, a.2) - z.val (1, 1), a.2⁻¹)
    fun_prop

omit [IsTopologicalGroup G] [ContinuousSMul G M] in
theorem H2pi_eq_zero_iff_twisted_section :
    letI := twistedExtensionGroup z
    (z : H2 G M) = 0 ↔ ∃ s : G →ₜ* M × G, (twistedProjection z).comp s =
      ContinuousMonoidHom.id G := by
  let := twistedExtensionGroup z
  rw [H2pi_eq_zero_iff, mem_B2_iff']
  constructor
  · rintro ⟨c, hc, e⟩
    exact ⟨⟨twistedLift z (MonoidHom.id G) c e, hc.neg.prodMk continuous_id⟩, rfl⟩
  · rintro ⟨s, e⟩
    refine ⟨fun g ↦ -(s g).1, (continuous_fst.comp s.continuous).neg, ?_⟩
    intro g h
    have he (a : G) : (s a).2 = a := DFunLike.congr_fun e a
    simp only [map_mul, smul_neg]
    change -(g • (s h).1) - -((s g).1 + (s g).2 • (s h).1 + z.val ((s g).2, (s h).2)) +
      -(s g).1 = z.val (g, h)
    rw [he, he]
    abel

end TauCeti.ContCohomology
