/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.TwistedProP
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow

/-!
# Joint interpolation of a crossed homomorphism on powers

Use the p-adic power in the extension of the zero cocycle to interpolate
the values of a crossed homomorphism on integral powers. Joint continuity
in the exponent and initial value allows iteration for two independent powers.
-/

public noncomputable section

namespace TauCeti.ContCohomology

variable {p : ℕ} [Fact p.Prime] {G M : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [CompactSpace M] [TotallyDisconnectedSpace M] [DistribMulAction G M] [ContinuousSMul G M]
  (hG : IsProP p G) (hM : IsProP p (Multiplicative M))

/-- First coordinate of the p-adic power of a pair in the semidirect product. -/
def crossedPower (g : G) (m : M) (a : ℤ_[p]) : M :=
  letI := twistedExtensionGroup (0 : Z2 G M)
  letI := twistedExtension_topological (0 : Z2 G M)
  ((twistedExtension_isProP 0 hG hM).padicPow (m, g) a).1

theorem continuous_crossedPower (g : G) :
    Continuous fun q : ℤ_[p] × M ↦ crossedPower hG hM g q.2 q.1 := by
  let := twistedExtensionGroup (0 : Z2 G M)
  have := twistedExtension_topological (0 : Z2 G M)
  have hc := (twistedExtension_isProP 0 hG hM).continuous_padicPow
  exact continuous_fst.comp (hc.comp
    (show Continuous (fun q : ℤ_[p] × M ↦ (q.1, (q.2, g))) from
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))

theorem crossedPower_intCast {E : Type*} [Group E] (π : E →* G) (b : E → M)
    (hb : ∀ x y, b (x * y) = b x + π x • b y) (x : E) (n : ℤ) :
    crossedPower hG hM (π x) (b x) n = b (x ^ n) := by
  let := twistedExtensionGroup (0 : Z2 G M)
  have := twistedExtension_topological (0 : Z2 G M)
  let s : E →* M × G := MonoidHom.mk' (fun y ↦ (b y, π y)) fun y z ↦ by
    rw [twistedExtension_mul, hb, map_mul]
    exact Prod.ext (add_zero _).symm rfl
  change ((twistedExtension_isProP 0 hG hM).padicPow (s x) n).1 = (s (x ^ n)).1
  rw [IsProP.padicPow_intCast, map_zpow]

end TauCeti.ContCohomology
