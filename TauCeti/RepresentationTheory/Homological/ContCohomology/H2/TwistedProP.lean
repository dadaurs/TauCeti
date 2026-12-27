/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H2.TwistedExtension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension

/-!
# Pro-p structure on the extension defined by a cocycle

The kernel is identified with the coefficient group by translation by
the value of the cocycle at the identity pair.
-/

public noncomputable section

namespace TauCeti.ContCohomology

open Multiplicative

variable {p : ℕ} {G M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] (z : Z2 G M)

theorem twistedExtension_isProP (hG : IsProP p G) (hM : IsProP p (Multiplicative M)) :
    letI := twistedExtensionGroup z
    IsProP p (M × G) := by
  let := twistedExtensionGroup z
  let π := (twistedProjection z).toMonoidHom
  have eqπ : (π : M × G → G) = Prod.snd := funext (twistedProjection_apply z)
  refine hG.of_ker_isProP (f := π) (by rw [eqπ]; exact isOpenMap_snd)
    (by rw [eqπ]; exact Prod.snd_surjective) ?_
  let i : Multiplicative M →* π.ker := MonoidHom.mk'
    (fun m ↦ ⟨(m.toAdd - z.val (1, 1), 1), by
      rw [MonoidHom.mem_ker, eqπ]⟩) fun m n ↦ by
        apply Subtype.ext
        change ((m * n).toAdd - z.val (1, 1), (1 : G)) =
          (m.toAdd - z.val (1, 1), (1 : G)) * (n.toAdd - z.val (1, 1), 1)
        rw [twistedExtension_mul, toAdd_mul, one_smul, one_mul]
        congr 1
        dsimp only
        abel
  apply hM.of_surjective i
  · exact ((continuous_toAdd.sub continuous_const).prodMk continuous_const).subtype_mk _
  · rintro ⟨⟨m, g⟩, hg⟩
    rw [MonoidHom.mem_ker, eqπ] at hg
    change g = 1 at hg
    subst g
    refine ⟨ofAdd (m + z.val (1, 1)), Subtype.ext ?_⟩
    change (m + z.val (1, 1) - z.val (1, 1), (1 : G)) = (m, 1)
    rw [add_sub_cancel_right]

end TauCeti.ContCohomology
