/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.RingTheory.Adjoin.FG

import Mathlib.Algebra.Algebra.Subalgebra.Directed

/-!
# Finitely generated subalgebras are the compact subalgebras

A subalgebra is finitely generated if and only if it is a compact element of the lattice of
subalgebras, that is, if every directed set of subalgebras whose union contains it has a member
which contains it. This is the analogue for subalgebras of `Submodule.fg_iff_compact`.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- A subalgebra is finitely generated if and only if it is a compact element of the lattice of
subalgebras. -/
theorem fg_iff_isCompactElement (S : Subalgebra R A) : S.FG ↔ IsCompactElement S := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    refine (isCompactElement_iff_le_of_directed_sSup_le _).mpr fun c hc hdir h ↦ ?_
    have := hc.to_subtype
    rw [Algebra.adjoin_le_iff, sSup_eq_iSup', coe_iSup_of_directed hdir.directed_val,
      Set.iUnion_subtype] at h
    obtain ⟨B, hB, ht⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion hc hdir h
    exact ⟨B, hB, Algebra.adjoin_le ht⟩
  · classical
    obtain ⟨s, hs⟩ := h.exists_finset_of_le_iSup (fun x : S ↦ Algebra.adjoin R {(x : A)})
      fun x hx ↦ (le_iSup (fun x : S ↦ Algebra.adjoin R {(x : A)}) ⟨x, hx⟩)
        (Algebra.self_mem_adjoin_singleton R x)
    refine ⟨s.image Subtype.val, le_antisymm (Algebra.adjoin_le fun x hx ↦ ?_) <|
      hs.trans <| iSup₂_le fun x hx ↦ Algebra.adjoin_mono (by simpa using hx)⟩
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hx
    exact y.property

end Subalgebra
