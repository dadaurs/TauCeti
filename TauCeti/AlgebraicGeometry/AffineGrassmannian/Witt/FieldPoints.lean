/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion

import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Testing Witt vector lattices at perfect fields

Let `A` be a perfect ring with `p = 0`. Such a ring is reduced, and its maps to perfect fields
detect a `W(A)`-lattice in `W(A)[1/p]ⁿ`: two lattices are equal if they become equal over every
perfect field over `A` (`TauCeti.AffineGrassmannian.eq_iff_forall_isField`). Membership in the union
`Gr_S` of the Schubert bounds `Gr_{≤μ}`, `μ ∈ S`, is by definition tested at perfect fields
(`TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_iff_forall_isField`). If `A ≠ 0`, there is at
least one map to a perfect field (`TauCeti.PerfAlg.exists_isField_nonempty_hom`). Here a perfect
field is an object `K` of `TauCeti.PerfAlg p` with `IsField K.obj`, so that the statements can be
combined with the functors on `TauCeti.PerfAlg p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {p : ℕ} [Fact p.Prime] {A : PerfAlg.{u} p}

/-- A nonzero perfect ring with `p = 0` has a map to a perfect field. -/
theorem PerfAlg.exists_isField_nonempty_hom (A : PerfAlg.{u} p) [Nontrivial A.obj] :
    ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj), Nonempty (A ⟶ K) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A.obj
  obtain ⟨K, _, _, _, φ, -⟩ := 𝔪.exists_ringHom_perfectField_ker_eq A.natCast_eq_zero
  exact ⟨⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩, Field.toIsField K,
    ⟨ObjectProperty.homMk (CommRingCat.ofHom φ)⟩⟩

namespace AffineGrassmannian

variable {n : ℕ} {S : Set (Fin n → ℕ)} {Λ Λ' : WittLattice n A}

/-- Two lattices are equal exactly when their base changes to every perfect field are. -/
theorem eq_iff_forall_isField :
    Λ = Λ' ↔ ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (perfectWittLatticeFunctor p n).map f Λ = (perfectWittLatticeFunctor p n).map f Λ' := by
  refine ⟨fun h _ _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  have key ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K) :
      Λ.awayNatCastBaseChange (WittVector.map φ) = Λ'.awayNatCastBaseChange (WittVector.map φ) :=
    h ⟨.of K, isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩⟩ (Field.toIsField K)
      (ObjectProperty.homMk (CommRingCat.ofHom φ))
  exact le_antisymm
    ((le_iff_forall_perfectField A.natCast_eq_zero).mpr fun _ _ _ _ φ ↦ (key φ).le)
    ((le_iff_forall_perfectField A.natCast_eq_zero).mpr fun _ _ _ _ φ ↦ (key φ).ge)

/-- A lattice lies in `Gr_S` exactly when its base change to every perfect field does. -/
theorem mem_wittTypeSubfunctor_iff_forall_isField :
    Λ ∈ (wittTypeSubfunctor p n S).obj A ↔ ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (wittTypeSubfunctor p n S).obj K := by
  refine ⟨fun h _ _ f ↦ (wittTypeSubfunctor p n S).map f h, fun h ↦
    mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ ?_⟩
  have hK : isPerfectFpAlgebra p (.of K) :=
    isPerfectFpAlgebra_iff.mpr ⟨‹_›, CharP.cast_eq_zero K p⟩
  exact (mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE hK).mp
    (h ⟨.of K, hK⟩ (Field.toIsField K) (ObjectProperty.homMk (CommRingCat.ofHom φ)))

end AffineGrassmannian

end TauCeti
