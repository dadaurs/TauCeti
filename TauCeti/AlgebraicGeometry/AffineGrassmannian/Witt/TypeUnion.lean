/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
public import TauCeti.RingTheory.RingHom.VCover

import TauCeti.Algebra.Order.BigOperators.Majorization.SumMin
import TauCeti.RingTheory.LocalRing.ResidueField.CommonOverfield
import TauCeti.RingTheory.Perfect.PerfectClosure
import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Unions of Schubert bounds in the Witt vector affine Grassmannian

Let `p` be a prime. For a set `S` of families `μ : Fin n → ℕ` this file defines the subfunctor
`Gr_S` of the functor of Witt vector lattices on perfect rings with `p = 0`
(`TauCeti.AffineGrassmannian.wittTypeSubfunctor`): its points over `A` are the lattices whose type
at every perfect field over `A` is at most some member of `S`, which may depend on the field. For
`S = {μ}` this is the Schubert bound `Gr_{≤μ}`, and over a perfect field `Gr_S` is the union of the
`Gr_{≤μ}` for `μ ∈ S`. Such unions occur in inductions on the type, for instance the boundary
`⋃_{ν<μ} Gr_{≤ν}` of `Gr_{≤μ}` in the proof of Bhatt and Scholze that `Gr_{≤μ}` is the perfection of
a projective scheme.

The type at a field, a family of natural numbers up to order, is compared with `μ` in the dominance
order, which is majorization of families (`TauCeti.Majorizes`). So `Gr_S` depends only on the
antitone families majorized by a member of `S` (`TauCeti.AffineGrassmannian.lowerTypes`), a finite
set if `S` is finite.

Whether the type at a perfect field over `A` is at most `μ` depends only on the image of that field
in `Spec A`, and does not change under extensions of perfect fields. Moreover `Gr_S` is closed for
every set `S`, finite or not: each `Gr_{≤μ}` is closed, and the totals `∑ i, μ i` of the types `μ`
that bound a given lattice at some perfect field over `A` are bounded, so only finitely many
members of `S` matter. Hence membership in `Gr_S` can be tested on families of maps `A → B k` which
are jointly injective, for instance on v-covering families.

## Main definitions

* `TauCeti.AffineGrassmannian.WittLattice n A`: the lattices in `W(A)[1/p]ⁿ`.
* `TauCeti.AffineGrassmannian.perfectSchubertFunctor p n μ`: the bound `Gr_{≤μ}` on perfect rings.
* `TauCeti.AffineGrassmannian.wittTypeSubfunctor p n S`: the union `Gr_S`.
* `TauCeti.AffineGrassmannian.perfectSchubertIso p μ`: the identification of `Gr_{≤μ}` with the
  union `Gr_{{μ}}`.
* `TauCeti.AffineGrassmannian.lowerTypes S`: the antitone families majorized by a member of `S`.

## Main results

* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_map_iff`: a lattice over a
  perfect field has type at most `μ` exactly when its base change to a larger perfect field does.
* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq`: the bound on
  the type at a perfect field over `A` depends only on the kernel of the map from `A`.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_singleton_iff`: for `S = {μ}`, the functor
  `Gr_S` is the Schubert bound `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE`: the points of
  `Gr_S` over a perfect field.
* `TauCeti.AffineGrassmannian.eq_iff_forall_isField`,
  `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_iff_forall_isField`: equality of lattices and
  membership in `Gr_S` are tested at perfect fields. Here a perfect field is an object `K` of
  `TauCeti.PerfAlg p` with `IsField K.obj`.
* `TauCeti.AffineGrassmannian.finite_lowerTypes`,
  `TauCeti.AffineGrassmannian.wittTypeSubfunctor_lowerTypes`: `lowerTypes S` is finite if `S` is,
  and defines the same functor.
* `TauCeti.AffineGrassmannian.exists_finite_forall_mem_of_hasQuotientTypeLE`: the types which bound
  a given lattice at the perfect fields over `A` lie in a finite set.
* `TauCeti.AffineGrassmannian.exists_ideal_map_mem_wittTypeSubfunctor_iff`: `Gr_S` is closed.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_of_injective`,
  `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_of_isVCover`: descent of membership in `Gr_S`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), §§7–8, in particular the proof of Theorem 8.3.
-/

public section

open CategoryTheory

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

local notation "𝕎" => WittVector p

/-! ### The type at a perfect field -/

section Field

variable {ι : Type*} [Fintype ι] {K K' : Type*} [Field K] [CharP K p] [PerfectRing K p] [Field K']
  [CharP K' p] [PerfectRing K' p]

/-- **The bound on the type is invariant under extensions of perfect fields.** For an extension
`φ : K → K'` of perfect fields, a lattice over `W(K)` has quotient type at most `μ` exactly when its
base change to `W(K')` does. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_map_iff (φ : K →+* K') (μ : ι → ℕ)
    (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (ι → Localization.Away (p : 𝕎 K))) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      Λ.HasQuotientTypeLE μ := by
  classical
  have hφ : RingHom.ker φ = ⊥ := (RingHom.injective_iff_ker_eq_bot φ).mp φ.injective
  have hid : RingHom.ker (RingHom.id K) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  -- Being contained in the standard lattice is invariant.
  have hle : Λ.awayNatCastBaseChange (WittVector.map φ) ≤ standard _ _ ι ↔
      Λ ≤ standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι := by
    rw [← wittIncidenceIdeal_eq_bot_iff (CharP.cast_eq_zero K p), ← le_bot_iff, ← hφ,
      wittIncidenceIdeal_le_ker_iff (CharP.cast_eq_zero K' p), awayNatCastBaseChange_standard]
  by_cases hΛ : Λ ≤ standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι
  · -- The type is at most `μ` where an ideal of `K` vanishes, and both maps out of `K` have
    -- kernel zero.
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 K))
      (standard (𝕎 K) (Localization.Away (p : 𝕎 K)) ι) Λ
    have hm' := (diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))).mpr hm
    have h := hasQuotientTypeLE_awayNatCastBaseChange_iff (μ := μ) hΛ hm' (RingHom.id K)
    rw [WittVector.map_id, awayNatCastBaseChange_id, hid] at h
    rw [h, hasQuotientTypeLE_awayNatCastBaseChange_iff hΛ hm' φ, hφ]
  · exact iff_of_false (fun h ↦ hΛ (hle.mp h.le_standard)) fun h ↦ hΛ h.le_standard

/-- **The bound on the type depends only on the point of `Spec A`.** For a `W(A)`-lattice `Λ`, the
base changes of `Λ` along two maps from `A` to perfect fields with the same kernel have quotient
type at most `μ` at the same time. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq {A : Type*} [CommRing A]
    {φ : A →+* K} {φ' : A →+* K'} (h : RingHom.ker φ = RingHom.ker φ') (μ : ι → ℕ)
    (Λ : ProjectiveLattice (𝕎 A) (Localization.Away (p : 𝕎 A))
      (ι → Localization.Away (p : 𝕎 A))) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      (Λ.awayNatCastBaseChange (WittVector.map φ')).HasQuotientTypeLE μ := by
  -- The two maps agree in a common extension of the fields, which may be taken perfect.
  obtain ⟨Ω, _, j, j', hj⟩ := RingHom.exists_comp_eq_comp_of_ker_eq φ φ' h
  have : CharP Ω p := charP_of_injective_ringHom j.injective p
  let i := PerfectClosure.of Ω p
  rw [← hasQuotientTypeLE_awayNatCastBaseChange_map_iff (i.comp j),
    ← hasQuotientTypeLE_awayNatCastBaseChange_map_iff (i.comp j'), ← awayNatCastBaseChange_comp,
    ← awayNatCastBaseChange_comp, ← WittVector.map_comp, ← WittVector.map_comp, RingHom.comp_assoc,
    RingHom.comp_assoc, hj]

end Field

/-! ### Unions of Schubert bounds -/

/-- The finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`. These are the values of
`TauCeti.AffineGrassmannian.perfectWittLatticeFunctor`, in a form in which their order and
membership are found by instance search. -/
abbrev WittLattice (n : ℕ) (A : PerfAlg.{u} p) : Type u :=
  ProjectiveLattice (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))
    (Fin n → Localization.Away (p : 𝕎 A.obj))

/-- Base change of lattices along a map of perfect rings preserves the standard lattice. -/
theorem perfectWittLatticeFunctor_map_standard {A B : PerfAlg.{u} p} (f : A ⟶ B) :
    (perfectWittLatticeFunctor p n).map f
      (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) = standard _ _ _ :=
  (perfectWittLatticeFunctor_map_apply f _).trans (awayNatCastBaseChange_standard _)

/-- Two lattices are equal exactly when their base changes to every perfect field are. -/
theorem eq_iff_forall_isField {A : PerfAlg.{u} p} {Λ Λ' : WittLattice n A} :
    Λ = Λ' ↔ ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (perfectWittLatticeFunctor p n).map f Λ = (perfectWittLatticeFunctor p n).map f Λ' := by
  refine ⟨fun h _ _ _ ↦ h ▸ rfl, fun h ↦ ?_⟩
  have key ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K) :
      Λ.awayNatCastBaseChange (WittVector.map φ) = Λ'.awayNatCastBaseChange (WittVector.map φ) :=
    h (.ofField p K) (Field.toIsField K) (ObjectProperty.homMk (CommRingCat.ofHom φ))
  exact le_antisymm
    ((le_iff_forall_perfectField A.natCast_eq_zero).mpr fun _ _ _ _ φ ↦ (key φ).le)
    ((le_iff_forall_perfectField A.natCast_eq_zero).mpr fun _ _ _ _ φ ↦ (key φ).ge)

variable (p n) in
/-- The Schubert bound `Gr_{≤μ}` as a functor on perfect rings, the restriction of
`TauCeti.AffineGrassmannian.schubertWittLatticeSubfunctor`. -/
noncomputable abbrev perfectSchubertFunctor (μ : Fin n → ℕ) : PerfAlg.{u} p ⥤ Type u :=
  ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra ⋙
    (schubertWittLatticeSubfunctor p n μ).toFunctor

variable (p n) in
/-- **The union `Gr_S` of the Schubert bounds `Gr_{≤μ}` for `μ ∈ S`.** Its points over a perfect
ring `A` with `p = 0` are the lattices `Λ` such that, for every map from `A` to a perfect field `K`,
the base change of `Λ` to `K` has quotient type at most some member of `S`, which may depend on
the map. -/
def wittTypeSubfunctor (S : Set (Fin n → ℕ)) : Subfunctor (perfectWittLatticeFunctor.{u} p n) where
  obj A := {Λ | ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
    ∃ μ ∈ S, (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ}
  map f Λ hΛ K _ _ _ φ := by
    rw [perfectWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    exact hΛ (φ.comp f.hom.hom)

variable {S T : Set (Fin n → ℕ)} {A : PerfAlg.{u} p} {Λ : WittLattice n A}

/-- A lattice lies in `Gr_S` exactly when, at every map to a perfect field, its quotient type is at
most some member of `S`. -/
theorem mem_wittTypeSubfunctor :
    Λ ∈ (wittTypeSubfunctor p n S).obj A ↔
      ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
        ∃ μ ∈ S, (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ :=
  Iff.rfl

/-- For `S = {μ}`, the functor `Gr_S` is the Schubert bound `Gr_{≤μ}`. -/
theorem mem_wittTypeSubfunctor_singleton_iff {μ : Fin n → ℕ} :
    Λ ∈ (wittTypeSubfunctor p n {μ}).obj A ↔ Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A) := by
  have : PerfectRing ((ObjectProperty.ιOfLE
      isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A).obj p := A.perfectRing
  rw [mem_schubertWittLatticeSubfunctor_iff_forall_perfectField, mem_wittTypeSubfunctor]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  rfl

/-- **The points of `Gr_S` over a perfect field** are the lattices whose quotient type is at most
some member of `S`. -/
theorem mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE {K : Type u} [Field K] [CharP K p]
    [PerfectRing K p] (hK : isPerfectFpAlgebra p (.of K)) {Λ : WittLattice n ⟨.of K, hK⟩} :
    Λ ∈ (wittTypeSubfunctor p n S).obj ⟨.of K, hK⟩ ↔
      ∃ μ ∈ S, ProjectiveLattice.HasQuotientTypeLE (R := 𝕎 K) μ Λ := by
  refine ⟨fun h ↦ ?_, fun ⟨μ, hμ, h⟩ L _ _ _ φ ↦
    ⟨μ, hμ, (hasQuotientTypeLE_awayNatCastBaseChange_map_iff φ μ Λ).mpr h⟩⟩
  obtain ⟨μ, hμ, h⟩ := h (RingHom.id K)
  exact ⟨μ, hμ, (hasQuotientTypeLE_awayNatCastBaseChange_map_iff (RingHom.id K) μ Λ).mp h⟩

/-- The Schubert bound `Gr_{≤μ}` on perfect rings is the union `Gr_S` for `S = {μ}`. -/
noncomputable def perfectSchubertIso (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    perfectSchubertFunctor.{u} p n μ ≅ (wittTypeSubfunctor p n {μ}).toFunctor :=
  NatIso.ofComponents fun _ ↦
    (Equiv.subtypeEquivRight fun _ ↦ mem_wittTypeSubfunctor_singleton_iff.symm).toIso

/-- `TauCeti.AffineGrassmannian.perfectSchubertIso` does not change the lattice. -/
@[simp]
theorem coe_perfectSchubertIso_hom_app (μ : Fin n → ℕ) (Λ : (perfectSchubertFunctor p n μ).obj A) :
    dsimp% ((perfectSchubertIso p μ).hom.app A Λ).val = Λ.val :=
  (rfl)

/-- The inverse of `TauCeti.AffineGrassmannian.perfectSchubertIso` does not change the lattice. -/
@[simp]
theorem coe_perfectSchubertIso_inv_app (μ : Fin n → ℕ)
    (Λ : (wittTypeSubfunctor p n {μ}).toFunctor.obj A) :
    dsimp% ((perfectSchubertIso p μ).inv.app A Λ).val = Λ.val :=
  (rfl)

/-- Two different points of `Gr_S` have different images over some perfect field. -/
theorem exists_isField_map_ne {Λ Λ' : (wittTypeSubfunctor p n S).toFunctor.obj A} (h : Λ ≠ Λ') :
    ∃ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (wittTypeSubfunctor p n S).toFunctor.map f Λ ≠
        (wittTypeSubfunctor p n S).toFunctor.map f Λ' := by
  by_contra! H
  exact h (Subtype.ext (eq_iff_forall_isField.mpr fun K hK f ↦ congrArg Subtype.val (H K hK f)))

/-- A lattice lies in `Gr_S` exactly when its base change to every perfect field does. -/
theorem mem_wittTypeSubfunctor_iff_forall_isField :
    Λ ∈ (wittTypeSubfunctor p n S).obj A ↔ ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (wittTypeSubfunctor p n S).obj K := by
  refine ⟨fun h _ _ f ↦ (wittTypeSubfunctor p n S).map f h, fun h ↦
    mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ ?_⟩
  exact (mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE (PerfAlg.ofField p K).property).mp
    (h (.ofField p K) (Field.toIsField K) (ObjectProperty.homMk (CommRingCat.ofHom φ)))

/-! ### Comparison of the unions -/

/-- If every member of `S` is majorized by a member of `T`, then `Gr_S` is contained in `Gr_T`. -/
theorem wittTypeSubfunctor_le_of_forall_exists_majorizes (h : ∀ μ ∈ S, ∃ ν ∈ T, Majorizes μ ν) :
    wittTypeSubfunctor.{u} p n S ≤ wittTypeSubfunctor p n T := by
  intro A Λ hΛ K _ _ _ φ
  obtain ⟨μ, hμ, hμΛ⟩ := hΛ φ
  obtain ⟨ν, hν, hμν⟩ := h μ hμ
  exact ⟨ν, hν, hμΛ.mono hμν.sum (majorizes_iff_sum_eq_and_forall_sum_min_le.mp hμν).2⟩

/-- `Gr_S` increases with `S`. -/
@[gcongr]
theorem wittTypeSubfunctor_mono (h : S ⊆ T) :
    wittTypeSubfunctor.{u} p n S ≤ wittTypeSubfunctor p n T :=
  wittTypeSubfunctor_le_of_forall_exists_majorizes fun μ hμ ↦ ⟨μ, h hμ, .refl μ⟩

/-- The antitone families majorized by a member of `S`: the types which are at most a member of `S`
in the dominance order, each written in decreasing order. -/
def lowerTypes (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) :=
  {ν | Antitone ν ∧ ∃ μ ∈ S, Majorizes ν μ}

/-- Membership in `TauCeti.AffineGrassmannian.lowerTypes`. -/
@[simp]
theorem mem_lowerTypes {ν : Fin n → ℕ} :
    ν ∈ lowerTypes S ↔ Antitone ν ∧ ∃ μ ∈ S, Majorizes ν μ :=
  Iff.rfl

/-- There are finitely many antitone families majorized by a member of a finite set. -/
theorem finite_lowerTypes (hS : S.Finite) : (lowerTypes S).Finite :=
  (hS.biUnion fun μ _ ↦ finite_setOf_majorizes μ).subset fun _ ⟨_, _, hμ, h⟩ ↦
    Set.mem_biUnion hμ h

/-- The set `lowerTypes S` is closed under passing to smaller types. -/
@[simp]
theorem lowerTypes_lowerTypes (S : Set (Fin n → ℕ)) : lowerTypes (lowerTypes S) = lowerTypes S :=
  Set.Subset.antisymm (fun _ ⟨hν, _, ⟨_, μ, hμ, h⟩, h'⟩ ↦ ⟨hν, μ, hμ, h'.trans h⟩)
    fun ν hν ↦ ⟨hν.1, ν, hν, .refl ν⟩

/-- **The functor `Gr_S` depends only on the types below a member of `S`.** -/
@[simp]
theorem wittTypeSubfunctor_lowerTypes (S : Set (Fin n → ℕ)) :
    wittTypeSubfunctor.{u} p n (lowerTypes S) = wittTypeSubfunctor p n S := by
  refine le_antisymm (wittTypeSubfunctor_le_of_forall_exists_majorizes fun _ h ↦ h.2)
    (wittTypeSubfunctor_le_of_forall_exists_majorizes fun μ hμ ↦
      ⟨μ ∘ Tuple.sortDesc μ, ⟨Tuple.antitone_sortDesc μ, μ, hμ, ?_⟩, ?_⟩)
  · exact (majorizes_comp_perm_left_iff _).mpr (.refl μ)
  · exact (majorizes_comp_perm_right_iff _).mpr (.refl μ)

/-! ### Closedness and descent of membership -/

/-- The locus in `Spec A` where the quotient type of a lattice over a coefficient ring `A` is at
most `μ` is closed. This is the closedness of `Gr_{≤μ}`, evaluated at maps to perfect fields. -/
private theorem exists_ideal_hasQuotientTypeLE_iff
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} (μ : Fin n → ℕ)
    (Λ : (wittLatticeFunctor p n).obj A) :
    ∃ I : Ideal A.obj, ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p] (φ : A.obj →+* K),
      (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔ I ≤ RingHom.ker φ := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff μ Λ
  refine ⟨I, fun K _ _ _ φ ↦ ?_⟩
  have := hI (A' := ⟨.of K, isReducedFpAlgebra_of_charP⟩)
    (ObjectProperty.homMk (CommRingCat.ofHom φ))
  rwa [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE] at this

/-- **A lattice has finitely many types.** The families which bound the type of a given lattice at
some perfect field over `A` lie in a finite set: if `p ^ m W(A)ⁿ ⊆ Λ`, their totals are at most
`n m`. -/
theorem exists_finite_forall_mem_of_hasQuotientTypeLE (Λ : WittLattice n A) :
    ∃ T : Set (Fin n → ℕ), T.Finite ∧ ∀ ⦃K : Type u⦄ [Field K] [CharP K p] [PerfectRing K p]
      (φ : A.obj →+* K) (μ : Fin n → ℕ),
        (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ → μ ∈ T := by
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_smul_mem (Submonoid.powers (p : 𝕎 A.obj))
    (standard (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) (Fin n)) Λ
  refine ⟨{μ | ∑ i, μ i ≤ ∑ _ : Fin n, m}, (Set.Finite.pi' fun _ ↦ Set.finite_Iic _).subset
    fun μ h i ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h,
      fun K _ _ _ φ μ h ↦ ?_⟩
  have hmK := awayNatCastBaseChange_mono (WittVector.map φ)
    ((diagonal_const_natCast_le_iff m
      (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj))).mpr hm)
  rw [awayNatCastBaseChange_diagonal _ _ _
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 K))] at hmK
  -- The total of `μ` is the length of `W(K)ⁿ ⧸ Λ_K`, a quotient of `W(K)ⁿ ⧸ p ^ m W(K)ⁿ`.
  have hl := length_relQuotient_eq_add hmK h.le_standard
  rw [h.length_relQuotient, (hasQuotientTypeLE_diagonal (WittVector.irreducible p) _
    (fun _ : Fin n ↦ m)).length_relQuotient] at hl
  exact_mod_cast le_add_self.trans hl.ge

/-- **The union `Gr_S` is closed**, for every set `S`, finite or not. For a lattice `Λ` over a
perfect ring `A` there is an ideal `I` of `A` such that a map `f : A → B` of perfect rings carries
`Λ` into `Gr_S` exactly when `f` kills `I`. -/
theorem exists_ideal_map_mem_wittTypeSubfunctor_iff (S : Set (Fin n → ℕ)) (Λ : WittLattice n A) :
    ∃ I : Ideal A.obj, ∀ {B : PerfAlg.{u} p} (f : A ⟶ B),
      (perfectWittLatticeFunctor p n).map f Λ ∈ (wittTypeSubfunctor p n S).obj B ↔
        I ≤ RingHom.ker f.hom.hom := by
  -- Only the members of `S` in a finite set `T` matter for `Λ`. Take the product of the ideals
  -- `J μ` cutting out their loci.
  obtain ⟨T, hT, hTΛ⟩ := exists_finite_forall_mem_of_hasQuotientTypeLE Λ
  choose J hJ using fun μ ↦ exists_ideal_hasQuotientTypeLE_iff
    (A := ⟨A.obj, isPerfectFpAlgebra_le_isReducedFpAlgebra _ A.property⟩) μ Λ
  replace hT : (S ∩ T).Finite := hT.subset Set.inter_subset_right
  refine ⟨∏ μ ∈ hT.toFinset, J μ, fun {B} f ↦ ?_⟩
  -- The criterion at a perfect field, whose kernel is a prime ideal.
  have key {K : Type u} [Field K] [CharP K p] [PerfectRing K p] (φ : B.obj →+* K) :
      (∃ μ ∈ S, (((perfectWittLatticeFunctor p n).map f Λ).awayNatCastBaseChange
        (WittVector.map φ)).HasQuotientTypeLE μ) ↔
          ∏ μ ∈ hT.toFinset, J μ ≤ RingHom.ker (φ.comp f.hom.hom) := by
    rw [perfectWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp,
      (RingHom.ker_isPrime _).prod_le]
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff]
    exact ⟨fun ⟨μ, hμ, h⟩ ↦ ⟨μ, ⟨hμ, hTΛ _ μ h⟩, (hJ μ _).mp h⟩,
      fun ⟨μ, hμ, h⟩ ↦ ⟨μ, hμ.1, (hJ μ _).mpr h⟩⟩
  refine ⟨fun h a ha ↦ eq_zero_of_forall_map_perfectField_eq_zero p B.natCast_eq_zero
    fun K _ _ _ φ ↦ (key φ).mp (mem_wittTypeSubfunctor.mp h φ) ha,
    fun h ↦ mem_wittTypeSubfunctor.mpr fun K _ _ _ φ ↦ (key φ).mpr fun a ha ↦ ?_⟩
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (h ha), map_zero]

/-- **Membership in `Gr_S` is tested on a jointly injective family.** Let `A → B k` be maps of
perfect rings which are jointly injective. If the base change of a lattice `Λ` over `A` to each
`B k` lies in `Gr_S`, then so does `Λ`. -/
theorem mem_wittTypeSubfunctor_of_injective {κ : Type*} {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : Function.Injective (RingHom.pi fun k ↦ (f k).hom.hom))
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_wittTypeSubfunctor_iff S Λ
  have := (hI (𝟙 A)).mpr fun a ha ↦ (injective_iff_map_eq_zero _).mp hf a <|
    funext fun k ↦ (hI (f k)).mp (h k) ha
  rwa [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at this

/-- **Descent of membership in `Gr_S` along v-covers.** Let `A → B k` be a family of maps of perfect
rings which are jointly a v-cover. If the base change of a lattice `Λ` over `A` to each `B k` lies
in `Gr_S`, then so does `Λ`. -/
theorem mem_wittTypeSubfunctor_of_isVCover {κ : Type} {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A :=
  mem_wittTypeSubfunctor_of_injective f hf.injective h

end TauCeti.AffineGrassmannian
