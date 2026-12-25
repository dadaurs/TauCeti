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
in `Spec A`, because `Gr_{≤μ}` is closed. In particular the type does not change under extensions of
perfect fields, and membership in `Gr_S` can be tested on families of maps `A → B k` which are
jointly surjective on spectra, for instance on finite v-covering families.

## Main definitions

* `TauCeti.AffineGrassmannian.WittLattice n A`: the lattices in `W(A)[1/p]ⁿ`.
* `TauCeti.AffineGrassmannian.perfectSchubertFunctor p n μ`: the bound `Gr_{≤μ}` on perfect rings.
* `TauCeti.AffineGrassmannian.wittTypeSubfunctor p n S`: the union `Gr_S`.
* `TauCeti.AffineGrassmannian.lowerTypes S`: the antitone families majorized by a member of `S`.

## Main results

* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq`: the bound on
  the type at a perfect field over `A` depends only on the kernel of the map from `A`.
* `TauCeti.AffineGrassmannian.hasQuotientTypeLE_awayNatCastBaseChange_map_iff`: the type does not
  change under extensions of perfect fields.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_singleton_iff`: `Gr_{μ}` is `Gr_{≤μ}`.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_iff_exists_hasQuotientTypeLE`: the points of
  `Gr_S` over a perfect field.
* `TauCeti.AffineGrassmannian.finite_lowerTypes`,
  `TauCeti.AffineGrassmannian.wittTypeSubfunctor_lowerTypes`: `lowerTypes S` is finite if `S` is,
  and defines the same functor.
* `TauCeti.AffineGrassmannian.mem_wittTypeSubfunctor_of_forall_mem_range_comap`,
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

variable {K K' : Type u} [Field K] [CharP K p] [PerfectRing K p] [Field K'] [CharP K' p]
  [PerfectRing K' p]

/-- **The bound on the type depends only on the point of `Spec A`.** For a Witt vector lattice `Λ`
over `A`, the base changes of `Λ` along two maps from `A` to perfect fields with the same kernel
have quotient type at most `μ` at the same time. -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} {φ : A.obj →+* K} {φ' : A.obj →+* K'}
    (h : RingHom.ker φ = RingHom.ker φ') (μ : Fin n → ℕ) (Λ : (wittLatticeFunctor p n).obj A) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      (Λ.awayNatCastBaseChange (WittVector.map φ')).HasQuotientTypeLE μ := by
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff μ Λ
  have key {k : Type u} [Field k] [CharP k p] [PerfectRing k p] (ψ : A.obj →+* k) :
      (Λ.awayNatCastBaseChange (WittVector.map ψ)).HasQuotientTypeLE μ ↔ I ≤ RingHom.ker ψ := by
    have := hI (A' := ⟨.of k, isReducedFpAlgebra_of_charP⟩)
      (ObjectProperty.homMk (CommRingCat.ofHom ψ))
    rwa [mem_schubertWittLatticeSubfunctor_iff_hasQuotientTypeLE] at this
  rw [key, key, h]

/-- **The type does not change under extensions of perfect fields.** -/
theorem hasQuotientTypeLE_awayNatCastBaseChange_map_iff (φ : K →+* K') (μ : Fin n → ℕ)
    (Λ : ProjectiveLattice (𝕎 K) (Localization.Away (p : 𝕎 K))
      (Fin n → Localization.Away (p : 𝕎 K))) :
    (Λ.awayNatCastBaseChange (WittVector.map φ)).HasQuotientTypeLE μ ↔
      Λ.HasQuotientTypeLE μ := by
  have h := hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq
    (A := ⟨.of K, isReducedFpAlgebra_of_charP⟩) (φ := φ) (φ' := RingHom.id K)
    (by rw [(RingHom.injective_iff_ker_eq_bot φ).mp φ.injective,
      (RingHom.injective_iff_ker_eq_bot _).mp (RingHom.id K).injective]) μ Λ
  rwa [WittVector.map_id, awayNatCastBaseChange_id] at h

end Field

/-! ### Unions of Schubert bounds -/

/-- The finite projective `W(A)`-lattices in `W(A)[1/p]ⁿ`. These are the values of
`TauCeti.AffineGrassmannian.perfectWittLatticeFunctor`, in a form in which their order and
membership are found by instance search. -/
abbrev WittLattice (n : ℕ) (A : PerfAlg.{u} p) : Type u :=
  ProjectiveLattice (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))
    (Fin n → Localization.Away (p : 𝕎 A.obj))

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

/-- For one type `μ`, the functor `Gr_{μ}` is the Schubert bound `Gr_{≤μ}`. -/
theorem mem_wittTypeSubfunctor_singleton_iff {μ : Fin n → ℕ} :
    Λ ∈ (wittTypeSubfunctor p n {μ}).obj A ↔ Λ ∈ (schubertWittLatticeSubfunctor p n μ).obj
      ((ObjectProperty.ιOfLE isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A) := by
  have : PerfectRing ((ObjectProperty.ιOfLE
      isPerfectFpAlgebra_le_isReducedFpAlgebra).obj A).obj p := A.perfectRing
  rw [mem_schubertWittLatticeSubfunctor_iff_forall_perfectField, mem_wittTypeSubfunctor]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  trace_state; with_reducible rfl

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

/-! ### Comparison of the unions -/

/-- If every member of `S` is majorized by a member of `T`, then `Gr_S` is contained in `Gr_T`. -/
theorem wittTypeSubfunctor_le_of_forall_exists_majorizes (h : ∀ μ ∈ S, ∃ ν ∈ T, Majorizes μ ν) :
    wittTypeSubfunctor.{u} p n S ≤ wittTypeSubfunctor p n T := by
  intro A Λ hΛ K _ _ _ φ
  obtain ⟨μ, hμ, hμΛ⟩ := hΛ φ
  obtain ⟨ν, hν, hμν⟩ := h μ hμ
  exact ⟨ν, hν, hμΛ.mono hμν.sum (majorizes_iff_forall_sum_min_le.mp hμν).2⟩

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

/-! ### Descent of membership -/

/-- **Membership in `Gr_S` is tested on a jointly surjective family.** Let `A → B k` be maps of
perfect rings which are jointly surjective on spectra. If the base change of a lattice `Λ` over `A`
to each `B k` lies in `Gr_S`, then so does `Λ`. -/
theorem mem_wittTypeSubfunctor_of_forall_mem_range_comap {κ : Sort*} {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k)
    (hf : ∀ x : PrimeSpectrum A.obj, ∃ k, x ∈ Set.range (PrimeSpectrum.comap (f k).hom.hom))
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  intro K _ _ _ φ
  obtain ⟨k, y, hy⟩ := hf ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  -- A map from `B k` to a perfect field which lies over the kernel of `φ`.
  obtain ⟨L, _, _, _, ψ, hψ⟩ := y.asIdeal.exists_ringHom_perfectField_ker_eq (B k).natCast_eq_zero
  have hker : RingHom.ker (ψ.comp (f k).hom.hom) = RingHom.ker φ := by
    rw [← RingHom.comap_ker, hψ]
    exact congrArg PrimeSpectrum.asIdeal hy
  obtain ⟨μ, hμ, hμΛ⟩ := h k ψ
  rw [perfectWittLatticeFunctor_map_apply, ← awayNatCastBaseChange_comp, ← WittVector.map_comp]
    at hμΛ
  exact ⟨μ, hμ, (hasQuotientTypeLE_awayNatCastBaseChange_iff_of_ker_eq
    (A := ⟨A.obj, isPerfectFpAlgebra_le_isReducedFpAlgebra _ A.property⟩) hker μ Λ).mp hμΛ⟩

/-- **Descent of membership in `Gr_S` along v-covers.** Let `A → B k` be finitely many maps of
perfect rings which are jointly a v-cover. If the base change of a lattice `Λ` over `A` to each
`B k` lies in `Gr_S`, then so does `Λ`. -/
theorem mem_wittTypeSubfunctor_of_isVCover {κ : Type} [_root_.Finite κ] {B : κ → PerfAlg.{u} p}
    (f : ∀ k, A ⟶ B k) (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover)
    (h : ∀ k, (perfectWittLatticeFunctor p n).map (f k) Λ ∈ (wittTypeSubfunctor p n S).obj (B k)) :
    Λ ∈ (wittTypeSubfunctor p n S).obj A := by
  refine mem_wittTypeSubfunctor_of_forall_mem_range_comap f (fun x ↦ ?_) h
  obtain ⟨y, rfl⟩ := hf.comap_surjective x
  obtain ⟨k, z, rfl⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq y
  exact ⟨k, z, rfl⟩

end TauCeti.AffineGrassmannian
