/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Cons
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Reduction
import TauCeti.RingTheory.Filtration.Demazure.FirstStep
import TauCeti.RingTheory.Grassmannian.Pencil
import TauCeti.RingTheory.Length.BaseChange

/-!
# Functions on the space of first steps of Demazure chains are constant

Let `Λ ⊆ Λ₀` be Witt vector lattices over a perfect field `K` of characteristic `p`. The second
lattice `Λ₁` of a Demazure chain `Λ₀ ⊇ Λ₁ ⊇ ⋯ ⊇ Λ` of type `μ` is a modification of `Λ₀` of rank
`#{j | 0 < μ j}` for which there is a Demazure chain of type `μ - 1` from `Λ₁` to `Λ`. These
lattices are the points of a closed subspace `X` of the Grassmannian of `Λ₀ ⧸ p Λ₀`. This file shows
that a natural function on the points of `X` over perfect rings has the same value at any two points
over the same ring. This is a form of the statement `H⁰(X, 𝒪) = K` for the perfect scheme `X`. It is
proved for lattices over any perfect ring instead of `K`. Since perfect rings are reduced, the
general case reduces to points over a field.

The proof for points over `K` describes `X` by incidence conditions. By
`Ideal.DemazureFiltration.le_comap_and_nonempty_sub_one_iff`, a modification `Λ₁` over a perfect
field lies in `X` exactly when `Λ₁ ⧸ p Λ₀` meets each member of the chain of subspaces
`{x ∈ Λ₀ | p ^ k x ∈ p ^ (k + 1) Λ₀ + Λ} ⧸ p Λ₀` in at least a certain dimension. The bounds do not
change under extensions of the field, and the subspaces only grow. So the claim follows from the
corresponding statement for incidence loci in Grassmannians,
`Module.Grassmannian.apply_baseChange_eq_of_le_finrank_inf`.

## Main results

* `TauCeti.AffineGrassmannian.apply_eq_of_exists_isDemazureChain_sub_one`: natural functions on the
  space of first steps are constant.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemmas 7.13 and 7.14, in degree zero.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B C : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-- The zeroth Witt coordinate is surjective, so that images of submodules under semilinear
maps along it are defined. -/
private instance ringHomSurjective_constantCoeff (R : Type*) [CommRing R] :
    RingHomSurjective (WittVector.constantCoeff : 𝕎 R →+* R) :=
  ⟨WittVector.constantCoeff_surjective p⟩

/-! ### First steps over a field as an incidence locus -/

/-- The subspace `{x ∈ Λ₀ | p ^ k x ∈ p ^ (k + 1) Λ₀ + Λ} ⧸ p Λ₀` of `Λ₀ ⧸ p Λ₀`. -/
private noncomputable def incidenceSpace (Λ₀ Λ : WittLattice n A) (k : ℕ) :
    Submodule A.obj ((latticeReduction p n).value Λ₀) :=
  ((Ideal.span {(p : 𝕎 A.obj)} ^ (k + 1) • ⊤ ⊔ Λ.toSubmodule.comap Λ₀.toSubmodule.subtype).comap
    ((p : 𝕎 A.obj) ^ k • LinearMap.id)).map (latticeReductionMk Λ₀)

section RelQuotient
variable {B K V : Type*} [CommRing B] [CommRing K] [Algebra B K]
variable [AddCommGroup V] [Module B V] [Module K V] [IsScalarTower B K V]

/-- For lattices `Λ₁ ⊆ Λ₀`, the quotient `Λ₁ ⧸ Λ` is the image of `Λ₁` in `Λ₀ ⧸ Λ`. -/
private noncomputable def relQuotientEquivMap {Λ₀ Λ₁ : ProjectiveLattice B K V} (h : Λ₁ ≤ Λ₀)
    (Λ : ProjectiveLattice B K V) :
    RelQuotient Λ₁ Λ ≃ₗ[B] ↥((Λ₁.toSubmodule.comap Λ₀.toSubmodule.subtype).map
      (Λ.toSubmodule.comap Λ₀.toSubmodule.subtype).mkQ) := by
  let f := (Λ.toSubmodule.comap Λ₀.toSubmodule.subtype).mkQ ∘ₗ
    Submodule.inclusion (toSubmodule_le_toSubmodule.mpr h)
  have hker : LinearMap.ker f = Λ.toSubmodule.comap Λ₁.toSubmodule.subtype := by
    ext x
    simp [f]
  have hrange : LinearMap.range f = (Λ₁.toSubmodule.comap Λ₀.toSubmodule.subtype).map
      (Λ.toSubmodule.comap Λ₀.toSubmodule.subtype).mkQ := by
    rw [LinearMap.range_comp, Submodule.range_inclusion]
  exact Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ f.quotKerEquivRange ≪≫ₗ .ofEq _ _ hrange

end RelQuotient

/-- Over a field, `Λ ⧸ p Λ` has dimension `n`. -/
private theorem finrank_latticeReduction (hA : IsField A.obj) (Λ : WittLattice n A) :
    Module.finrank A.obj ((latticeReduction p n).value Λ) = n := by
  let := hA.toField
  have h := isVectorBundle_latticeReduction (p := p) (n := n)
  have := h.finite Λ
  have := h.rank Λ ⊥
  rwa [Module.rankAtStalk_eq_finrank_of_free] at this

/-- The bound `∑ j, min k (μ j - 1) + n - ℓ(Q ⧸ p ^ (k + 1) Q)`, where `Q = Λ₀ ⧸ Λ`, for the
dimension of the intersection of `Λ₁ ⧸ p Λ₀` with `incidenceSpace Λ₀ Λ k`. -/
private noncomputable def incidenceDim (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) (k : ℕ) : ℕ :=
  ∑ j, min k (μ j - 1) + n - (Module.length (𝕎 A.obj) (RelQuotient Λ₀ Λ ⧸
    Ideal.span {(p : 𝕎 A.obj)} ^ (k + 1) • (⊤ : Submodule (𝕎 A.obj) (RelQuotient Λ₀ Λ)))).toNat

/-- There is a Demazure chain of type `μ` from `Λ₀` to `Λ`. -/
private def HasChain (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) : Prop :=
  ∃ c : ℕ → WittLattice n A, c 0 = Λ₀ ∧ IsDemazureChain (p : 𝕎 A.obj) μ c ∧ c (univ.sup μ) = Λ

/-- The last lattice of a chain is contained in the first. -/
private theorem HasChain.le {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A} (h : HasChain μ Λ₀ Λ) :
    Λ ≤ Λ₀ := by
  obtain ⟨c, rfl, hc, rfl⟩ := h
  exact hc.antitone (Nat.zero_le _)

/-- If there is a chain of type `μ` from `Λ₀` to `Λ` over a field, then `Λ₀ ⧸ Λ` has length
`∑ j, μ j`. -/
private theorem HasChain.length_eq (hA : IsField A.obj) {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A}
    (h : HasChain μ Λ₀ Λ) :
    Module.length (𝕎 A.obj) (RelQuotient Λ₀ Λ) = (∑ j, μ j : ℕ) := by
  have hle := h.le
  obtain ⟨c, rfl, hc, rfl⟩ := h
  let := hA.toField
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr A.natCast_eq_zero
  have G := demazureChainEquiv (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 A.obj)) μ hle
    ⟨c, rfl, hc, rfl⟩
  rw [← (WittVector.irreducible p).maximalIdeal_eq] at G
  exact G.length_eq_sum

/-- Demazure chains are stable under base change. -/
private theorem HasChain.map {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A} (h : HasChain μ Λ₀ Λ)
    (f : A ⟶ B) {Λ₀' Λ' : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h₁ : (perfectWittLatticeFunctor p n).map f Λ = Λ') : HasChain μ Λ₀' Λ' := by
  subst h₀ h₁
  obtain ⟨c, rfl, hc, rfl⟩ := h
  exact ⟨_, rfl, hc.awayNatCastBaseChange _ (map_natCast _ p), rfl⟩

/-- A modification of `Λ₀` followed by a chain of type `μ - 1` is a chain of type `μ`. -/
private theorem HasChain.of_modification {μ : Fin n → ℕ} {Λ₀ Λ₁ Λ : WittLattice n A}
    (h : IsModification (p : 𝕎 A.obj) #{j | 0 < μ j} Λ₀ Λ₁) (h' : HasChain (μ - 1) Λ₁ Λ) :
    HasChain μ Λ₀ Λ := by
  obtain ⟨c, rfl, hc, rfl⟩ := h'
  have := isDemazureChain_casesOn_iff.mpr ⟨h, hc⟩
  exact ⟨_, rfl, this, this.apply_sup_sub_one_add_one.symm⟩

/-- The kernel of the projection `Λ → Λ ⧸ p Λ` is `p Λ`. -/
private theorem ker_latticeReductionMk (Λ : WittLattice n A) :
    LinearMap.ker (latticeReductionMk Λ) = Ideal.span {(p : 𝕎 A.obj)} • ⊤ := by
  ext x
  rw [LinearMap.mem_ker, latticeReductionMk_eq_zero_iff, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨⟨y, hy⟩, trivial, Subtype.ext hxy.symm⟩,
    fun ⟨y, _, hxy⟩ ↦ ⟨y, y.property, congrArg Subtype.val hxy.symm⟩⟩

/-- Let there be a chain of type `μ` from `Λ₀` to `Λ` over a field, and let `Q = Λ₀ ⧸ Λ`. Then the
length `ℓ(Q ⧸ p ^ (k + 1) Q)` is finite, and the bound `incidenceDim` can be written without
subtraction, in extended natural numbers. -/
private theorem HasChain.incidenceDim_le_iff (hA : IsField A.obj) {μ : Fin n → ℕ}
    {Λ₀ Λ : WittLattice n A} (h : HasChain μ Λ₀ Λ) (k d : ℕ) :
    incidenceDim μ Λ₀ Λ k ≤ d ↔ ((∑ j, min k (μ j - 1) + n : ℕ) : ℕ∞) ≤
      Module.length (𝕎 A.obj) (RelQuotient Λ₀ Λ ⧸ Ideal.span {(p : 𝕎 A.obj)} ^ (k + 1) •
        (⊤ : Submodule (𝕎 A.obj) (RelQuotient Λ₀ Λ))) + d := by
  rw [incidenceDim]
  lift Module.length (𝕎 A.obj) (RelQuotient Λ₀ Λ ⧸ Ideal.span {(p : 𝕎 A.obj)} ^ (k + 1) •
    (⊤ : Submodule (𝕎 A.obj) (RelQuotient Λ₀ Λ))) to ℕ using ne_top_of_le_ne_top
      ((h.length_eq hA).trans_ne (ENat.natCast_ne_top _))
      (Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)) with l
  rw [ENat.toNat_natCast]
  norm_cast
  omega

/-- **The first steps are cut out by incidence conditions.** Over a field, let there be a chain of
type `μ` from `Λ₀` to `Λ`. A modification `Λ₁` of `Λ₀` of rank `#{j | 0 < μ j}` is the second
lattice of such a chain exactly when `Λ₁ ⧸ p Λ₀` meets every `incidenceSpace Λ₀ Λ k` in dimension at
least `incidenceDim μ Λ₀ Λ k`. -/
private theorem hasChain_sub_one_iff (hA : IsField A.obj) {μ : Fin n → ℕ}
    {Λ₀ Λ Λ₁ : WittLattice n A}
    (h : IsModification (p : 𝕎 A.obj) #{j | 0 < μ j} Λ₀ Λ₁) (hΛ : HasChain μ Λ₀ Λ) :
    HasChain (μ - 1) Λ₁ Λ ↔ ∀ k, incidenceDim μ Λ₀ Λ k ≤
      Module.finrank A.obj ↥((modificationEquiv _ Λ₀ ⟨Λ₁, h⟩).toSubmodule ⊓
        incidenceSpace Λ₀ Λ k) := by
  let := hA.toField
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr A.natCast_eq_zero
  have hp := WittVector.irreducible (p := p) (k := A.obj)
  have hπ : IsUnit (algebraMap (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj)) p) :=
    IsLocalization.Away.algebraMap_isUnit _
  set F := (modificationEquiv _ Λ₀ ⟨Λ₁, h⟩).toSubmodule
  have := (isVectorBundle_latticeReduction (p := p) (n := n)).finite Λ₀
  have hcomap : F.comap (latticeReductionMk Λ₀) =
      Λ₁.toSubmodule.comap Λ₀.toSubmodule.subtype :=
    Submodule.ext fun x ↦ latticeReductionMk_mem_modificationEquiv_iff ⟨Λ₁, h⟩ x
  have key := Ideal.DemazureFiltration.le_comap_and_nonempty_sub_one_iff hp
    (latticeReductionMk_surjective Λ₀) (hp.maximalIdeal_eq ▸ ker_latticeReductionMk Λ₀) (F := F)
    (hΛ.length_eq hA) (Module.Grassmannian.finrank_quotient _)
  rw [hcomap, finrank_latticeReduction hA, hp.maximalIdeal_eq] at key
  refine Iff.trans ⟨?_, ?_⟩
    (key.trans (forall_congr' fun k ↦ (hΛ.incidenceDim_le_iff hA k _).symm))
  · rintro ⟨c, rfl, hc, rfl⟩
    have hle := hc.antitone (Nat.zero_le (univ.sup (μ - 1)))
    exact ⟨Submodule.comap_mono (toSubmodule_le_toSubmodule.mpr hle), ⟨.congr rfl
      (relQuotientEquivMap h.le _) (demazureChainEquiv hπ (μ - 1) hle ⟨c, rfl, hc, rfl⟩)⟩⟩
  · rintro ⟨hle, ⟨G⟩⟩
    replace hle : Λ ≤ Λ₁ := fun x hx ↦ @hle ⟨x, hΛ.le hx⟩ hx
    let c := (demazureChainEquiv hπ (μ - 1) hle).symm
      (.congr rfl (relQuotientEquivMap h.le _).symm G)
    exact ⟨c.val, c.property⟩

/-! ### Extension of the field -/

/-- For `Q = Λ₀ ⧸ Λ`, the length of `Q ⧸ p ^ k Q` does not change under extensions of the field. -/
private theorem length_quotient_smul_top_map (hA : IsField A.obj) (hB : IsField B.obj) (f : A ⟶ B)
    {Λ₀ Λ : WittLattice n A} (hle : Λ ≤ Λ₀) {Λ₀' Λ' : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') (k : ℕ) :
    Module.length (𝕎 B.obj) (RelQuotient Λ₀' Λ' ⧸
      Ideal.span {(p : 𝕎 B.obj)} ^ k • (⊤ : Submodule (𝕎 B.obj) (RelQuotient Λ₀' Λ'))) =
    Module.length (𝕎 A.obj) (RelQuotient Λ₀ Λ ⧸
      Ideal.span {(p : 𝕎 A.obj)} ^ k • (⊤ : Submodule (𝕎 A.obj) (RelQuotient Λ₀ Λ))) := by
  subst h₀ h
  let := hA.toField
  let := hB.toField
  have : CharP A.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr A.natCast_eq_zero
  have : CharP B.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr B.natCast_eq_zero
  let := (WittVector.map f.hom.hom : 𝕎 A.obj →+* 𝕎 B.obj).toAlgebra
  have : FaithfulSMul (𝕎 A.obj) (𝕎 B.obj) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (WittVector.map_injective f.hom.hom f.hom.hom.injective)
  have e := relQuotientAwayNatCastBaseChangeEquiv (WittVector.map f.hom.hom) hle
  have hm : (IsLocalRing.maximalIdeal (𝕎 A.obj)).map (algebraMap (𝕎 A.obj) (𝕎 B.obj)) =
      IsLocalRing.maximalIdeal (𝕎 B.obj) := by
    rw [(WittVector.irreducible p).maximalIdeal_eq, (WittVector.irreducible p).maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← (WittVector.irreducible p).maximalIdeal_eq, ← (WittVector.irreducible p).maximalIdeal_eq,
    ← IsLocalRing.length_baseChange_quotient_pow_smul_top hm]
  refine (Submodule.Quotient.equiv _ _ e ?_).length_eq.symm
  rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

/-- A criterion for the class of a vector to lie in `incidenceSpace Λ₀ Λ k`. -/
private theorem latticeReductionMk_mem_incidenceSpace {Λ₀ Λ : WittLattice n A} {k : ℕ}
    {x y : Fin n → Localization.Away (p : 𝕎 A.obj)} (hx : x ∈ Λ₀) (hy : y ∈ Λ₀)
    (h : (p : 𝕎 A.obj) ^ k • x - (p : 𝕎 A.obj) ^ (k + 1) • y ∈ Λ) :
    latticeReductionMk Λ₀ ⟨x, hx⟩ ∈ incidenceSpace Λ₀ Λ k := by
  refine Submodule.mem_map_of_mem (Submodule.mem_comap.mpr (Submodule.mem_sup.mpr
    ⟨(p : 𝕎 A.obj) ^ (k + 1) • ⟨y, hy⟩, ?_, _, ?_, add_sub_cancel _ _⟩))
  · exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial
  · exact h

/-- Every element of `incidenceSpace Λ₀ Λ k` is the class of some `x ∈ Λ₀` with
`p ^ k x - p ^ (k + 1) y ∈ Λ` for some `y ∈ Λ₀`. -/
private theorem exists_of_mem_incidenceSpace {Λ₀ Λ : WittLattice n A} {k : ℕ}
    {a : (latticeReduction p n).value Λ₀} (ha : a ∈ incidenceSpace Λ₀ Λ k) :
    ∃ x y : Λ₀.toSubmodule, latticeReductionMk Λ₀ x = a ∧
      (p : 𝕎 A.obj) ^ k • x.val - (p : 𝕎 A.obj) ^ (k + 1) • y.val ∈ Λ := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hx)
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hy
  obtain ⟨y, -, rfl⟩ := hy
  refine ⟨x, y, rfl, ?_⟩
  rw [← eq_sub_iff_add_eq'] at hyz
  exact (congrArg (fun v : Λ₀.toSubmodule ↦ v.val ∈ Λ) hyz).mp hz

/-- The transition maps of the reduction respect the subspaces `incidenceSpace Λ₀ Λ k`. -/
private theorem restrict_mem_incidenceSpace (f : A ⟶ B) {Λ₀ Λ : WittLattice n A} {k : ℕ}
    {Λ₀' Λ' : WittLattice n B} (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ')
    {a : (latticeReduction p n).value Λ₀} (ha : a ∈ incidenceSpace Λ₀ Λ k) :
    (show (latticeReduction p n).value Λ₀' from (latticeReduction p n).restrict f h₀ a) ∈
      incidenceSpace Λ₀' Λ' k := by
  obtain ⟨x, y, rfl, hxy⟩ := exists_of_mem_incidenceSpace ha
  have := compLeft_mem_awayNatCastBaseChange (WittVector.map f.hom.hom) hxy
  rw [← Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap, map_sub, map_smulₛₗ,
    map_smulₛₗ, map_pow, map_pow, map_natCast] at this
  subst h₀ h
  rw [Localization.coe_compLeftSemilinear_awayNatCastSemilinearMap] at this
  rw [restrict_latticeReductionMk]
  exact latticeReductionMk_mem_incidenceSpace _
    (compLeft_mem_awayNatCastBaseChange (WittVector.map f.hom.hom) y.property) this

/-! ### Points of the Grassmannian and modifications -/

open scoped TensorProduct Module.Grassmannian

/-- For a map `f : A ⟶ B`, the reduction of `f_* Λ₀` is `B ⊗[A] (Λ₀ ⧸ p Λ₀)`. The values of the
transition maps are read as elements of the `B`-module `Λ₀' ⧸ p Λ₀'`. -/
private theorem exists_linearEquiv_reduction (f : A ⟶ B) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) {Λ₀ : WittLattice n A} {Λ₀' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀') :
    ∃ e : B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀ ≃ₗ[B.obj] (latticeReduction p n).value Λ₀',
      ∀ b a, e (b ⊗ₜ a) = b • (show (latticeReduction p n).value Λ₀' from
        (latticeReduction p n).restrict f h a) := by
  let := Module.compHom ((latticeReduction p n).value Λ₀') f.hom.hom
  have : IsScalarTower A.obj B.obj ((latticeReduction p n).value Λ₀') :=
    .of_algebraMap_smul fun r a ↦ congr($hf r • a)
  let l : (latticeReduction p n).value Λ₀ →ₗ[A.obj] (latticeReduction p n).value Λ₀' :=
    ((latticeReduction p n).restrict f h).hom
  have hl : IsBaseChange B.obj l :=
    isVectorBundle_latticeReduction.isCartesian.isBaseChange f h hf fun _ ↦ rfl
  exact ⟨hl.equiv, fun b a ↦ hl.equiv_tmul b a⟩

/-- The isomorphisms of `exists_linearEquiv_reduction` are natural in the ring. -/
private theorem restrict_linearEquiv_reduction {f : A ⟶ B} {f' : A ⟶ C} [Algebra A.obj B.obj]
    [Algebra A.obj C.obj] {g : B ⟶ C} (hg : f ≫ g = f') {g₁ : B.obj →ₐ[A.obj] C.obj}
    (hg₁ : ∀ x, g₁ x = g.hom.hom x)
    {Λ₀ : WittLattice n A} {Λ₀' : WittLattice n B} {Λ₀'' : WittLattice n C}
    {h : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀'}
    {h' : (perfectWittLatticeFunctor p n).map f' Λ₀ = Λ₀''}
    (h'' : (perfectWittLatticeFunctor p n).map g Λ₀' = Λ₀'')
    {e : B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀ ≃ₗ[B.obj] (latticeReduction p n).value Λ₀'}
    (he : ∀ b a, e (b ⊗ₜ a) = b • (show (latticeReduction p n).value Λ₀' from
        (latticeReduction p n).restrict f h a))
    {e' : C.obj ⊗[A.obj] (latticeReduction p n).value Λ₀ ≃ₗ[C.obj]
      (latticeReduction p n).value Λ₀''}
    (he' : ∀ b a, e' (b ⊗ₜ a) = b • (show (latticeReduction p n).value Λ₀'' from
        (latticeReduction p n).restrict f' h' a))
    (x : B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀) :
    (latticeReduction p n).restrict g h'' (e x) = e' (g₁.toLinearMap.rTensor _ x) := by
  subst hg
  induction x using TensorProduct.inductionOn with
  | tmul b a =>
    rw [LinearMap.rTensor_tmul, he, he']
    refine ((latticeReduction p n).restrict_smul g h'' b _).trans ?_
    rw [(latticeReduction p n).restrict_restrict f g h h'' a, ← hg₁]
    rfl
  | add x y hx hy =>
    refine (congrArg _ (map_add e x y)).trans
      ((map_add ((latticeReduction p n).restrict g h'').hom _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ?_))
    exact ((congrArg e' (map_add _ x y)).trans (map_add e' _ _)).symm

/-- The modification of the base change of `Λ₀` along `f : A ⟶ B` that corresponds to a point over
`B` of the Grassmannian of the `A`-module `Λ₀ ⧸ p Λ₀`. -/
private noncomputable def latticeOfPoint (f : A ⟶ B) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) {Λ₀ : WittLattice n A} {Λ₀' : WittLattice n B}
    (h : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀') {r : ℕ}
    (N : G(r, B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀; B.obj)) :
    {Λ' // IsModification (p : 𝕎 B.obj) r Λ₀' Λ'} :=
  (modificationEquiv r Λ₀').symm
    ((exists_linearEquiv_reduction f hf h).choose.grassmannianCongr N)

/-- `latticeOfPoint` is natural in the ring `B`. -/
private theorem map_latticeOfPoint (f : A ⟶ B) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) (f' : A ⟶ C) [Algebra A.obj C.obj]
    (hf' : algebraMap A.obj C.obj = f'.hom.hom) (g : B ⟶ C) (hg : f ≫ g = f')
    (g₁ : B.obj →ₐ[A.obj] C.obj) (hg₁ : ∀ x, g₁ x = g.hom.hom x)
    {Λ₀ : WittLattice n A} {Λ₀' : WittLattice n B} {Λ₀'' : WittLattice n C}
    (h : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h' : (perfectWittLatticeFunctor p n).map f' Λ₀ = Λ₀'') {r : ℕ}
    (N : G(r, B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀; B.obj)) :
    (perfectWittLatticeFunctor p n).map g (latticeOfPoint f hf h N).val =
      (latticeOfPoint f' hf' h' (Module.Grassmannian.map g₁ N)).val := by
  have h'' : (perfectWittLatticeFunctor p n).map g Λ₀' = Λ₀'' := by
    rw [← h', ← hg, Functor.map_comp, ← h]
    rfl
  have hM : IsModification (p : 𝕎 C.obj) r Λ₀''
     ((perfectWittLatticeFunctor p n).map g (latticeOfPoint f hf h N).val) := by
    rw [← h'']
    exact (latticeOfPoint f hf h N).property.awayNatCastBaseChange _ (map_natCast _ p)
  suffices (⟨_, hM⟩ : {Λ' // IsModification (p : 𝕎 C.obj) r _ Λ'}) =
    latticeOfPoint f' hf' h' (Module.Grassmannian.map g₁ N) from congrArg Subtype.val this
  refine (modificationEquiv r _).eq_symm_apply.mpr ?_
  ext : 1
  rw [toSubmodule_modificationEquiv_eq_span g h'' (latticeOfPoint f hf h N) ⟨_, hM⟩ rfl,
    LinearEquiv.toSubmodule_grassmannianCongr_apply,
    Module.Grassmannian.map_toSubmodule_eq_span, latticeOfPoint, Equiv.apply_symm_apply,
    LinearEquiv.toSubmodule_grassmannianCongr_apply, Submodule.map_span, Submodule.map_coe,
    Set.image_image, Set.image_image]
  congr 1
  exact Set.image_congr fun x _ ↦ restrict_linearEquiv_reduction hg hg₁ h''
    (exists_linearEquiv_reduction f hf h).choose_spec
    (exists_linearEquiv_reduction f' hf' h').choose_spec x

/-- Let `A → B` be an extension of fields. If a point over `B` of the Grassmannian of `Λ₀ ⧸ p Λ₀`
satisfies the incidence conditions given by `Λ₀` and `Λ` over `A`, then the corresponding
modification is the first step of a chain of type `μ` over `B`. -/
private theorem hasChain_latticeOfPoint (hA : IsField A.obj) (hB : IsField B.obj)
    (f : A ⟶ B) [Algebra A.obj B.obj] (hf : algebraMap A.obj B.obj = f.hom.hom)
    {Λ₀ Λ : WittLattice n A} {Λ₀' Λ' : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀')
    (h : (perfectWittLatticeFunctor p n).map f Λ = Λ') {μ : Fin n → ℕ} (hΛ : HasChain μ Λ₀ Λ)
    (N : G(#{j | 0 < μ j}, B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀; B.obj))
    (hN : ∀ k, incidenceDim μ Λ₀ Λ k ≤ Module.finrank B.obj
      ↥(N.toSubmodule ⊓ (incidenceSpace Λ₀ Λ k).baseChange B.obj)) :
    HasChain (μ - 1) (latticeOfPoint f hf h₀ N).val Λ' := by
  let := hB.toField
  rw [hasChain_sub_one_iff hB (latticeOfPoint f hf h₀ N).property (hΛ.map f h₀ h)]
  intro k
  rw [incidenceDim, length_quotient_smul_top_map hA hB f hΛ.le h₀ h, ← incidenceDim]
  refine (hN k).trans ?_
  obtain ⟨e, he, hN'⟩ : ∃ e : B.obj ⊗[A.obj] (latticeReduction p n).value Λ₀ ≃ₗ[B.obj]
      (latticeReduction p n).value Λ₀', (∀ b a, e (b ⊗ₜ a) = b •
        (show (latticeReduction p n).value Λ₀' from (latticeReduction p n).restrict f h₀ a)) ∧
      (modificationEquiv _ Λ₀' (latticeOfPoint f hf h₀ N)).toSubmodule =
        N.toSubmodule.map e.toLinearMap :=
    ⟨_, (exists_linearEquiv_reduction f hf h₀).choose_spec, by
      rw [latticeOfPoint, Equiv.apply_symm_apply,
        LinearEquiv.toSubmodule_grassmannianCongr_apply]⟩
  have := (isVectorBundle_latticeReduction (p := p) (n := n)).finite Λ₀'
  rw [← e.finrank_map_eq, hN']
  refine Submodule.finrank_mono ((Submodule.map_inf_le _).trans (inf_le_inf_left _ ?_))
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  rw [TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, he, one_smul]
  exact restrict_mem_incidenceSpace f h₀ h ha

/-- The point over `B` given by a modification `Λ₁` over `A` corresponds to the base change of
`Λ₁`. -/
private theorem latticeOfPoint_baseChange (f : A ⟶ B) [Algebra A.obj B.obj]
    (hf : algebraMap A.obj B.obj = f.hom.hom) {Λ₀ : WittLattice n A} {Λ₀' : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map f Λ₀ = Λ₀') {r : ℕ}
    (Λ₁ : {Λ₁ // IsModification (p : 𝕎 A.obj) r Λ₀ Λ₁}) :
    (latticeOfPoint f hf h₀ ((modificationEquiv r Λ₀ Λ₁).baseChange B.obj)).val =
      (perfectWittLatticeFunctor p n).map f Λ₁.val := by
  have hM : IsModification (p : 𝕎 B.obj) r Λ₀' ((perfectWittLatticeFunctor p n).map f Λ₁.val) := by
    rw [← h₀]
    exact Λ₁.property.awayNatCastBaseChange _ (map_natCast _ p)
  suffices latticeOfPoint f hf h₀ ((modificationEquiv r Λ₀ Λ₁).baseChange B.obj) = ⟨_, hM⟩ from
    congrArg Subtype.val this
  refine (Equiv.symm_apply_eq _).mpr ?_
  ext : 1
  rw [toSubmodule_modificationEquiv_eq_span f h₀ Λ₁ ⟨_, hM⟩ rfl,
    LinearEquiv.toSubmodule_grassmannianCongr_apply,
    Module.Grassmannian.toSubmodule_baseChange_eq_span, Submodule.map_span, Set.image_image]
  congr 1
  refine Set.image_congr fun a _ ↦ ?_
  exact ((exists_linearEquiv_reduction f hf h₀).choose_spec 1 a).trans (one_smul _ _)

/-- The subspaces `incidenceSpace Λ₀ Λ k` increase with `k`. -/
private theorem monotone_incidenceSpace (Λ₀ Λ : WittLattice n A) :
    Monotone (incidenceSpace Λ₀ Λ) := by
  refine monotone_nat_of_le_succ fun k a ha ↦ ?_
  obtain ⟨x, y, rfl, hxy⟩ := exists_of_mem_incidenceSpace ha
  refine latticeReductionMk_mem_incidenceSpace x.property y.property ?_
  have := SMulMemClass.smul_mem (p : 𝕎 A.obj) hxy
  rwa [smul_sub, smul_smul, smul_smul, ← pow_succ', ← pow_succ'] at this

/-! ### Functions on the space of first steps -/

/-- A perfect algebra over a ring in `PerfAlg p`, as an object of `PerfAlg p`. -/
private abbrev algObj (A : PerfAlg.{u} p) (T : Type u) [CommRing T] [Algebra A.obj T]
    [PerfectRing T p] : PerfAlg.{u} p :=
  ⟨.of T, isPerfectFpAlgebra_iff.mpr ⟨inferInstance, by
    rw [← map_natCast (algebraMap A.obj T), A.natCast_eq_zero, map_zero]⟩⟩

/-- The case of a field in `apply_eq_of_exists_isDemazureChain_sub_one`: for lattices over a field
`K`, the function `s` has the same value at any two first steps over `K` itself. -/
private theorem apply_eq_of_isField {K : PerfAlg.{u} p} (hK : IsField K.obj)
    {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n K}
    {s : ∀ (T : PerfAlg.{u} p) (_ : K ⟶ T), WittLattice n T → T.obj}
    (hs : ∀ (T T' : PerfAlg.{u} p) (φ : K ⟶ T) (g : T ⟶ T') (Λ₀' Λ₁ : WittLattice n T),
      (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀' →
      IsModification (p : 𝕎 T.obj) #{j | 0 < μ j} Λ₀' Λ₁ →
      (∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : T ⟶ L), ∃ c : ℕ → WittLattice n L,
        c 0 = (perfectWittLatticeFunctor p n).map ψ Λ₁ ∧ IsDemazureChain (p : 𝕎 L.obj) (μ - 1) c ∧
          c (univ.sup (μ - 1)) = (perfectWittLatticeFunctor p n).map (φ ≫ ψ) Λ) →
        s T' (φ ≫ g) ((perfectWittLatticeFunctor p n).map g Λ₁) = g.hom.hom (s T φ Λ₁))
    {Λ₁ Λ₁' : WittLattice n K} (h : IsModification (p : 𝕎 K.obj) #{j | 0 < μ j} Λ₀ Λ₁)
    (h' : IsModification (p : 𝕎 K.obj) #{j | 0 < μ j} Λ₀ Λ₁')
    (hc : HasChain (μ - 1) Λ₁ Λ) (hc' : HasChain (μ - 1) Λ₁' Λ) : s K (𝟙 K) Λ₁ = s K (𝟙 K) Λ₁' := by
  let := hK.toField
  have : CharP K.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr K.natCast_eq_zero
  have hΛ := HasChain.of_modification h hc
  let φ (T : Type u) [CommRing T] [Algebra K.obj T] [PerfectRing T p] : K ⟶ algObj K T :=
    ObjectProperty.homMk (CommRingCat.ofHom (algebraMap K.obj T))
  have key := Module.Grassmannian.apply_baseChange_eq_of_le_finrank_inf (p := p)
    (C := incidenceSpace Λ₀ Λ) (a := incidenceDim μ Λ₀ Λ)
    (s := fun T _ _ _ N ↦ s (algObj K T) (φ T)
      (latticeOfPoint (B := algObj K T) (φ T) rfl (Λ₀ := Λ₀) rfl N).val)
    (monotone_incidenceSpace Λ₀ Λ).isChain_range (fun T T' _ _ _ _ _ _ g N hN ↦ ?_)
    ((hasChain_sub_one_iff hK h hΛ).mp hc) ((hasChain_sub_one_iff hK h' hΛ).mp hc')
  · -- The points over `K` given by `Λ₁` and `Λ₁'` correspond to `Λ₁` and `Λ₁'`.
    have hid (Λ₁ : WittLattice n K) : s (algObj K K.obj) (φ K.obj)
        ((perfectWittLatticeFunctor p n).map (φ K.obj) Λ₁) = s K (𝟙 K) Λ₁ :=
      congrArg (s K (𝟙 K)) congr($((perfectWittLatticeFunctor p n).map_id K) Λ₁)
    simpa only [latticeOfPoint_baseChange, hid] using key
  · -- At points that satisfy the incidence conditions, `s` commutes with ring maps.
    let g' : algObj K T ⟶ algObj K T' := ObjectProperty.homMk (CommRingCat.ofHom g.toRingHom)
    have hg : φ T ≫ g' = φ T' := by
      ext a
      exact g.commutes a
    rw [← map_latticeOfPoint (φ T) rfl (φ T') rfl g' hg g (fun _ ↦ rfl) rfl rfl]
    refine .trans ?_ (hs (algObj K T) (algObj K T') (φ T) g' _ _ rfl
      (latticeOfPoint (B := algObj K T) (φ T) rfl (Λ₀ := Λ₀) rfl N).property fun L hL ψ ↦ ?_)
    · rw [hg]
    · let := hL.toField
      let := (φ T ≫ ψ).hom.hom.toAlgebra
      let ψ' : T →ₐ[K.obj] L.obj := { ψ.hom.hom with commutes' := fun _ ↦ rfl }
      rw [map_latticeOfPoint (φ T) rfl (φ T ≫ ψ) rfl ψ rfl ψ' (fun _ ↦ rfl) rfl rfl]
      exact hasChain_latticeOfPoint hK hL (φ T ≫ ψ) rfl rfl rfl hΛ _ (hN L.obj ψ')

/-- **Functions on the space of first steps are constant.** Let `Λ₀` and `Λ` be Witt vector lattices
over a perfect ring `A` with `p = 0`. Let `s` assign an element of `T` to every lattice over `T`,
for every perfect ring `T` over `A`. Suppose that `s` commutes with ring maps at every modification
`Λ₁` of the base change of `Λ₀` to `T`, of rank `#{j | 0 < μ j}`, such that over every field over
`T` there is a Demazure chain of type `μ - 1` from `Λ₁` to `Λ`. Then `s` has the same value at any
two such lattices over the same ring `T`. -/
theorem apply_eq_of_exists_isDemazureChain_sub_one {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A}
    {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), WittLattice n T → T.obj}
    (hs : ∀ (T T' : PerfAlg.{u} p) (φ : A ⟶ T) (g : T ⟶ T') (Λ₀' Λ₁ : WittLattice n T),
      (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀' →
      IsModification (p : 𝕎 T.obj) #{j | 0 < μ j} Λ₀' Λ₁ →
      (∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : T ⟶ L), ∃ c : ℕ → WittLattice n L,
        c 0 = (perfectWittLatticeFunctor p n).map ψ Λ₁ ∧ IsDemazureChain (p : 𝕎 L.obj) (μ - 1) c ∧
          c (univ.sup (μ - 1)) = (perfectWittLatticeFunctor p n).map (φ ≫ ψ) Λ) →
        s T' (φ ≫ g) ((perfectWittLatticeFunctor p n).map g Λ₁) = g.hom.hom (s T φ Λ₁))
    {T : PerfAlg.{u} p} (φ : A ⟶ T) {Λ₀' Λ₁ Λ₁' : WittLattice n T}
    (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 T.obj) #{j | 0 < μ j} Λ₀' Λ₁)
    (h' : IsModification (p : 𝕎 T.obj) #{j | 0 < μ j} Λ₀' Λ₁')
    (hc : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : T ⟶ L), ∃ c : ℕ → WittLattice n L,
      c 0 = (perfectWittLatticeFunctor p n).map ψ Λ₁ ∧ IsDemazureChain (p : 𝕎 L.obj) (μ - 1) c ∧
        c (univ.sup (μ - 1)) = (perfectWittLatticeFunctor p n).map (φ ≫ ψ) Λ)
    (hc' : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : T ⟶ L), ∃ c : ℕ → WittLattice n L,
      c 0 = (perfectWittLatticeFunctor p n).map ψ Λ₁' ∧ IsDemazureChain (p : 𝕎 L.obj) (μ - 1) c ∧
        c (univ.sup (μ - 1)) = (perfectWittLatticeFunctor p n).map (φ ≫ ψ) Λ) :
    s T φ Λ₁ = s T φ Λ₁' := by
  have hcomp {B C : PerfAlg.{u} p} (χ : A ⟶ B) (g : B ⟶ C) (Λ : WittLattice n A) :
      (perfectWittLatticeFunctor p n).map g ((perfectWittLatticeFunctor p n).map χ Λ) =
        (perfectWittLatticeFunctor p n).map (χ ≫ g) Λ :=
    congr($((perfectWittLatticeFunctor p n).map_comp χ g) Λ).symm
  refine PerfAlg.eq_of_forall_isField fun L hL ψ ↦ ?_
  rw [← hs T L φ ψ Λ₀' Λ₁ h₀ h hc, ← hs T L φ ψ Λ₀' Λ₁' h₀ h' hc']
  have key := apply_eq_of_isField hL (s := fun T χ ↦ s T ((φ ≫ ψ) ≫ χ))
    (Λ₁ := (perfectWittLatticeFunctor p n).map ψ Λ₁)
    (Λ₁' := (perfectWittLatticeFunctor p n).map ψ Λ₁')
    (fun T T' χ g Λ₀'' Λ₂ h₂ hmod hΛ ↦ ?_)
    (h.awayNatCastBaseChange (WittVector.map ψ.hom.hom) (map_natCast _ p))
    (h'.awayNatCastBaseChange (WittVector.map ψ.hom.hom) (map_natCast _ p)) (hc L hL ψ) (hc' L hL ψ)
  · simpa only [Category.comp_id] using key
  · dsimp only
    rw [← Category.assoc]
    refine hs T T' ((φ ≫ ψ) ≫ χ) g Λ₀'' Λ₂ ?_ hmod fun M hM ω ↦ (hΛ M hM ω).imp fun c hc ↦ ?_
    · rw [← h₂, ← hcomp, ← hcomp, h₀]
      rfl
    · rwa [hcomp, ← Category.assoc] at hc

end TauCeti.AffineGrassmannian
