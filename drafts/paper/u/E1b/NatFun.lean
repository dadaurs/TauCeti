/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.TypeUnion
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Cons
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.FirstStep
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Local
import TauCeti.RingTheory.Perfect.PointModule.Pow
import TauCeti.RingTheory.Perfect.PointModule.VCover
import TauCeti.RingTheory.RingHom.VCover.PerfectField

/-!
# Functions on spaces of Demazure chains are constant

Let `Λ₀` and `Λ` be Witt vector lattices over a perfect ring `A` with `p = 0`. The Demazure chains
of type `μ` from `Λ₀` to `Λ`, over perfect rings `T` over `A`, are the points of a perfect scheme
over `A`. If `Λ₀` is the standard lattice, it is the fibre over `Λ` of the map from the Demazure
resolution of type `μ` to the Witt vector affine Grassmannian. This file shows that a natural
function on these points, a rule `s` that assigns an element of `T` to every chain over `T` and that
commutes with ring maps, does not depend on the chain. So functions on the Demazure resolution are
constant along the fibres of the resolution. Bhatt and Scholze prove more: for a perfect field `A`,
if there are such chains, the structure sheaf of the space of chains has cohomology `A` in degree
zero, and none in higher degrees.

The proof is by induction on the largest part of `μ`. For a fixed second lattice `Λ₁`, the function
does not depend on the rest of the chain, by induction. If the rest of the chain exists over all
fields, it exists locally for the v-topology
(`TauCeti.AffineGrassmannian.exists_isVCover_and_isDemazureChain`). So by descent the function
defines one on the space of possible second lattices, which is constant
(`TauCeti.AffineGrassmannian.apply_eq_of_exists_isDemazureChain_sub_one`).

## Main results

* `TauCeti.AffineGrassmannian.apply_eq_of_isDemazureChain`: a natural function on the Demazure
  chains of type `μ` between two lattices does not depend on the chain.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Lemmas 7.13 and 7.14, in degree zero.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B C : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### Chains between two lattices -/

/-- The sequence `c` of lattices over `B` is a Demazure chain of type `μ` from the base change of
`Λ₀` along `φ : A ⟶ B` to that of `Λ`. -/
private structure IsChain (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) (φ : A ⟶ B)
    (c : ℕ → WittLattice n B) : Prop where
  /-- The chain starts at the base change of `Λ₀`. -/
  zero : c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀
  /-- The sequence is a Demazure chain. -/
  chain : IsDemazureChain (p : 𝕎 B.obj) μ c
  /-- The chain ends at the base change of `Λ`. -/
  last : c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ

variable {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A} {φ : A ⟶ B}

/-- Base change of lattices along a composite. -/
private theorem map_comp_apply (φ : A ⟶ B) (g : B ⟶ C) (Λ : WittLattice n A) :
    (perfectWittLatticeFunctor p n).map (φ ≫ g) Λ =
      (perfectWittLatticeFunctor p n).map g ((perfectWittLatticeFunctor p n).map φ Λ) :=
  congr($((perfectWittLatticeFunctor p n).map_comp φ g) Λ)

namespace IsChain

/-- Base change of chains. -/
private theorem map {c : ℕ → WittLattice n B} (h : IsChain μ Λ₀ Λ φ c) (g : B ⟶ C) :
    IsChain μ Λ₀ Λ (φ ≫ g) fun i ↦ (perfectWittLatticeFunctor p n).map g (c i) where
  zero := by rw [h.zero, map_comp_apply]
  chain := h.chain.awayNatCastBaseChange _ (map_natCast _ p)
  last := by rw [h.last, map_comp_apply]

/-- Chains from `Λ₀` to `Λ` over a ring `C` over `B` are those between the base changes to `B`. -/
private theorem comp_iff {g : B ⟶ C} {c : ℕ → WittLattice n C} :
    IsChain μ Λ₀ Λ (φ ≫ g) c ↔ IsChain μ ((perfectWittLatticeFunctor p n).map φ Λ₀)
      ((perfectWittLatticeFunctor p n).map φ Λ) g c :=
  ⟨fun h ↦ ⟨h.zero.trans (map_comp_apply ..), h.chain, h.last.trans (map_comp_apply ..)⟩,
    fun h ↦ ⟨h.zero.trans (map_comp_apply ..).symm, h.chain,
      h.last.trans (map_comp_apply ..).symm⟩⟩

/-- A chain of type `μ` from a modification `Λ₁` of `Λ₀` and a chain of type `μ - 1` from `Λ₁`. -/
private theorem cons {Λ₀' Λ₁ : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 B.obj) #{j | 0 < μ j} Λ₀' Λ₁) {g : B ⟶ C} {c : ℕ → WittLattice n C}
    (hc : IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) g c) :
    IsChain μ Λ₀ Λ (φ ≫ g)
      fun i ↦ i.casesOn ((perfectWittLatticeFunctor p n).map (φ ≫ g) Λ₀) c := by
  subst h₀
  have h₁ := h.awayNatCastBaseChange (WittVector.map g.hom.hom) (map_natCast _ p)
  have hc₀ : c 0 = Λ₁.awayNatCastBaseChange _ := hc.zero
  have h := isDemazureChain_casesOn_iff.mpr ⟨hc₀ ▸ h₁, hc.chain⟩
  rw [comp_iff, map_comp_apply]
  exact ⟨rfl, h, h.apply_sup_sub_one_add_one.symm.trans hc.last⟩

/-- The tail of a chain, as a chain from its second lattice. -/
private theorem tail {c : ℕ → WittLattice n B} (h : IsChain μ Λ₀ Λ φ c) :
    IsChain (μ - 1) (c 1) ((perfectWittLatticeFunctor p n).map φ Λ) (𝟙 B) fun i ↦ c (i + 1) where
  zero := congr($((perfectWittLatticeFunctor p n).map_id B) (c 1)).symm
  chain := h.chain.tail
  last := h.chain.apply_sup_sub_one_add_one.trans <| h.last.trans
    congr($((perfectWittLatticeFunctor p n).map_id B) _).symm

/-- The base change of the tail of a chain is a chain from the base change of its second lattice. -/
private theorem exists_tail {c : ℕ → WittLattice n B} (h : IsChain μ Λ₀ Λ φ c) (g : B ⟶ C) :
    ∃ d, IsChain (μ - 1) (c 1) ((perfectWittLatticeFunctor p n).map φ Λ) g d :=
  ⟨_, Category.id_comp g ▸ h.tail.map g⟩

/-- There is at most one chain of type zero. -/
private theorem eq_of_sup_eq_zero {c c' : ℕ → WittLattice n B} (hμ : univ.sup μ = 0)
    (h : IsChain μ Λ₀ Λ φ c) (h' : IsChain μ Λ₀ Λ φ c') : c = c' := by
  ext1 i
  rw [h.chain.eq_of_sup_le (hμ.trans_le i.zero_le), h'.chain.eq_of_sup_le (hμ.trans_le i.zero_le),
    h.last, h'.last]

end IsChain

/-! ### Natural functions on chains -/

/-- The functions that assign an element of `T` to every sequence of lattices over `T`, for every
perfect ring `T` over `A`. -/
private abbrev ChainFunction (n : ℕ) (A : PerfAlg.{u} p) : Type (u + 1) :=
  ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj

/-- The function `s` commutes with ring maps at the chains of type `μ` from `Λ₀` to `Λ`. -/
private def IsNatural (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) (s : ChainFunction n A) : Prop :=
  ∀ (T T' : PerfAlg.{u} p) (φ : A ⟶ T) (g : T ⟶ T') (c : ℕ → WittLattice n T),
    IsChain μ Λ₀ Λ φ c →
      s T' (φ ≫ g) (fun i ↦ (perfectWittLatticeFunctor p n).map g (c i)) = g.hom.hom (s T φ c)

/-- The function `s` has the same value at any two chains of type `μ` from `Λ₀` to `Λ` over the same
ring. -/
private def IsConstant (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) (s : ChainFunction n A) : Prop :=
  ∀ (T : PerfAlg.{u} p) (φ : A ⟶ T) (c c' : ℕ → WittLattice n T),
    IsChain μ Λ₀ Λ φ c → IsChain μ Λ₀ Λ φ c' → s T φ c = s T φ c'

/-- The value of `s` at every chain of type `μ` from `Λ₀` to `Λ`, over any ring, is the image of the
element `a` of the base ring. -/
private def HasValue (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A) (s : ChainFunction n A)
    (a : A.obj) : Prop :=
  ∀ (T : PerfAlg.{u} p) (φ : A ⟶ T) (c : ℕ → WittLattice n T),
    IsChain μ Λ₀ Λ φ c → s T φ c = φ.hom.hom a

/-- Natural functions on chains of type `μ`, between any two lattices, are constant. This is the
statement that is proved by induction. -/
private def NaturalFunctionsConstant (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) : Prop :=
  ∀ ⦃A : PerfAlg.{u} p⦄ ⦃Λ₀ Λ : WittLattice n A⦄ ⦃s : ChainFunction n A⦄,
    IsNatural μ Λ₀ Λ s → IsConstant μ Λ₀ Λ s

variable {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj}

/-- **Descent of functions along v-covers**: elements of the members of a finite v-covering family
that agree over every ring that receives two members come from an element of the base ring. -/
private theorem exists_map_eq_of_isVCover {κ : Type} [Finite κ] {B : κ → PerfAlg.{u} p}
    {f : ∀ k, A ⟶ B k} (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) {t : ∀ k, (B k).obj}
    (ht : ∀ k l (C : PerfAlg.{u} p) (g₁ : B k ⟶ C) (g₂ : B l ⟶ C), f k ≫ g₁ = f l ≫ g₂ →
      g₁.hom.hom (t k) = g₂.hom.hom (t l)) :
    ∃ a, ∀ k, (f k).hom.hom a = t k := by
  let F : PerfAlg.{u} p ⥤ Type u := (Functor.const _).obj PUnit
  have hF := PointModule.isVectorBundle_unit (p := p) (F := F)
  have := hF.projective (A := A) PUnit.unit
  obtain ⟨a, ha, -⟩ := hF.isCartesian.existsUnique_restrict_eq PUnit.unit f hf t
    fun k l C g₁ g₂ hg ↦ (PointModule.restrict_unit ..).trans
      ((ht k l C g₁ g₂ hg).trans (PointModule.restrict_unit ..).symm)
  exact ⟨a, fun k ↦ (PointModule.restrict_unit ..).symm.trans (ha k)⟩

/-- **A constant natural function is given by an element of the base ring**, if there are chains
over all fields. Chains exist locally for the v-topology, and the values at them descend. -/
private theorem exists_hasValue (hs : IsNatural μ Λ₀ Λ s) (hconst : IsConstant μ Λ₀ Λ s)
    (h : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : A ⟶ L), ∃ c, IsChain μ Λ₀ Λ ψ c) :
    ∃ a, HasValue μ Λ₀ Λ s a := by
  obtain ⟨B, f, hf, hc⟩ := exists_isVCover_and_isDemazureChain (S := {μ}) (Λ₀ := Λ₀) (Λ := Λ)
    fun L hL ψ ↦ ⟨μ, rfl, (h L hL ψ).imp fun c hc ↦ ⟨hc.zero, hc.chain, hc.last⟩⟩
  replace hc : ∀ k : ({μ} : Set (Fin n → ℕ)), ∃ c, IsChain μ Λ₀ Λ (f k) c := by
    rintro ⟨_, rfl⟩
    exact (hc _).imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2⟩
  choose c hc using hc
  obtain ⟨a, ha⟩ := exists_map_eq_of_isVCover hf (t := fun k ↦ s (B k) (f k) (c k))
    fun k l C g₁ g₂ hg ↦ by
      rw [← hs _ _ _ _ _ (hc k), ← hs _ _ _ _ _ (hc l), ← hg]
      exact hconst _ _ _ _ ((hc k).map g₁) (hg ▸ (hc l).map g₂)
  refine ⟨a, fun T φ d hd ↦ PerfAlg.eq_of_forall_isField fun L hL ψ ↦ ?_⟩
  let := hL.toField
  have : CharP L.obj p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr L.natCast_eq_zero
  obtain ⟨k, L', _, _, _, i, χ, hχ⟩ := RingHom.exists_perfectField_comp_eq p hf.comap_surjective
    ((φ ≫ ψ).hom.hom)
  let M : PerfAlg.{u} p :=
    ⟨.of L', isPerfectFpAlgebra_iff.mpr ⟨inferInstance, CharP.cast_eq_zero L' p⟩⟩
  let i' : L ⟶ M := ObjectProperty.homMk (CommRingCat.ofHom i)
  let χ' : B k ⟶ M := ObjectProperty.homMk (CommRingCat.ofHom χ)
  have hi : f k ≫ χ' = φ ≫ ψ ≫ i' := by
    ext a
    exact congr($hχ a)
  refine i.injective ?_
  have h₁ := hs _ _ _ (ψ ≫ i') _ hd
  have h₂ := hs _ _ _ χ' _ (hc k)
  have h₃ := hconst _ _ _ _ (hd.map (ψ ≫ i')) (hi ▸ (hc k).map χ')
  rw [← hi, h₂, ← ha, hi, h₁] at h₃
  exact h₃.trans congr($(hi).hom.hom a)

/-- If there are chains over all fields, then `s` has at most one value. -/
private theorem HasValue.eq {a a' : A.obj} (ha : HasValue μ Λ₀ Λ s a) (ha' : HasValue μ Λ₀ Λ s a')
    (h : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : A ⟶ L), ∃ c, IsChain μ Λ₀ Λ ψ c) :
    a = a' :=
  PerfAlg.eq_of_forall_isField fun L hL ψ ↦ by
    obtain ⟨c, hc⟩ := h L hL ψ
    rw [← ha L ψ c hc, ha' L ψ c hc]

/-- The function `d ↦ s (Λ₀, d 0, d 1, …)` on sequences of lattices over rings over `B`. -/
private noncomputable def shift (Λ₀ : WittLattice n A) (s : ChainFunction n A) (φ : A ⟶ B) :
    ChainFunction n B :=
  fun T g c ↦ s T (φ ≫ g) fun i ↦ i.casesOn ((perfectWittLatticeFunctor p n).map (φ ≫ g) Λ₀) c

/-- For a modification `Λ₁` of `Λ₀`, the function `d ↦ s (Λ₀, d 0, d 1, …)` is natural on chains of
type `μ - 1` from `Λ₁` to `Λ`. -/
private theorem IsNatural.shift (hs : IsNatural μ Λ₀ Λ s) (φ : A ⟶ B) {Λ₀' Λ₁ : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 B.obj) #{j | 0 < μ j} Λ₀' Λ₁) :
    IsNatural (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) (shift Λ₀ s φ) := by
  intro T T' ψ g c hc
  rw [AffineGrassmannian.shift, AffineGrassmannian.shift, ← hs _ _ _ g _ (hc.cons h₀ h),
    Category.assoc]
  congr 1
  ext1 i
  cases i with
  | zero =>
    exact (congrArg (fun χ ↦ (perfectWittLatticeFunctor p n).map χ Λ₀)
      (Category.assoc φ ψ g).symm).trans (map_comp_apply _ _ _)
  | succ i => rfl

/-- Values are stable under base change. -/
private theorem HasValue.map {a : A.obj} (h : HasValue μ Λ₀ Λ s a) (g : A ⟶ B) :
    HasValue μ ((perfectWittLatticeFunctor p n).map g Λ₀) ((perfectWittLatticeFunctor p n).map g Λ)
      (fun T φ ↦ s T (g ≫ φ)) (g.hom.hom a) :=
  fun T φ c hc ↦ h T (g ≫ φ) c (IsChain.comp_iff.mpr hc)

/-- The functions given by `shift` are compatible with changes of the base ring. -/
private theorem shift_comp (φ : A ⟶ B) (g : B ⟶ C) :
    (fun (T : PerfAlg.{u} p) (ψ : C ⟶ T) ↦ shift Λ₀ s φ T (g ≫ ψ)) = shift Λ₀ s (φ ≫ g) := by
  ext T ψ c
  simp only [shift, Category.assoc]

/-! ### The function on the space of second lattices -/

/-- The common value of `s` on the chains `Λ₀, d 0, d 1, …`, for the chains `d` of type `μ - 1` from
`Λ₁` to `Λ`, or an arbitrary element if there is no such value. -/
private noncomputable def firstStepValue (μ : Fin n → ℕ) (Λ₀ Λ : WittLattice n A)
    (s : ChainFunction n A) (φ : A ⟶ B) (Λ₁ : WittLattice n B) : B.obj :=
  Classical.epsilon (HasValue (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) (shift Λ₀ s φ))

/-- If `s` is constant on the chains that start with `Λ₀` and `Λ₁`, and such chains exist over all
fields, then their common value exists. -/
private theorem hasValue_firstStepValue (hconst : NaturalFunctionsConstant.{u} p (μ - 1))
    (hs : IsNatural μ Λ₀ Λ s) {Λ₀' Λ₁ : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 B.obj) #{j | 0 < μ j} Λ₀' Λ₁)
    (hΛ : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : B ⟶ L), ∃ c,
      IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) ψ c) :
    HasValue (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) (shift Λ₀ s φ)
      (firstStepValue μ Λ₀ Λ s φ Λ₁) :=
  Classical.epsilon_spec (exists_hasValue (hs.shift φ h₀ h) (hconst (hs.shift φ h₀ h)) hΛ)

/-- The value of `s` at a chain is the one that belongs to its second lattice. -/
private theorem apply_eq_firstStepValue (hconst : NaturalFunctionsConstant.{u} p (μ - 1))
    (hs : IsNatural μ Λ₀ Λ s)
    {c : ℕ → WittLattice n B} (hc : IsChain μ Λ₀ Λ φ c) :
    s B φ c = firstStepValue μ Λ₀ Λ s φ (c 1) := by
  have h := hasValue_firstStepValue hconst hs rfl (hc.zero ▸ hc.chain 0) fun _ _ ↦
    hc.exists_tail
  refine .trans ?_ (h B (𝟙 B) _ hc.tail)
  rw [shift, Category.comp_id, ← hc.zero]
  congr 1
  ext1 i
  cases i <;> rfl

/-- The value of `s` on the chains with a given second lattice is natural in the ring. -/
private theorem firstStepValue_comp (hconst : NaturalFunctionsConstant.{u} p (μ - 1))
    (hs : IsNatural μ Λ₀ Λ s) {Λ₀' Λ₁ : WittLattice n B}
    (h₀ : (perfectWittLatticeFunctor p n).map φ Λ₀ = Λ₀')
    (h : IsModification (p : 𝕎 B.obj) #{j | 0 < μ j} Λ₀' Λ₁)
    (hΛ : ∀ (L : PerfAlg.{u} p) (_ : IsField L.obj) (ψ : B ⟶ L), ∃ c,
      IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) ψ c) (g : B ⟶ C) :
    firstStepValue μ Λ₀ Λ s (φ ≫ g) ((perfectWittLatticeFunctor p n).map g Λ₁) =
      g.hom.hom (firstStepValue μ Λ₀ Λ s φ Λ₁) := by
  have hΛ' (L : PerfAlg.{u} p) (hL : IsField L.obj) (ψ : C ⟶ L) : ∃ c, IsChain (μ - 1)
      ((perfectWittLatticeFunctor p n).map g Λ₁)
      ((perfectWittLatticeFunctor p n).map (φ ≫ g) Λ) ψ c := by
    refine (hΛ L hL (g ≫ ψ)).imp fun c hc ↦ ?_
    rwa [map_comp_apply, ← IsChain.comp_iff]
  have hval := (hasValue_firstStepValue hconst hs h₀ h hΛ).map g
  rw [shift_comp, ← map_comp_apply] at hval
  refine (hasValue_firstStepValue hconst hs ?_ (h.awayNatCastBaseChange _ (map_natCast _ p))
    hΛ').eq hval hΛ'
  rw [map_comp_apply, h₀]
  rfl

/-! ### The induction -/

/-- Natural functions on Demazure chains of any type are constant. -/
private theorem naturalFunctionsConstant (μ : Fin n → ℕ) : NaturalFunctionsConstant.{u} p μ := by
  induction hm : univ.sup μ using Nat.strong_induction_on generalizing μ with | _ m ih
  intro A Λ₀ Λ s hs T φ c c' hc hc'
  obtain h₀ | h₀ := Nat.eq_zero_or_pos (univ.sup μ)
  · rw [hc.eq_of_sup_eq_zero h₀ hc']
  have hlt : univ.sup (μ - 1) < m := hm ▸ (Finset.sup_lt_iff h₀).mpr fun j _ ↦
    (Nat.sub_le_sub_right (le_sup (mem_univ j)) 1).trans_lt (Nat.sub_lt h₀ one_pos)
  have hconst := ih _ hlt (μ - 1) rfl
  -- The two forms of the condition that a lattice `Λ₁` is a first step.
  have hfields {T : PerfAlg.{u} p} {φ : A ⟶ T} {Λ₁ : WittLattice n T} {L : PerfAlg.{u} p}
      {ψ : T ⟶ L} {d : ℕ → WittLattice n L} :
      IsChain (μ - 1) Λ₁ ((perfectWittLatticeFunctor p n).map φ Λ) ψ d ↔
        d 0 = (perfectWittLatticeFunctor p n).map ψ Λ₁ ∧ IsDemazureChain (p : 𝕎 L.obj) (μ - 1) d ∧
          d (univ.sup (μ - 1)) = (perfectWittLatticeFunctor p n).map (φ ≫ ψ) Λ := by
    rw [map_comp_apply]
    exact ⟨fun h ↦ ⟨h.zero, h.chain, h.last⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [apply_eq_firstStepValue hconst hs hc, apply_eq_firstStepValue hconst hs hc']
  exact apply_eq_of_exists_isDemazureChain_sub_one (s := fun T ↦ firstStepValue μ Λ₀ Λ s)
    (fun T T' φ g Λ₀' Λ₁ h₀ h hΛ ↦ firstStepValue_comp hconst hs h₀ h
      (fun L hL ψ ↦ (hΛ L hL ψ).imp fun _ ↦ hfields.mpr) g) φ rfl (hc.zero ▸ hc.chain 0)
    (hc'.zero ▸ hc'.chain 0) (fun _ _ ψ ↦ (hc.exists_tail ψ).imp fun _ ↦ hfields.mp)
    fun _ _ ψ ↦ (hc'.exists_tail ψ).imp fun _ ↦ hfields.mp

/-- **Functions on spaces of Demazure chains are constant.** Let `Λ₀` and `Λ` be Witt vector
lattices over a perfect ring `A` with `p = 0`. Let `s` assign an element of `T` to every sequence of
lattices over `T`, for every perfect ring `T` over `A`, and suppose that `s` commutes with ring maps
at all Demazure chains of type `μ` from `Λ₀` to `Λ`. Then `s` has the same value at any two such
chains over the same ring `T`. If `A` is a field, this is the statement of [BS17, Lemmas 7.13 and
7.14] in degree zero, for the fibre of the Demazure resolution over the point `Λ`. -/
theorem apply_eq_of_isDemazureChain {μ : Fin n → ℕ} {Λ₀ Λ : WittLattice n A}
    {s : ∀ (T : PerfAlg.{u} p) (_ : A ⟶ T), (ℕ → WittLattice n T) → T.obj}
    (hs : ∀ (T T' : PerfAlg.{u} p) (φ : A ⟶ T) (g : T ⟶ T') (c : ℕ → WittLattice n T),
      c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀ → IsDemazureChain (p : 𝕎 T.obj) μ c →
      c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ →
        s T' (φ ≫ g) (fun i ↦ (perfectWittLatticeFunctor p n).map g (c i)) = g.hom.hom (s T φ c))
    {T : PerfAlg.{u} p} (φ : A ⟶ T) {c c' : ℕ → WittLattice n T}
    (h₀ : c 0 = (perfectWittLatticeFunctor p n).map φ Λ₀) (hc : IsDemazureChain (p : 𝕎 T.obj) μ c)
    (h₁ : c (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ)
    (h₀' : c' 0 = (perfectWittLatticeFunctor p n).map φ Λ₀)
    (hc' : IsDemazureChain (p : 𝕎 T.obj) μ c')
    (h₁' : c' (univ.sup μ) = (perfectWittLatticeFunctor p n).map φ Λ) :
    s T φ c = s T φ c' :=
  naturalFunctionsConstant μ (fun T T' φ g c h ↦ hs T T' φ g c h.zero h.chain h.last) T φ c c'
    ⟨h₀, hc, h₁⟩ ⟨h₀', hc', h₁'⟩

end TauCeti.AffineGrassmannian
