/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.DeterminantLine.Canonical
import TauCeti.FieldTheory.Perfect
import TauCeti.RingTheory.Filtration.Demazure.CompleteFlag
import TauCeti.RingTheory.Filtration.Demazure.ProjectiveDimension
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Pi
import TauCeti.RingTheory.RingHom.VCover.ValuationRing
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.DemazureFiltration.ValuationRing
import TauCeti.RingTheory.WittVector.Units

/-!
# Existence of canonical isomorphisms of determinant lines over Witt vectors

Let `A` be a perfect ring in which `p = 0`, for instance a perfect `𝔽_p`-algebra, and let `Q` be a
module over `W(A)`. This file shows that for any two Demazure filtrations `F` and `G` of `Q` for the
ideal `(p)`, of any types, there is a unique canonical isomorphism between their determinant lines
(`TauCeti.WittVector.existsUnique_isCanonicalDetLineEquiv`): it is compatible at every perfect field
`K` under `A` with the isomorphisms of both determinant lines over `K` with the determinant of the
`p`-adic graded module of `W(K) ⊗ Q` (`TauCeti.WittVector.IsCanonicalDetLineEquiv`). So the
determinant line depends only on `Q`, up to a unique isomorphism. For a lattice `Λ ⊆ W(A)ⁿ` and
`Q = W(A)ⁿ ⧸ Λ`, which has Demazure filtrations locally for the v-topology but no distinguished one,
this gives the determinant line of `Λ`.

Uniqueness is `TauCeti.WittVector.IsCanonicalDetLineEquiv.eq`. For the existence, which is local for
the v-topology, one may assume that `A` is a product of perfect valuation rings `V i`, possibly
infinite, with fields of fractions `K i`. Over such a ring Demazure filtrations of `Q` of a given
type are the same as families of Demazure filtrations of the `W(K i) ⊗ Q`
(`TauCeti.WittVector.existsUnique_demazureFiltration_pi_valuationRing`).

* At each `K i`, the filtrations `F` and `G` are refined by complete flags. These come from
  complete flags `F'` and `G'` of `Q`, which refine `F` and `G`. So there are canonical isomorphisms
  for `F`, `F'` and for `G`, `G'`
  (`TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_refines`).
* Over the `K i`, the flags `F'` and `G'` are connected by families of complete flags which differ
  from one another in one step, the same for all `i`
  (`Ideal.DemazureFiltration.reflTransGen_completeFlag`). These families come from complete flags of
  `Q`. So one may assume that `F'` and `G'` differ in the `j`-th step only.
* The product of the `V i` decomposes into the product over the `i` for which `F'` and `G'` are
  different at `K i` and the product over the other `i`. Over the second factor, `F' = G'`. Over the
  first one, the steps of `F' ⊓ G'` are those of `F'` other than the `j`-th one, so `F'` and `G'`
  both refine `F' ⊓ G'`.

## Main results

* `TauCeti.WittVector.existsUnique_isCanonicalDetLineEquiv`: existence and uniqueness of the
  canonical isomorphism between the determinant lines of two Demazure filtrations.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 6.2, 6.11 and 8.8.
-/

public section

open Finset Function TensorProduct _root_.WittVector

universe u

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

/-! ### Filtrations which differ in one step -/

section Detection

variable {A : Type u} [CommRing A] {I : Ideal (WittVector p A)} {Q : Type*} [AddCommGroup Q]
  [Module (WittVector p A) Q] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ}

/-- Let `F` and `G` be Demazure filtrations which agree except in the step `j`. If the intersection
of their `j`-th steps is a step of `F` and a step of `G`, there is a canonical isomorphism of their
determinant lines, since both refine `F ⊓ G`. -/
private theorem exists_isCanonicalDetLineEquiv_of_inf_N_eq (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ}
    (h : ∀ k ≠ j, F.N k = G.N k) (hF : F.N j ⊓ G.N j = F.N l) (hG : F.N j ⊓ G.N j = G.N l) :
    ∃ e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  refine exists_isCanonicalDetLineEquiv_of_refines hI F G (F.toFiltration ⊓ G.toFiltration)
    (h := univ.sup μ) (by simp) (by simp [F.N_sup_eq_bot]) (fun i _ ↦ ?_) fun i _ ↦ ?_
  · obtain rfl | hi := eq_or_ne i j
    · exact ⟨l, hF⟩
    · exact ⟨i, by simp [h i hi]⟩
  · obtain rfl | hi := eq_or_ne i j
    · exact ⟨l, hG⟩
    · exact ⟨i, by simp [h i hi]⟩

variable [PerfectRing A p] (hA : (p : A) = 0) (hI : I = Ideal.span {(p : WittVector p A)})
  {ι : Type*} {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, IsReduced (K i)]
  [∀ i, Algebra (WittVector p A) (WittVector p (K i))] {f : ∀ i, A →+* K i}
  (hf : Injective (RingHom.pi f))
  (halg : ∀ i, algebraMap (WittVector p A) (WittVector p (K i)) = WittVector.map (f i))
  (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ}

include hA hI hf halg

/-- The steps of a Demazure filtration are detected by a jointly injective family of homomorphisms
`A → K i` to reduced rings. This is `TauCeti.WittVector.mem_demazureFiltration_N_iff_of_injective`
for a variable ideal. -/
private theorem mem_N_of_forall_one_tmul_mem {x : Q}
    (hx : ∀ i, (1 : 𝕎 (K i)) ⊗ₜ[𝕎 A] x ∈ (F.N j).baseChange (𝕎 (K i))) : x ∈ F.N j := by
  subst hI
  exact (mem_demazureFiltration_N_iff_of_injective hA hf halg F j x).2 hx

/-- Two steps of Demazure filtrations are equal if their base changes to all `W(K i)` are. -/
private theorem N_eq_of_forall_baseChange_eq
    (h : ∀ i, (F.N j).baseChange (𝕎 (K i)) = (G.N l).baseChange (𝕎 (K i))) : F.N j = G.N l :=
  le_antisymm
    (fun _ hx ↦ mem_N_of_forall_one_tmul_mem hA hI hf halg G fun i ↦
      h i ▸ Submodule.tmul_mem_baseChange_of_mem _ hx)
    (fun _ hx ↦ mem_N_of_forall_one_tmul_mem hA hI hf halg F fun i ↦
      h i ▸ Submodule.tmul_mem_baseChange_of_mem _ hx)

/-- The intersection of the `j`-th steps of `F` and `G` is the `l`-th step of `F`, for some `l ≥ j`,
if this holds for the base changes to all `W(K i)`. -/
private theorem inf_N_eq_of_forall_baseChange_eq
    (h : ∀ i, (F.N j).baseChange (𝕎 (K i)) ⊓ (G.N j).baseChange (𝕎 (K i)) =
      (F.N l).baseChange (𝕎 (K i))) : F.N j ⊓ G.N j = F.N l := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf (fun x hx ↦ ?_) fun x hx ↦ ?_)
  · exact mem_N_of_forall_one_tmul_mem hA hI hf halg F fun i ↦ h i ▸
      ⟨Submodule.tmul_mem_baseChange_of_mem _ hx.1, Submodule.tmul_mem_baseChange_of_mem _ hx.2⟩
  · exact mem_N_of_forall_one_tmul_mem hA hI hf halg F fun i ↦
      ((h i).ge (Submodule.tmul_mem_baseChange_of_mem _ hx)).1
  · exact mem_N_of_forall_one_tmul_mem hA hI hf halg G fun i ↦
      ((h i).ge (Submodule.tmul_mem_baseChange_of_mem _ hx)).2

end Detection

/-- Let `A → B → C` be ring homomorphisms. If the intersection of two submodules over `C` is a third
one, this remains true if the base change to `C` is computed in two steps. -/
private theorem inf_baseChange_baseChange_eq {A B C M : Type*} [CommRing A] [CommRing B]
    [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] [AddCommGroup M]
    [Module A M] {N N' L : Submodule A M}
    (h : N.baseChange C ⊓ N'.baseChange C = L.baseChange C) :
    (N.baseChange B).baseChange C ⊓ (N'.baseChange B).baseChange C =
      (L.baseChange B).baseChange C := by
  let ε := AlgebraTensorModule.cancelBaseChange A B C C M
  have hε (N : Submodule A M) :
      ((N.baseChange B).baseChange C).map ε.toLinearMap = N.baseChange C := by simp [ε]
  apply Submodule.map_injective_of_injective ε.injective
  rw [Submodule.map_inf _ ε.injective, hε, hε, hε, h]

/-! ### Products of perfect rings -/

section Pi

variable {ι : Type u} {V K : ι → Type u} [∀ i, CommRing (V i)] [∀ i, CharP (V i) p]
  [∀ i, PerfectRing (V i) p] {I : Ideal (WittVector p (∀ i, V i))} {Q : Type*} [AddCommGroup Q]
  [Module (WittVector p (∀ i, V i)) Q] {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ}
  {ν : κ' → ℕ}

section Split

variable (hI : I = Ideal.span {(p : WittVector p (∀ i, V i))}) [∀ i, CommRing (K i)]
  [∀ i, IsReduced (K i)] [∀ i, Algebra (WittVector p (∀ i, V i)) (WittVector p (K i))]
  {g : ∀ i, V i →+* K i} (hg : ∀ i, Injective (g i))
  (halg : ∀ i, algebraMap (WittVector p (∀ i, V i)) (WittVector p (K i)) =
    WittVector.map ((g i).comp (Pi.evalRingHom V i)))
  (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) {j l : ℕ}
  (h : ∀ k ≠ j, F.N k = G.N k)

include hg halg h

/-- Let `F` and `G` be Demazure filtrations over the Witt vectors of a product of perfect rings
`V i`, which agree except in the step `j`, and let `S` be a set of indices `i`. If for all `i ∈ S`
the intersection of the `j`-th steps over `W(K i)` is the `l`-th step of both filtrations, there is
a canonical isomorphism over the product of the `V i` for `i ∈ S`. -/
private theorem exists_isCanonicalDetLineEquiv_baseChange_subtype (S : Set ι)
    (hF : ∀ i ∈ S, (F.N j).baseChange (𝕎 (K i)) ⊓ (G.N j).baseChange (𝕎 (K i)) =
      (F.N l).baseChange (𝕎 (K i)))
    (hG : ∀ i ∈ S, (G.N j).baseChange (𝕎 (K i)) ⊓ (F.N j).baseChange (𝕎 (K i)) =
      (G.N l).baseChange (𝕎 (K i)))
    [Algebra (𝕎 (∀ i, V i)) (𝕎 (∀ i : S, V i))]
    (hS : algebraMap (𝕎 (∀ i, V i)) (𝕎 (∀ i : S, V i)) =
      WittVector.map (RingHom.pi fun i : S ↦ Pi.evalRingHom V i))
    (hinj : Injective (I.subtype.lTensor (𝕎 (∀ i : S, V i)))) :
    ∃ e, IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast])
      (F.baseChange (𝕎 (∀ i : S, V i)) hinj) (G.baseChange (𝕎 (∀ i : S, V i)) hinj) e := by
  let f (i : S) : (∀ i : S, V i) →+* K i := (g i).comp (Pi.evalRingHom _ i)
  let (i : S) := (WittVector.map (p := p) (f i)).toAlgebra
  have (i : S) : IsScalarTower (𝕎 (∀ i, V i)) (𝕎 (∀ i : S, V i)) (𝕎 (K i)) :=
    .of_algebraMap_eq fun a ↦ by
      ext n
      simp [RingHom.algebraMap_toAlgebra, halg, hS, map_coeff, f]
  have hp : (p : ∀ i : S, V i) = 0 := funext fun i ↦ CharP.cast_eq_zero (V i) p
  have hf : Injective (RingHom.pi f) := Injective.piMap fun i ↦ hg i
  have hI' : I.map (algebraMap _ (𝕎 (∀ i : S, V i))) = Ideal.span {(p : 𝕎 (∀ i : S, V i))} := by
    rw [hI, Ideal.map_span_natCast]
  have hF' := inf_N_eq_of_forall_baseChange_eq hp hI' hf (fun _ ↦ rfl) (F.baseChange _ hinj)
    (G.baseChange _ hinj) fun i ↦ by simpa using inf_baseChange_baseChange_eq (hF i i.property)
  have hG' := inf_N_eq_of_forall_baseChange_eq hp hI' hf (fun _ ↦ rfl) (G.baseChange _ hinj)
    (F.baseChange _ hinj) fun i ↦ by simpa using inf_baseChange_baseChange_eq (hG i i.property)
  exact exists_isCanonicalDetLineEquiv_of_inf_N_eq _ _ _ (fun k hk ↦ by simp [h k hk]) hF'
    ((inf_comm _ _).trans hG')

/-- Let `F` and `G` be Demazure filtrations over the Witt vectors of a product of perfect rings
`V i`, which agree except in the step `j`. If over each `W(K i)` either the `j`-th steps agree as
well, or their intersection is the next step, there is a canonical isomorphism of the determinant
lines of `F` and `G`. -/
private theorem exists_isCanonicalDetLineEquiv_of_forall_eq_or_inf_eq
    (hj : ∀ i, (F.N j).baseChange (𝕎 (K i)) = (G.N j).baseChange (𝕎 (K i)) ∨
      (F.N j).baseChange (𝕎 (K i)) ⊓ (G.N j).baseChange (𝕎 (K i)) =
        (F.N (j + 1)).baseChange (𝕎 (K i))) :
    ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  classical
  -- The product decomposes into two factors: the `j`-th steps agree at the indices in `S true`, and
  -- they do not agree at the indices in `S false`.
  let S (b : Bool) : Set ι := {i | decide
    ((F.N j).baseChange (𝕎 (K i)) = (G.N j).baseChange (𝕎 (K i))) = b}
  let ρ (b : Bool) : (∀ i, V i) →+* ∀ i : S b, V i := RingHom.pi fun i ↦ Pi.evalRingHom V i
  have hρ : Bijective (RingHom.pi ρ) := by
    refine ⟨fun x y hxy ↦ funext fun i ↦ congrFun (congrFun hxy _) (⟨i, rfl⟩ : S _), fun y ↦
      ⟨fun i ↦ y _ ⟨i, rfl⟩, funext fun b ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩⟩
    obtain rfl : _ = b := hi
    rfl
  have (b : Bool) : IsReduced (∀ i : S b, V i) := isReduced_of_perfectRing _ p
  let (b : Bool) := (WittVector.map (p := p) (ρ b)).toAlgebra
  refine exists_isCanonicalDetLineEquiv_of_isVCover (funext fun i ↦ CharP.cast_eq_zero (V i) p) hI
    F G (.of_bijective hρ) (fun _ ↦ rfl)
    (fun b ↦ lTensor_subtype_injective_of_eq_span_p hI _) fun b ↦ ?_
  cases b with
  | true =>
    have hS (i) (hi : i ∈ S true) := of_decide_eq_true hi
    exact exists_isCanonicalDetLineEquiv_baseChange_subtype hI hg halg F G h (l := j) _
      (fun i hi ↦ by simp [hS i hi]) (fun i hi ↦ by simp [hS i hi]) rfl _
  | false =>
    have hS (i) (hi : i ∈ S false) := (hj i).resolve_left (of_decide_eq_false hi)
    exact exists_isCanonicalDetLineEquiv_baseChange_subtype hI hg halg F G h _ hS
      (fun i hi ↦ by rw [inf_comm, ← h (j + 1) (by simp), hS i hi]) rfl _

end Split

/-! ### Complete flags over products of valuation rings -/

section Flag

variable [∀ i, Field (K i)] [∀ i, Algebra (V i) (K i)] [∀ i, IsFractionRing (V i) (K i)]
  [∀ i, Algebra (WittVector p (∀ i, V i)) (WittVector p (K i))]
  (halg : ∀ i, algebraMap (WittVector p (∀ i, V i)) (WittVector p (K i)) =
    WittVector.map ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i)))
  (hI : I = Ideal.span {(p : WittVector p (∀ i, V i))}) {d : ℕ}

include hI in
/-- For a perfect ring `V i` of characteristic `p` with field of fractions `K i`, the ideal `(p)` of
`W(K i)` is maximal. -/
private theorem isMaximal_map_of_isFractionRing (i : ι) :
    (I.map (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)))).IsMaximal :=
  have := charP_of_injective_algebraMap (IsFractionRing.injective (V i) (K i)) p
  have := IsFractionRing.perfectRing (V i) (K := K i) p
  isMaximal_map_of_eq_span_p hI (K i)

include halg

/-- Let `F` and `G` be complete flags over the Witt vectors of a product of perfect rings `V i` with
fields of fractions `K i`, whose base changes to the `W(K i)` agree except in the step `j`. Then
there is a canonical isomorphism of the determinant lines of `F` and `G`. -/
private theorem exists_isCanonicalDetLineEquiv_of_forall_ne
    (F G : I.DemazureFiltration (fun _ : Unit ↦ d) Q) {j : ℕ}
    (h : ∀ i, ∀ k ≠ j, (F.N k).baseChange (𝕎 (K i)) = (G.N k).baseChange (𝕎 (K i))) :
    ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  have hinj (i : ι) := IsFractionRing.injective (V i) (K i)
  have hFG (k : ℕ) (hk : k ≠ j) : F.N k = G.N k :=
    N_eq_of_forall_baseChange_eq (funext fun i ↦ CharP.cast_eq_zero (V i) p) hI
      (by exact Injective.piMap hinj) halg F G fun i ↦ h i k hk
  refine exists_isCanonicalDetLineEquiv_of_forall_eq_or_inf_eq hI hinj halg F G hFG fun i ↦
    or_iff_not_imp_left.2 fun hne ↦ ?_
  -- Two different submodules over `W(K i)` which cover the same submodule intersect in it.
  have := isMaximal_map_of_isFractionRing (K := K) hI i
  have hF := (F.baseChange (𝕎 (K i)) (lTensor_subtype_injective_of_eq_span_p hI _)).isCovByChain
  have hG := (G.baseChange (𝕎 (K i)) (lTensor_subtype_injective_of_eq_span_p hI _)).isCovByChain
  simp only [Ideal.DemazureFiltration.baseChange_N] at hF hG
  have hjd : j < d := by
    by_contra! hjd
    exact hne ((hF.eq_of_le j hjd).trans (hG.eq_of_le j hjd).symm)
  have hG' := hG.covBy j hjd
  rw [← h i (j + 1) (by simp)] at hG'
  exact (hF.covBy j hjd).ofDual.wcovBy.inf_eq hG'.ofDual.wcovBy hne

variable [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)]

include hI in
/-- Let `Q` be a module over the Witt vectors of a product of perfect valuation rings `V i` with
fields of fractions `K i`. If `Q` has a Demazure filtration `F` of some type, every family of
Demazure filtrations of type `ν` of the `W(K i) ⊗ Q` comes from a unique one of `Q`. This is
`TauCeti.WittVector.existsUnique_demazureFiltration_pi_valuationRing` for a variable ideal. -/
private theorem existsUnique_forall_baseChange_N_eq (F : I.DemazureFiltration μ Q)
    (Φ : ∀ i, (I.map (algebraMap (𝕎 (∀ i, V i)) (𝕎 (K i)))).DemazureFiltration ν
      (𝕎 (K i) ⊗[𝕎 (∀ i, V i)] Q)) :
    ∃! G : I.DemazureFiltration ν Q, ∀ i k, (G.N k).baseChange (𝕎 (K i)) = (Φ i).N k := by
  subst hI
  have : IsReduced (∀ i, V i) := isReduced_of_perfectRing _ p
  simpa only [Ideal.DemazureFiltration.ext_iff, Ideal.DemazureFiltration.baseChange_N] using
    existsUnique_demazureFiltration_pi_valuationRing halg
      (Ideal.DemazureFiltration.isFPD_one_of_span_singleton p_mem_nonZeroDivisors_of_isReduced F)
      (F.isTorsion'_powers (Ideal.mem_span_singleton_self _)) Φ

/-- Over the Witt vectors of a product of perfect valuation rings, there is a canonical isomorphism
of the determinant lines of any two complete flags of the same length. -/
private theorem exists_isCanonicalDetLineEquiv_completeFlag
    (F G : I.DemazureFiltration (fun _ : Unit ↦ d) Q) :
    ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  have hinj (i : ι) := lTensor_subtype_injective_of_eq_span_p hI (K i)
  have := isMaximal_map_of_isFractionRing (K := K) hI
  -- Every family `Φ` of complete flags over the `W(K i)` comes from a complete flag `σ Φ` of `Q`.
  have hex := existsUnique_forall_baseChange_N_eq (K := K) halg hI (ν := fun _ : Unit ↦ d) F
  choose σ hσ using fun Φ ↦ (hex Φ).exists
  have hσ' (F : I.DemazureFiltration (fun _ : Unit ↦ d) Q) :
      σ (fun i ↦ F.baseChange (𝕎 (K i)) (hinj i)) = F :=
    (hex _).unique (hσ _) fun i k ↦ by simp
  rw [← hσ' F, ← hσ' G]
  -- The two families are connected by families which differ in one step.
  generalize (fun i ↦ F.baseChange (𝕎 (K i)) (hinj i)) = Φ,
    (fun i ↦ G.baseChange (𝕎 (K i)) (hinj i)) = Ψ
  induction Ideal.DemazureFiltration.reflTransGen_completeFlag Φ Ψ with
  | refl => exact ⟨_, .refl hI _⟩
  | tail _ h ih =>
    obtain ⟨j, hj⟩ := h
    obtain ⟨e, he⟩ := ih
    obtain ⟨e', he'⟩ := exists_isCanonicalDetLineEquiv_of_forall_ne halg hI (σ _) (σ _) (j := j)
      fun i k hk ↦ (hσ _ i k).trans ((hj i k hk).trans (hσ _ i k).symm)
    exact ⟨_, he.trans he'⟩

/-- Over the Witt vectors of a product of perfect valuation rings, for every Demazure filtration `F`
there are a complete flag and a canonical isomorphism from the determinant line of `F` to that of
the flag. -/
private theorem exists_completeFlag_isCanonicalDetLineEquiv (F : I.DemazureFiltration μ Q)
    (hd : ∑ j, μ j = d) :
    ∃ (F' : I.DemazureFiltration (fun _ : Unit ↦ d) Q) (e : _),
      IsCanonicalDetLineEquiv hI F F' e := by
  subst hd
  have := isMaximal_map_of_isFractionRing (K := K) hI
  -- Refine the filtrations over the `W(K i)`. The resulting flags come from a flag `F'` of `Q`.
  choose Φ hΦ using fun i ↦ (F.baseChange (𝕎 (K i))
    (lTensor_subtype_injective_of_eq_span_p hI _)).exists_completeFlag_forall_N_eq
  obtain ⟨F', hF', -⟩ := existsUnique_forall_baseChange_N_eq halg hI F Φ
  refine ⟨F', exists_isCanonicalDetLineEquiv_of_refines hI F F' F.toFiltration F.N_zero
    F.N_sup_eq_bot (fun i _ ↦ ⟨i, rfl⟩) fun i _ ↦ ⟨∑ j, min i (μ j), ?_⟩⟩
  exact N_eq_of_forall_baseChange_eq (funext fun i ↦ CharP.cast_eq_zero (V i) p) hI
    (by exact Injective.piMap fun i ↦ IsFractionRing.injective (V i) (K i)) halg F F' fun k ↦ by
      rw [hF', ← hΦ, Ideal.DemazureFiltration.baseChange_N]

end Flag

/-- Over the Witt vectors of a product of perfect valuation rings, there is a canonical isomorphism
of the determinant lines of any two Demazure filtrations of the same module. -/
private theorem exists_isCanonicalDetLineEquiv_pi [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)]
    (hI : I = Ideal.span {(p : 𝕎 (∀ i, V i))}) (F : I.DemazureFiltration μ Q)
    (G : I.DemazureFiltration ν Q) : ∃ e, IsCanonicalDetLineEquiv hI F G e := by
  obtain hι | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · -- The zero ring has no homomorphism to a field, and all modules over it are zero.
    have := Module.subsingleton (𝕎 (∀ i, V i) ⧸ I) F.detLine
    have := Module.subsingleton (𝕎 (∀ i, V i) ⧸ I) G.detLine
    exact ⟨0, (isCanonicalDetLineEquiv_iff hI).2 fun K _ _ _ _ φ _ ↦
      (not_nontrivial (∀ i, V i) φ.domain_nontrivial).elim⟩
  let K (i : ι) := FractionRing (V i)
  let (i : ι) := (WittVector.map (p := p)
    ((algebraMap (V i) (K i)).comp (Pi.evalRingHom V i))).toAlgebra
  -- Both types have the same total, the length of `W(K i) ⊗ Q`.
  have := isMaximal_map_of_isFractionRing (K := K) hI i
  have hinj := lTensor_subtype_injective_of_eq_span_p hI (K i)
  have hd : ∑ j, ν j = ∑ j, μ j := mod_cast
    (G.baseChange _ hinj).length_eq_sum.symm.trans (F.baseChange _ hinj).length_eq_sum
  obtain ⟨F', e, he⟩ := exists_completeFlag_isCanonicalDetLineEquiv (K := K) (fun _ ↦ rfl) hI F rfl
  obtain ⟨G', e', he'⟩ := exists_completeFlag_isCanonicalDetLineEquiv (K := K) (fun _ ↦ rfl) hI G hd
  obtain ⟨e'', he''⟩ :=
    exists_isCanonicalDetLineEquiv_completeFlag (K := K) (fun _ ↦ rfl) hI F' G'
  exact ⟨_, (he.trans he'').trans he'.symm⟩

end Pi

/-! ### The main result -/

/-- **Existence and uniqueness of canonical isomorphisms.** Let `A` be a perfect ring in which
`p = 0`, and let `F` and `G` be Demazure filtrations, of any types, of a `W(A)`-module `Q` for the
ideal `(p)`. There is a unique canonical isomorphism of the determinant lines of `F` and `G`. By
uniqueness, these isomorphisms are compatible with composition and with base change; see
`TauCeti.WittVector.IsCanonicalDetLineEquiv.trans` and
`TauCeti.WittVector.IsCanonicalDetLineEquiv.baseChange`. -/
theorem existsUnique_isCanonicalDetLineEquiv {A : Type u} [CommRing A] [PerfectRing A p]
    {I : Ideal (𝕎 A)} {Q : Type*} [AddCommGroup Q] [Module (𝕎 A) Q] {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {μ : κ → ℕ} {ν : κ' → ℕ} (hA : (p : A) = 0) (hI : I = Ideal.span {(p : 𝕎 A)})
    (F : I.DemazureFiltration μ Q) (G : I.DemazureFiltration ν Q) :
    ∃! e : F.detLine ≃ₗ[𝕎 A ⧸ I] G.detLine, IsCanonicalDetLineEquiv hI F G e := by
  suffices h : ∃ e, IsCanonicalDetLineEquiv hI F G e from
    existsUnique_of_exists_of_unique h fun _ _ he he' ↦ he.eq hA he'
  obtain ⟨ι, V, _, _, _, _, _, f, hf⟩ := exists_isVCover_pi_valuationRing A hA
  have : IsReduced (∀ i, V i) := isReduced_of_perfectRing _ p
  let := (WittVector.map (p := p) f).toAlgebra
  -- This v-cover is considered as a family with one member.
  have hf' : (RingHom.pi fun _ : Unit ↦ f).IsVCover :=
    .of_comp (g := Pi.evalRingHom (fun _ : Unit ↦ ∀ i, V i) ()) hf
  exact exists_isCanonicalDetLineEquiv_of_isVCover hA hI F G hf' (fun _ ↦ rfl)
    (fun _ ↦ lTensor_subtype_injective_of_eq_span_p hI _)
    fun _ ↦ exists_isCanonicalDetLineEquiv_pi _ _ _

end TauCeti.WittVector
