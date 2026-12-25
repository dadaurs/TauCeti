D='/tmp/claude-0/s/646376591868/scratchpad/paper/u/D2a/'
s=open(D+'Can.ok.lean').read()
def rep(a,b,n=1):
    global s
    assert s.count(a)>=1,(a[:80],s.count(a))
    if n: assert s.count(a)==n,(a[:80],s.count(a))
    s=s.replace(a,b)
rep("""public section

open Finset""","""/-!
# Canonical isomorphisms of determinant lines over Witt vectors

Let `A` be a ring, for a prime number `p`, and let `Q` be a module over `W(A)`. A Demazure
filtration of `Q` for the ideal `(p)` has a determinant line, an invertible module over `W(A) ⧸ p`
(`Ideal.DemazureFiltration.detLine`). For a perfect ring `A` in which `p = 0`, for instance a
perfect `𝔽_p`-algebra, `W(A) ⧸ p` is `A`. This file compares the determinant lines of two
filtrations `F` and `G` of the same module `Q`, possibly of different types.

For every homomorphism from `A` to a perfect field `K`, the determinant line of `F` over `K` is the
determinant of the `p`-adic graded module of `W(K) ⊗ Q`
(`Ideal.DemazureFiltration.detLineBaseChangeAdicEquiv`), which does not depend on `F`. An
isomorphism between the determinant lines of `F` and `G` is *canonical* if at every perfect field it
is the comparison through this determinant (`TauCeti.WittVector.IsCanonicalDetLineEquiv`). Over a
perfect ring in which `p = 0`, there is at most one canonical isomorphism. This file shows moreover
that canonical isomorphisms are stable under base change, that they exist if `F` and `G` refine a
common filtration, and that their existence is local for the v-topology. In this way the determinant
line of the module `W(A)ⁿ ⧸ Λ`, for a lattice `Λ`, is made independent of the choice of a Demazure
filtration.

The ideal is a variable `I` with a proof of `I = (p)`, since base change replaces `I` by its
extension.

## Main definitions

* `TauCeti.WittVector.IsCanonicalDetLineEquiv`: canonical isomorphisms of determinant lines.

## Main results

* `TauCeti.WittVector.IsCanonicalDetLineEquiv.eq`: uniqueness.
* `TauCeti.WittVector.IsCanonicalDetLineEquiv.baseChange`: stability under base change.
* `TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_refines`: existence for two filtrations
  which refine the same filtration.
* `TauCeti.WittVector.exists_isCanonicalDetLineEquiv_of_isVCover`: existence is local for finite
  v-covering families.

## References

* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 6.11 and 8.8.
-/

public section

open Finset""")
rep("""import TauCeti.RingTheory.Perfect.Basic
""","""import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Perfect.Basic
""")
rep("""local notation "𝕎" => WittVector p

section

variable {A : Type*} [CommRing A] {I : Ideal (WittVector p A)}

theorem lT""","""local notation "𝕎" => WittVector p

/-! ### The ideal `(p)` -/

section Ideal

variable {A : Type*} [CommRing A] {I : Ideal (WittVector p A)}

/-- For a reduced ring `S` and the ideal `I = (p)` of `W(A)`, the map `W(S) ⊗ I → W(S) ⊗ W(A)` is
injective. This is `TauCeti.WittVector.lTensor_subtype_span_p_injective_of_isReduced` for a variable
ideal. -/
theorem lT""")
a=s.index("theorem map_eq_span_p"); b=s.index("/-- The isomorphism `W(A) ⧸ p ≃ A`, for")
s=s[:a]+"""private theorem map_eq_span_p (hI : I = Ideal.span {(p : 𝕎 A)}) (S : Type*) [CommRing S]
    [Algebra (𝕎 A) (𝕎 S)] : I.map (algebraMap (𝕎 A) (𝕎 S)) = Ideal.span {(p : 𝕎 S)} := by
  rw [hI, Ideal.map_span_natCast]

"""+s[b:]
rep("/-- The isomorphism `W(A) ⧸ p ≃ A`, for a variable ideal. -/","/-- For a perfect ring `A` in which `p = 0`, the zeroth coordinate is an isomorphism `W(A) ⧸ p ≃ A`. -/")
rep("""theorem isMaximal_map""","""private theorem perfectRing_quotient [PerfectRing A p] (hA : (p : A) = 0)
    (hI : I = Ideal.span {(p : 𝕎 A)}) : PerfectRing (𝕎 A ⧸ I) p :=
  have ⟨σ, _⟩ := exists_quotientEquiv hA hI
  σ.symm.toMulEquiv.perfectRing p

private theorem natCast_quotient_eq_zero (hI : I = Ideal.span {(p : 𝕎 A)}) :
    (p : 𝕎 A ⧸ I) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem, hI]
  exact Ideal.mem_span_singleton_self _

/-- For a perfect field `K` of characteristic `p` and the ideal `I = (p)` of `W(A)`, the ideal
`I W(K)` is the maximal ideal `(p)` of `W(K)`. -/
theorem isMaximal_map""")
rep("""    (I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal :=
  have ⟨σ, _⟩ := exists_quotientEquiv (CharP.cast_eq_zero K p) (map_eq_span_p hI K)
  Ideal.Quotient.maximal_of_isField _ (σ.toMulEquiv.isField (Field.toIsField K))

end
""","""    (I.map (algebraMap (𝕎 A) (𝕎 K))).IsMaximal :=
  have ⟨σ, _⟩ := exists_quotientEquiv (CharP.cast_eq_zero K p) (map_eq_span_p hI K)
  Ideal.Quotient.maximal_of_isField _ (σ.toMulEquiv.isField (Field.toIsField K))

end Ideal

/-! ### Canonical isomorphisms -/
""")
rep("""/-- An element `y` of the determinant line of `G` is the canonical value at `x` -/""","""/-- The element `y` of the determinant line of `G` corresponds to the element `x` of the determinant
line of `F` under the comparisons of the determinant lines of `F` and `G` at all perfect fields. -/""")
rep("""def IsCanonicalDetLineEquiv (e""","""/-- Let `F` and `G` be Demazure filtrations, of any types, of a `W(A)`-module `Q` for the ideal `(p)`.
An isomorphism of their determinant lines is *canonical* if at every perfect field `K` under `A` it
is compatible with the isomorphisms of the determinant lines of `F` and `G` over `K` with the
determinant of the `p`-adic graded module of `W(K) ⊗ Q`; see
`TauCeti.WittVector.isCanonicalDetLineEquiv_iff`. The ideal is a variable, equal to `(p)`, because
base change replaces it by its extension. -/
def IsCanonicalDetLineEquiv (e""")
rep("""variable {F G} in
theorem isC""","""variable {F G} in
/-- The definition of canonical isomorphisms. The comparisons with the determinant of the `p`-adic
graded module are `Ideal.DemazureFiltration.detLineAdicEquiv` for the base changes of `F` and `G`,
by `Ideal.DemazureFiltration.detLineAdicEquiv_detLineBaseChangeEquiv`. -/
theorem isC""")
rep("""variable (hI F) in
protected""","""variable (hI F) in
/-- The identity is canonical. -/
protected""")
rep("protected theorem symm","/-- The inverse of a canonical isomorphism is canonical. -/\nprotected theorem symm")
rep("protected theorem trans","/-- The composite of canonical isomorphisms is canonical. -/\nprotected theorem trans")
rep("""private theorem exists_detLineEquiv_of_refinement""","""/-- If a filtration `H` consists of some of the steps of a Demazure filtration `F`, the determinant
lines of `H` and `F` are isomorphic, compatibly with the determinants of the adic graded modules. -/
private theorem exists_detLineEquiv_of_refinement""")
rep("""  have hF₀ := F.N_zero
  have hFh := F.N_sup_eq_bot
  rw [← hsh] at hFh
  suffices H : ∀ k (hk : s h = k) (hFk : F.N k = ⊥),
      ∃ e : H.detLine h ≃ₗ[A ⧸ I] F.toFiltration.detLine k,
      ∀ (A' : Type u) [CommRing A'] [Algebra A A']
      [(I.map (algebraMap A A')).IsMaximal] (hI : Injective (I.subtype.lTensor A')) (x),
        Ideal.Filtration.detLineBaseChangeAdicEquiv hI hF₀ hFk (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) from H _ hsh F.N_sup_eq_bot
""","""  -- Replace the number of steps `univ.sup μ` of `F` by a variable `k`.
  suffices h : ∀ k (_ : s h = k) (hk : F.N k = ⊥),
      ∃ e : H.detLine h ≃ₗ[A ⧸ I] F.toFiltration.detLine k, ∀ (A' : Type u) [CommRing A']
        [Algebra A A'] [(I.map (algebraMap A A')).IsMaximal]
        (hI : Injective (I.subtype.lTensor A')) (x),
        Ideal.Filtration.detLineBaseChangeAdicEquiv hI F.N_zero hk (1 ⊗ₜ e x) =
          Ideal.Filtration.detLineBaseChangeAdicEquiv hI h₀ hh (1 ⊗ₜ x) from
    h _ hsh F.N_sup_eq_bot
""")
rep("""theorem exists_isCanonicalDetLineEquiv_of_refines""","""/-- **Common coarsening.** Let `F` and `G` be Demazure filtrations of `Q` which refine the same
filtration `H`: the first `h` steps of `H` are the steps `0 = s 0 ≤ ⋯ ≤ s h` of `F` and the steps
`0 = t 0 ≤ ⋯ ≤ t h` of `G`, up to the last ones. Then there is a canonical isomorphism of the
determinant lines of `F` and `G`. The filtration `H` need not be a Demazure filtration. -/
theorem exists_isCanonicalDetLineEquiv_of_refines""")
rep("""(H : I.Filtration Q)
    [H.HasFiniteProjectiveGradedPieces] {h : ℕ} {s t : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
""","""(H : I.Filtration Q)
    {h : ℕ} {s t : ℕ → ℕ} (hs : ∀ i < h, s i ≤ s (i + 1))
""")
rep("""  have hh : H.N h = ⊥ := by rw [hF h le_rfl, hsh, F.N_sup_eq_bot]
  obtain""","""  have hh : H.N h = ⊥ := by rw [hF h le_rfl, hsh, F.N_sup_eq_bot]
  -- All steps of `H` are steps of `F`, as they are zero from step `h` on.
  have : H.HasFiniteProjectiveGradedPieces :=
    .of_refinement (G := F.toFiltration) (s := fun i ↦ s (min i h)) fun i ↦ by
      rw [← hF _ (min_le_right i h)]
      obtain hi | hi := le_total i h
      · rw [min_eq_left hi]
      · rw [min_eq_right hi, hh, eq_bot_iff, ← hh]
        exact H.antitone hi
  obtain""")
rep("""private theorem IsCanonicalValue.baseChange""","""/-- Corresponding elements of the determinant lines of `F` and `G` have corresponding images in the
determinant lines of the base changes. -/
private theorem IsCanonicalValue.baseChange""")
rep("""theorem IsCanonicalDetLineEquiv.of_isBaseChange""","""/-- **Canonical isomorphisms are stable under base change.** Let `A → B` be a ring homomorphism, and
`F'` and `G'` Demazure filtrations of `Q' ≃ W(B) ⊗ Q` whose steps are the base changes of those of
`F` and `G`. If `e` is the canonical isomorphism of the determinant lines of `F` and `G`, an
isomorphism of the determinant lines of `F'` and `G'` which extends `e` is canonical. For
`Q' = W(B) ⊗ Q` see `TauCeti.WittVector.IsCanonicalDetLineEquiv.baseChange`. -/
theorem IsCanonicalDetLineEquiv.of_forall_detLineBaseChangeEquiv""")
rep("he.of_isBaseChange","he.of_forall_detLineBaseChangeEquiv")
rep("""theorem IsCanonicalDetLineEquiv.baseChange {hI""","""/-- **Canonical isomorphisms are stable under base change** along a ring homomorphism `A → B` for
which the base changes of the filtrations are defined, for instance for `B` reduced
(`TauCeti.WittVector.lTensor_subtype_injective_of_eq_span_p`). -/
theorem IsCanonicalDetLineEquiv.baseChange {hI""")
rep("""    IsCanonicalDetLineEquiv (map_eq_span_p hI B) (F.baseChange (𝕎 B) hB) (G.baseChange (𝕎 B) hB)
""","""    IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast]) (F.baseChange (𝕎 B) hB)
      (G.baseChange (𝕎 B) hB)
""")
rep("""    (h : ∀ k, ∃ e, IsCanonicalDetLineEquiv (map_eq_span_p hI (B k))
""","""    (h : ∀ k, ∃ e, IsCanonicalDetLineEquiv (by rw [hI, Ideal.map_span_natCast])
""")
rep("""/-- A homomorphism from `W(A) ⧸ p` comes from a homomorphism from `A`. -/""","""/-- For a perfect ring `A` in which `p = 0`, a homomorphism from `W(A) ⧸ p` to `K` is the zeroth
coordinate followed by a homomorphism from `A`. -/""")
rep("""omit [PerfectRing A p] in
private theorem exists_algEquiv""","""omit [PerfectRing A p] in
/-- If `K` is an algebra over `W(A) ⧸ p` through `φ : A →+* K`, and `W(K)` is an algebra over `W(A)`
through `W(φ)`, then `W(K) ⧸ p ≃ K` is an isomorphism of algebras over `W(A) ⧸ p`. -/
private theorem exists_algEquiv""")
rep("""private theorem IsCanonicalValue.unique""","""/-- Over a perfect ring in which `p = 0`, an element of the determinant line of `F` corresponds to at
most one element of the determinant line of `G`, since perfect fields detect elements. -/
private theorem IsCanonicalValue.unique""")
rep("""  obtain ⟨σ, -⟩ := exists_quotientEquiv hA hI
  have := σ.symm.toMulEquiv.perfectRing p
  have hA' : (p : 𝕎 A ⧸ I) = 0 := by simpa [hA] using (map_natCast σ.symm p).symm
  have := isR""","""  have hA' := natCast_quotient_eq_zero hI
  have := perfectRing_quotient hA hI
  have := isR""")
rep("""theorem IsCanonicalDetLineEquiv.eq""","""/-- **Canonical isomorphisms are unique** over a perfect ring in which `p = 0`. -/
theorem IsCanonicalDetLineEquiv.eq""")
rep("""private theorem exists_isCanonicalDetLineEquiv_of_forall_exists""","""/-- Over a perfect ring in which `p = 0`, there is a canonical isomorphism if every element of either
determinant line corresponds to an element of the other one. -/
private theorem exists_isCanonicalDetLineEquiv_of_forall_exists""")
rep("""include hf hB in
private theorem rTensor""","""omit [PerfectRing B p] in
include hf in
/-- Homomorphisms `A → K` and `B → K` are compatible if they induce homomorphisms from `W(A) ⧸ p` and
`W(B) ⧸ p` which are. -/
private theorem comp_eq_of_forall_apply_mk {K : Type*} [CommRing K] [Algebra (𝕎 A ⧸ I) K]
    {φ : A →+* K}
    (hφ : ∀ a, algebraMap (𝕎 A ⧸ I) K (Ideal.Quotient.mk I a) = φ (a.coeff 0))
    (ψ : (𝕎 B ⧸ I.map (algebraMap (𝕎 A) (𝕎 B))) →ₐ[𝕎 A ⧸ I] K) {φ' : B →+* K}
    (hφ' : ∀ b, ψ (Ideal.Quotient.mk _ b) = φ' (b.coeff 0)) : φ'.comp f = φ := by
  ext a
  have h := (hφ' (algebraMap (𝕎 A) (𝕎 B) (teichmuller p a))).symm
  rw [← Ideal.Quotient.algebraMap_quotient_map_quotient, ψ.commutes, hφ, hf, map_teichmuller,
    teichmuller_coeff_zero, teichmuller_coeff_zero] at h
  exact h

include hf hB in
/-- Let `z` be the element corresponding to the image of `x` in the determinant line of the base
change of `F` to `W(B)`, and let `ψ` be a homomorphism from `W(B) ⧸ p` to a perfect field `K`. The
image of `z` over `K` depends only on `x` and the composite `W(A) ⧸ p → K`. -/
private theorem rTensor""")
a=s.index("  have hcomp : φ'.comp f = (RingHom.id K).comp φ := RingHom"); b=s.index("  obtain ⟨θ, Φ, hθ, hΦ, hF, hG⟩ := exists_adicDet_map hf hI (map_eq")
s=s[:a]+"""  have hcomp : φ'.comp f = (RingHom.id K).comp φ := comp_eq_of_forall_apply_mk hf hK ψ hφ'
"""+s[b:]
rep("  have hθ' (b : 𝕎 B","  -- The two maps from `W(B) ⧸ p` to `W(K) ⧸ p`, by the algebra structure and through `K`, agree.\n  have hθ' (b : 𝕎 B")
rep("""      exact hφ' b
    rw [hb, hθ, Ideal.Quotient.algebraMap_quotient_map_quotient, WittVector.map_id]
    rfl
""","""      exact hφ' b
    rw [hb, hθ, Ideal.Quotient.algebraMap_quotient_map_quotient, WittVector.map_id,
      RingHom.algebraMap_toAlgebra, RingHom.id_apply]
""")
rep("""  have hz (z : (𝕎 B ⧸ I.map""","""  -- So the element attached to `z` at `K` is given by the image of `z` over `K`.
  have hz (z : (𝕎 B ⧸ I.map""")
rep("/-- v-cover -/","""/-- If `A → B k` is a family of homomorphisms of perfect rings in which `p = 0`, which is jointly a
v-cover, then so is the family of the homomorphisms `W(A) ⧸ p → W(B k) ⧸ p`. -/""")
rep("""private theorem exists_isCanonicalValue_of_isVCover""","""/-- If the image of `x` over every member of a finite v-covering family corresponds to some element
of the determinant line of the base change of `G`, then `x` corresponds to some element of the
determinant line of `G`. -/
private theorem exists_isCanonicalValue_of_isVCover""")
rep("""  obtain ⟨σ, -⟩ := exists_quotientEquiv hA hI
  have := σ.symm.toMulEquiv.perfectRing p
  have hA' : (p : 𝕎 A ⧸ I) = 0 := by simpa [hA] using (map_natCast σ.symm p).symm
  choose τ hτ using fun k ↦ exists_quotientEquiv (hB k) (map_eq_span_p hI (B k))
  have (k : ι) := (τ k).symm.toMulEquiv.perfectRing p
""","""  have := perfectRing_quotient hA hI
  have (k : ι) := perfectRing_quotient (hB k) (map_eq_span_p hI (B k))
""")
rep("""_of_perfectField p hA' (P""","""_of_perfectField p (natCast_quotient_eq_zero hI) (P""")
rep("""  obtain ⟨y₀, hy₀, -⟩ :=""","""  -- By descent of elements, the `z k` come from an element `y₀` of the determinant line of `G`.
  obtain ⟨y₀, hy₀, -⟩ :=""")
rep("""  refine ⟨y₀, fun K _ _ _ _ φ hφ ↦ ?_⟩
""","""  refine ⟨y₀, fun K _ _ _ _ φ hφ ↦ ?_⟩
  -- After an extension `K → L`, the homomorphism `A → K` extends to some `B k`.
""")
rep("""theorem exists_isCanonicalDetLineEquiv_of_isVCover""","""/-- **Existence of canonical isomorphisms is local for the v-topology.** Let `A` be a perfect ring in
which `p = 0`, and `A → B k` a finite family of homomorphisms to perfect rings which is jointly a
v-cover. If there are canonical isomorphisms of the determinant lines of the base changes of `F` and
`G` to all `W(B k)`, there is a canonical isomorphism of the determinant lines of `F` and `G`. -/
theorem exists_isCanonicalDetLineEquiv_of_isVCover""")
rep("/-! ### Base change -/","/-! ### Change of rings -/")
rep("""  (hI : I = Ideal.span {(p : WittVector p A)}) (hJ : J = Ideal.span {(p : WittVector p B)})

variable (hB""","""  (hI : I = Ideal.span {(p : WittVector p A)}) (hJ : J = Ideal.span {(p : WittVector p B)})
  (hB""")
i=s.index("module")
s="""/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
"""+s[i:]
open(D+'Fin.lean','w').write(s)
for i,l in enumerate(s.split("\n")):
    if len(l)>100: print(i+1,len(l),l)
