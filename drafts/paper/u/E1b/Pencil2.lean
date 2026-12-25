/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import TauCeti.RingTheory.Grassmannian.BaseChange
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.LinearAlgebra.FiniteDimensional.Pencil
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.Perfect.MonoidAlgebra

/-!
# Functions on incidence loci of a Grassmannian are constant

Let `K` be a perfect field and `V` a finite-dimensional vector space over `K`, and let `C i` be a
chain of subspaces of `V` and `a i` natural numbers. The subspaces `F` of `V` of codimension `k`
with `dim (F ∩ C i) ≥ a i` for all `i` are the `K`-points of a closed subset `X` of a Grassmannian,
an intersection of Schubert varieties for one partial flag. This file shows that a function on the
perfection of `X` is constant on the `K`-points. A function is given here by its values on points: a
rule `s` that assigns an element of `A` to every point over a perfect `K`-algebra `A` of the
Grassmannian of `V`, and that commutes with ring maps at the points of `X`. A point over `A` lies in
`X` if the inequalities hold at all maps from `A` to fields. In this form the statement makes sense
and holds for every vector space `V`.

This is the statement `H⁰(X, 𝒪) = K` for the perfection of `X`, on `K`-points. It is proved without
cohomology and without the scheme `X`. Any two `K`-points of `X` are joined by finitely many
*pencils* in `X`, the lines `(b : c) ↦ H + ⟨b x + c y⟩`
(`Submodule.exists_pencil_le_finrank_inf_baseChange`). The restriction of `s` to a pencil is a
function on the perfection of the projective line. It is given by elements of the perfect rings
`K[t^q | q ∈ ℚ≥0]` and `K[t^(-q) | q ∈ ℚ≥0]` which agree in `K[t^q | q ∈ ℚ]`, so it is constant. The
exponents are all rational numbers, instead of those with a power of `p` as denominator, to have
these rings as monoid algebras.

## Main results

* `Module.Grassmannian.apply_baseChange_eq_of_le_finrank_inf`: a natural function on the points over
  perfect rings of an incidence locus takes the same value at all `K`-points.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Lemmas 7.13 and 7.14, for the application: the possible second lattices of a Demazure
  chain between two fixed lattices over a perfect field form such a locus.
-/

public section

open Module TensorProduct
open scoped Module.Grassmannian

universe u v w

namespace Module.Grassmannian

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] {k : ℕ}

section Pencil

variable {A B : Type w} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

/-- **The members of a pencil over a ring.** Let `P = H + ⟨x⟩` have codimension `k` in `V`, and let
`y` be a vector with `x ∉ H + ⟨y⟩`. For every `K`-algebra `A` and `a ∈ A`, the submodule
`H + ⟨x + a y⟩` of `A ⊗ V` is a point of the Grassmannian over `A`: a transvection of `A ⊗ V`
carries the extension of `P` to it. -/
private theorem exists_toSubmodule_eq_sup_span {H : Submodule K V} {x y : V}
    (hx : x ∉ H ⊔ K ∙ y) {P : G(k, V; K)} (hP : P.toSubmodule = H ⊔ K ∙ x) (a : A) :
    ∃ N : G(k, A ⊗[K] V; A),
      N.toSubmodule = H.baseChange A ⊔ A ∙ ((1 : A) ⊗ₜ[K] x + a ⊗ₜ y) := by
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[K] K) hx 1
  replace hf (v : V) (hv : v ∈ H ⊔ K ∙ y) : f v = 0 := congr($hf ⟨v, hv⟩)
  let F : A ⊗[K] V →ₗ[A] A := (AlgebraTensorModule.rid K A A).toLinearMap ∘ₗ f.baseChange A
  have hF (b : A) (v : V) : F (b ⊗ₜ v) = f v • b := by simp [F]
  have hFy : F (a ⊗ₜ y) = 0 := by
    rw [hF, hf y (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)), zero_smul]
  refine ⟨(LinearEquiv.transvection hFy).grassmannianCongr (P.baseChange A), ?_⟩
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, toSubmodule_baseChange, hP,
    Submodule.baseChange_sup, Submodule.map_sup, Submodule.baseChange_span (M := V) A {x},
    Set.image_singleton, Submodule.map_span, Set.image_singleton, Submodule.baseChange_eq_span,
    Submodule.map_span]
  congr 2
  · refine (Set.image_congr ?_).trans (Set.image_id _)
    rintro _ ⟨v, hv, rfl⟩
    simp [LinearMap.transvection.apply, hF, hf v (Submodule.mem_sup_left hv)]
  · simp [LinearMap.transvection.apply, hF, hfx]

/-- The exchange property: if `x ∉ H` and `y ∉ H + ⟨x⟩`, then `x ∉ H + ⟨y⟩`. -/
private theorem notMem_sup_span_singleton_exchange {H : Submodule K V} {x y : V} (hx : x ∉ H)
    (hy : y ∉ H ⊔ K ∙ x) : x ∉ H ⊔ K ∙ y := by
  have h (z : V) : H ⊔ K ∙ z = Submodule.span K (insert z H) := by
    rw [Submodule.span_insert, Submodule.span_eq, sup_comm]
  rw [h] at hy ⊢
  exact fun hxy ↦ hy (mem_span_insert_exchange hxy (by rwa [Submodule.span_eq]))

/-- If `H + ⟨x⟩` has codimension `k` and does not contain `y`, then `H + ⟨y⟩` has codimension `k`:
it is the member `H + ⟨x + (y - x)⟩` of a pencil. -/
private theorem exists_toSubmodule_eq_sup_span_of_notMem {H : Submodule K V} {x y : V}
    (hx : x ∉ H) (hy : y ∉ H ⊔ K ∙ x) {P : G(k, V; K)} (hP : P.toSubmodule = H ⊔ K ∙ x) :
    ∃ Q : G(k, V; K), Q.toSubmodule = H ⊔ K ∙ y := by
  have hyx : x ∉ H ⊔ K ∙ (y - x) := notMem_sup_span_singleton_exchange hx fun h ↦ hy <|
    sub_add_cancel y x ▸ add_mem h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  obtain ⟨N, hN⟩ := exists_toSubmodule_eq_sup_span hyx hP (1 : K)
  refine ⟨(TensorProduct.lid K V).grassmannianCongr N, ?_⟩
  rw [LinearEquiv.toSubmodule_grassmannianCongr_apply, hN, Submodule.map_sup, ← tmul_add,
    add_sub_cancel, Submodule.map_span, Set.image_singleton, Submodule.baseChange_eq_span,
    Submodule.span_eq, ← Submodule.map_comp]
  have h : (TensorProduct.lid K V).toLinearMap ∘ₗ TensorProduct.mk K K V 1 = LinearMap.id := by
    ext
    simp
  rw [h, Submodule.map_id, LinearEquiv.coe_toLinearMap, lid_tmul, one_smul]

/-- A larger subspace of finite codimension has a smaller codimension. -/
private theorem finrank_quotient_lt_finrank_quotient {S T : Submodule K V} [Module.Finite K (V ⧸ S)]
    (h : S < T) : finrank K (V ⧸ T) < finrank K (V ⧸ S) := by
  have hsurj := Submodule.factor_surjective h.le
  have := Module.Finite.of_surjective _ hsurj
  refine (LinearMap.finrank_le_finrank_of_surjective hsurj).lt_of_ne fun heq ↦ h.not_ge ?_
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq.symm).mpr hsurj
  exact fun x hx ↦ (Submodule.Quotient.mk_eq_zero S).mp
    (hinj (((Submodule.Quotient.mk_eq_zero T).mpr hx).trans (map_zero _).symm))

/-- The member `H + ⟨x + a y⟩` of a pencil over `A` is mapped to the member `H + ⟨x + g(a) y⟩` by
an algebra map `g : A → B`. -/
private theorem toSubmodule_map_eq_sup_span {H : Submodule K V} {x y : V} {a : A}
    {N : G(k, A ⊗[K] V; A)}
    (hN : N.toSubmodule = H.baseChange A ⊔ A ∙ ((1 : A) ⊗ₜ[K] x + a ⊗ₜ y)) (g : A →ₐ[K] B) :
    (map g N).toSubmodule = H.baseChange B ⊔ B ∙ ((1 : B) ⊗ₜ[K] x + g a ⊗ₜ y) := by
  rw [map_toSubmodule_eq_span, hN, Submodule.baseChange_eq_span, Submodule.baseChange_eq_span,
    ← Submodule.span_union, ← Submodule.span_union, Submodule.span_rTensor_image_span,
    Set.image_union, Set.image_singleton, Submodule.map_coe, Submodule.map_coe, Set.image_image]
  simp [Set.image]

end Pencil

section ProjectiveLine

/-! ### Functions on the perfection of the projective line -/

open AddMonoidAlgebra

/-- The inclusion of `K[t^q | q ∈ ℚ≥0]` in `K[t^q | q ∈ ℚ]`. -/
private noncomputable def posMap (K : Type u) [Field K] :
    AddMonoidAlgebra K ℚ≥0 →ₐ[K] AddMonoidAlgebra K ℚ :=
  mapDomainAlgHom K K (NNRat.castHom ℚ).toAddMonoidHom

/-- The map `K[t^q | q ∈ ℚ≥0] → K[t^q | q ∈ ℚ]` with `t^q ↦ t^(-q)`. -/
private noncomputable def negMap (K : Type u) [Field K] :
    AddMonoidAlgebra K ℚ≥0 →ₐ[K] AddMonoidAlgebra K ℚ :=
  mapDomainAlgHom K K (-(NNRat.castHom ℚ).toAddMonoidHom)

/-- The evaluation of `K[t^q | q ∈ ℚ≥0]` at `t = 0`. -/
private noncomputable def evalZero (K : Type u) [Field K] : AddMonoidAlgebra K ℚ≥0 →ₐ[K] K :=
  AddMonoidAlgebra.lift K K ℚ≥0
    { toFun q := if q.toAdd = 0 then 1 else 0
      map_one' := by simp
      map_mul' q r := by
        simp only [toAdd_mul, add_eq_zero, ite_zero_mul_ite_zero, mul_one] }

/-- `posMap` sends `t^q` to `t^q`. -/
private theorem posMap_single (q : ℚ≥0) (c : K) : posMap K (single q c) = single (q : ℚ) c :=
  mapDomain_single

/-- `negMap` sends `t^q` to `t^(-q)`. -/
private theorem negMap_single (q : ℚ≥0) (c : K) : negMap K (single q c) = single (-(q : ℚ)) c :=
  mapDomain_single

/-- `evalZero` kills `t^q` for `q ≠ 0`. -/
private theorem evalZero_single {q : ℚ≥0} (hq : q ≠ 0) (c : K) : evalZero K (single q c) = 0 := by
  simp [evalZero, hq]

/-- If the images of `a` and `b` under changes of exponents `f` and `g` are equal, then `a` has no
term whose exponent is sent outside the range of `g`. -/
private theorem coeff_eq_zero_of_mapDomain_eq {M N : Type*} {f g : M → N}
    (hf : Function.Injective f) {a b : AddMonoidAlgebra K M} (h : mapDomain f a = mapDomain g b)
    {q : M} (hq : f q ∉ Set.range g) : a.coeff q = 0 := by
  rw [← Finsupp.mapDomain_apply_of_injective hf a.coeff q, ← coeff_mapDomain, h, coeff_mapDomain,
    Finsupp.mapDomain_of_notMem_range _ _ hq]

/-- **Functions on the perfection of the projective line are constant**: if `a(t) = b(t⁻¹)` for
`a` and `b` in `K[t^q | q ∈ ℚ≥0]`, then `a` and `b` are the same constant. -/
private theorem exists_algebraMap_eq {a b : AddMonoidAlgebra K ℚ≥0}
    (h : posMap K a = negMap K b) :
    ∃ c : K, a = algebraMap K _ c ∧ b = algebraMap K _ c := by
  have hpos : Function.Injective (NNRat.castHom ℚ).toAddMonoidHom := NNRat.cast_injective
  have hneg : Function.Injective (-(NNRat.castHom ℚ).toAddMonoidHom) :=
    neg_injective.comp hpos
  have hne {q r : ℚ≥0} (hq : q ≠ 0) : (q : ℚ) ≠ -r := fun hqr ↦
    (NNRat.cast_pos.mpr (pos_iff_ne_zero.mpr hq)).not_ge (hqr.trans_le
      (neg_nonpos.mpr (NNRat.cast_nonneg r)))
  have hconst (x : AddMonoidAlgebra K ℚ≥0) (hx : ∀ q ≠ 0, x.coeff q = 0) :
      x = algebraMap K _ (x.coeff 0) := by
    ext q
    obtain rfl | hq := eq_or_ne q 0
    · simp
    · simp [hx q hq, hq.symm]
  have ha := hconst a fun q hq ↦ coeff_eq_zero_of_mapDomain_eq hpos h fun ⟨r, hr⟩ ↦ hne hq hr.symm
  have hb := hconst b fun q hq ↦ coeff_eq_zero_of_mapDomain_eq hneg h.symm fun ⟨r, hr⟩ ↦
    hne (r := r) hq (neg_eq_iff_eq_neg.mp hr.symm)
  rw [ha, hb, AlgHom.commutes, AlgHom.commutes, (algebraMap K _).injective.eq_iff] at h
  exact ⟨_, ha, h ▸ hb⟩

end ProjectiveLine

section Incidence

/-! ### Functions on an incidence locus -/

variable {p : ℕ} [ExpChar K p] [PerfectRing K p] {ι : Type*} {C : ι → Submodule K V} {a : ι → ℕ}
  {s : ∀ (A : Type u) [CommRing A] [Algebra K A] [PerfectRing A p], G(k, A ⊗[K] V; A) → A}

open AddMonoidAlgebra in
/-- At `t = 0` the member `H + ⟨x + t y⟩` of a pencil is `H + ⟨x⟩`. -/
private theorem map_evalZero_eq_baseChange {H : Submodule K V} {x y : V} {P : G(k, V; K)}
    (hP : P.toSubmodule = H ⊔ K ∙ x) {N : G(k, AddMonoidAlgebra K ℚ≥0 ⊗[K] V; _)}
    (hN : N.toSubmodule = H.baseChange _ ⊔ _ ∙ (1 ⊗ₜ[K] x + single 1 1 ⊗ₜ[K] y)) :
    map (evalZero K) N = P.baseChange K := by
  ext : 1
  rw [toSubmodule_map_eq_sup_span hN, toSubmodule_baseChange, hP, Submodule.baseChange_sup,
    Submodule.baseChange_span]
  simp [evalZero_single]

open AddMonoidAlgebra in
/-- **Functions are constant on pencils.** Suppose that all members `H + ⟨x + b y⟩` and
`H + ⟨y + b x⟩` of the pencil through `P = H + ⟨x⟩` and `Q = H + ⟨y⟩`, over all fields, satisfy the
incidence conditions. Then a function `s` on points over perfect rings that is natural at the points
that satisfy these conditions has the same value at `P` and `Q`. -/
private theorem apply_baseChange_eq_of_pencil
    (hs : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [PerfectRing A p]
      [PerfectRing B p] (g : A →ₐ[K] B) (N : G(k, A ⊗[K] V; A)),
      (∀ (L : Type u) [Field L] [Algebra K L] (φ : A →ₐ[K] L) (i : ι),
        a i ≤ finrank L ↥((map φ N).toSubmodule ⊓ (C i).baseChange L)) →
      s B (map g N) = g (s A N))
    {H : Submodule K V} {x y : V} (hx : x ∉ H ⊔ K ∙ y) (hy : y ∉ H ⊔ K ∙ x)
    (hxy : ∀ (L : Type u) [Field L] [Algebra K L] (b : L) (i : ι), a i ≤
      finrank L ↥((H.baseChange L ⊔ L ∙ (1 ⊗ₜ[K] x + b ⊗ₜ[K] y)) ⊓ (C i).baseChange L))
    (hyx : ∀ (L : Type u) [Field L] [Algebra K L] (b : L) (i : ι), a i ≤
      finrank L ↥((H.baseChange L ⊔ L ∙ (1 ⊗ₜ[K] y + b ⊗ₜ[K] x)) ⊓ (C i).baseChange L))
    {P Q : G(k, V; K)} (hP : P.toSubmodule = H ⊔ K ∙ x) (hQ : Q.toSubmodule = H ⊔ K ∙ y) :
    s K (P.baseChange K) = s K (Q.baseChange K) := by
  have hp : IsUnit (p : ℚ≥0) := (Nat.cast_ne_zero.mpr (expChar_pos K p).ne').isUnit
  have := TauCeti.AddMonoidAlgebra.perfectRing_of_isUnit_natCast (R := K) (M := ℚ≥0) ℚ≥0 p hp
  have := TauCeti.AddMonoidAlgebra.perfectRing_of_isUnit_natCast (R := K) (M := ℚ) ℚ≥0 p hp
  let t : AddMonoidAlgebra K ℚ≥0 := single 1 1
  obtain ⟨N, hN⟩ := exists_toSubmodule_eq_sup_span hx hP t
  obtain ⟨N', hN'⟩ := exists_toSubmodule_eq_sup_span hy hQ t
  replace hs {B : Type u} [CommRing B] [Algebra K B] [PerfectRing B p] (g) :=
    And.intro
      (hs _ B g N fun L _ _ φ i ↦ toSubmodule_map_eq_sup_span hN φ ▸ hxy L (φ t) i)
      (hs _ B g N' fun L _ _ φ i ↦ toSubmodule_map_eq_sup_span hN' φ ▸ hyx L (φ t) i)
  -- The points given by `x + t y` and `y + t⁻¹ x` over `K[t^q | q ∈ ℚ]` are equal.
  have hNN' : map (posMap K) N = map (negMap K) N' := by
    ext : 1
    rw [toSubmodule_map_eq_sup_span hN, toSubmodule_map_eq_sup_span hN',
      ← Submodule.span_singleton_smul_eq (r := (single 1 1 : AddMonoidAlgebra K ℚ))
        (.of_mul_eq_one (single (-1) 1) (by simp [single_mul_single, one_def]))
        (1 ⊗ₜ[K] y + _)]
    simp [t, posMap_single, negMap_single, TensorProduct.smul_tmul', single_mul_single, one_def,
      add_comm]
  obtain ⟨c, hc, hc'⟩ := exists_algebraMap_eq
    ((hs (posMap K)).1.symm.trans (hNN' ▸ (hs (negMap K)).2))
  rw [← map_evalZero_eq_baseChange hP hN, ← map_evalZero_eq_baseChange hQ hN', (hs _).1, (hs _).2,
    hc, hc']

/-- **Functions on an incidence locus are constant.** Let `K` be a perfect field, `C i` a chain of
subspaces of a vector space `V` over `K`, and `a i` natural numbers. Let `s` assign an element of
`A` to every point over `A` of the Grassmannian of subspaces of `V` of codimension `k`, for every
perfect `K`-algebra `A`. Suppose that `s` commutes with algebra maps at each point that meets `C i`
in dimension at least `a i`, for all `i`, over every field that receives `A`. Then `s` has the same
value at any two such points over `K`. Dimensions are `finrank`s, so an infinite-dimensional
intersection counts as zero. -/
theorem apply_baseChange_eq_of_le_finrank_inf (hC : IsChain (· ≤ ·) (Set.range C))
    (hs : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [PerfectRing A p]
      [PerfectRing B p] (g : A →ₐ[K] B) (N : G(k, A ⊗[K] V; A)),
      (∀ (L : Type u) [Field L] [Algebra K L] (φ : A →ₐ[K] L) (i : ι),
        a i ≤ finrank L ↥((map φ N).toSubmodule ⊓ (C i).baseChange L)) →
      s B (map g N) = g (s A N))
    {P Q : G(k, V; K)} (hP : ∀ i, a i ≤ finrank K ↥(P.toSubmodule ⊓ C i))
    (hQ : ∀ i, a i ≤ finrank K ↥(Q.toSubmodule ⊓ C i)) :
    s K (P.baseChange K) = s K (Q.baseChange K) := by
  induction hm : finrank K (V ⧸ P.toSubmodule ⊓ Q.toSubmodule) using
    Nat.strong_induction_on generalizing P with | _ m ih
  -- If `P ≠ Q`, a pencil joins `P` to a point `P'` that is closer to `Q`.
  obtain rfl | hPQ := eq_or_ne P Q
  · rfl
  obtain ⟨H, x, y, hPx, hxH, hyP, hlt, h⟩ :=
    Submodule.exists_pencil_le_finrank_inf_baseChange hC (fun h ↦ hPQ (eq_of_le h))
      (fun h ↦ hPQ (eq_of_le h).symm) hP hQ
  rw [hPx] at hyP
  obtain ⟨P', hP'⟩ := exists_toSubmodule_eq_sup_span_of_notMem hxH hyP hPx
  have hx := notMem_sup_span_singleton_exchange hxH hyP
  refine (apply_baseChange_eq_of_pencil hs hx hyP (fun L _ _ b i ↦ h L 1 b (by simp) i)
    (fun L _ _ b i ↦ add_comm (b ⊗ₜ[K] x) (1 ⊗ₜ[K] y) ▸ h L b 1 (by simp) i) hPx hP').trans
      (ih _ ?_ ?_ rfl)
  · rw [hP', ← hm]
    have := Submodule.CoFG.inf P.finite_quotient Q.finite_quotient
    exact finrank_quotient_lt_finrank_quotient hlt
  · intro i
    have h₁ := h K 0 1 (by simp) i
    have h₂ : (H.baseChange K ⊔ K ∙ ((0 : K) ⊗ₜ[K] x + (1 : K) ⊗ₜ y)) ⊓ (C i).baseChange K =
        ((H ⊔ K ∙ y) ⊓ C i).baseChange K := by
      rw [Submodule.baseChange_inf_of_flat, Submodule.baseChange_sup, Submodule.baseChange_span]
      simp
    rwa [h₂, ← (Submodule.toBaseChange.toLinearEquiv K _).finrank_eq, finrank_baseChange,
      ← hP'] at h₁

end Incidence

end Module.Grassmannian
