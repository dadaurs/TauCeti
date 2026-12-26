/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.NoetherianCover
public import TauCeti.RingTheory.Perfect.PointModule.Pow

import TauCeti.LinearAlgebra.TensorProduct.Cancel
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Separating points by finitely many sections of one degree

Let `L m`, `m ≥ 0`, be Cartesian modules with projective values on a functor `F` of perfect rings,
with `(L m)^{⊗k} ≅ L (m * k)`, such as the powers of a line bundle. A family of sections `s i` of
`L m` separates two points `x`, `y` over a field if the values of the `s i` at `x` and at `y` are
not proportional. In terms of the tensor product of the two values, proportionality says that
`s i (x) ⊗ s j (y) = s j (x) ⊗ s i (y)` for all `i`, `j`, which needs no trivialization of the
values.

Suppose that sections of the modules `L m`, `m > 0`, have no common zero among the points over
perfect fields and separate any two such points, where the degree `m` may depend on the points. If
the pairs of points of `F` have a noetherian cover, then one degree and finitely many sections of
this degree do so for all points (`TauCeti.PointModule.exists_finite_family_separating`). For line
bundles, these sections define an injection of `F` into a projective space.

The proof is the usual one for ample line bundles on a projective scheme. The locus of pairs which
are not separated in degree `m` is closed, and it shrinks if `m` is replaced by a multiple
(`TauCeti.PointModule.eval_tmul_eval_comm_of_tensorPow_iso`), so by the noetherian property it is
minimal for some `m`. It is stated for functors, so that it applies to unions of Witt vector
Schubert varieties before they are known to be schemes.

## Main declarations

* `TauCeti.PointModule.eval_tmul_eval_comm_of_map_eq`: proportionality of values of sections is
  preserved by maps of perfect rings.
* `TauCeti.PointModule.eval_tmul_eval_comm_of_tensorPow_iso`: if the sections of a positive tensor
  power of `M` have proportional values at two points, then so do the sections of `M`.
* `TauCeti.PointModule.exists_finite_family_separating`: one degree and finitely many sections
  suffice to generate and to separate points.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {A : PerfAlg.{u} p} {M N : PointModule F}

/-! ### Proportional values -/

/-- An identity `s(x) ⊗ t(y) = t(x) ⊗ s(y)` between values of sections is preserved by the
transition maps. -/
theorem eval_tmul_eval_comm_of_map_eq {s t : M.sections} {A B : PerfAlg.{u} p} (f : A ⟶ B)
    {x y : F.obj A} {x' y' : F.obj B} (hx : F.map f x = x') (hy : F.map f y = y')
    (H : (eval s x ⊗ₜ[A.obj] eval t y : M.value x ⊗[A.obj] M.value y) =
      eval t x ⊗ₜ[A.obj] eval s y) :
    (eval s x' ⊗ₜ[B.obj] eval t y' : M.value x' ⊗[B.obj] M.value y') =
      eval t x' ⊗ₜ[B.obj] eval s y' := by
  have h := congrArg (TensorProduct.map
    ((ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm (M.restrict f hx))
    ((ModuleCat.semilinearMapAddEquiv f.hom.hom _ _).symm (M.restrict f hy))) H
  simpa only [TensorProduct.map_tmul, ModuleCat.semilinearMapAddEquiv_symm_apply_apply,
    restrict_eval] using h

/-! ### Sections of powers -/

variable {m : ℕ} {x y : F.obj A}

/-- The case of `TauCeti.PointModule.eval_tmul_eval_comm_of_tensorPow_iso` in which one of the two
sides is not zero. -/
private theorem eval_tmul_eval_comm_of_ne_zero (hA : IsField A.obj) (hm : m ≠ 0)
    (e : tensorPow M m ≅ N)
    (h : ∀ s t : N.sections, (eval s x ⊗ₜ[A.obj] eval t y : N.value x ⊗[A.obj] N.value y) =
      eval t x ⊗ₜ[A.obj] eval s y) {s t : M.sections} (hs : eval s x ≠ 0) (ht : eval t y ≠ 0) :
    (eval s x ⊗ₜ[A.obj] eval t y : M.value x ⊗[A.obj] M.value y) =
      eval t x ⊗ₜ[A.obj] eval s y := by
  let := hA.toField
  -- Since `s ^ m` and `t ^ m` have proportional values, `s` does not vanish at `y` either.
  have hs' : eval s y ≠ 0 := fun hs' ↦ by
    refine tmul_ne_zero (eval_mapSection_sectionPow_ne_zero hA e hs)
      (eval_mapSection_sectionPow_ne_zero hA e ht) ((h _ _).trans ?_)
    rw [(eval_mapSection_sectionPow_eq_zero_iff hA hm e).mpr hs', tmul_zero]
  -- Compare the sections `s ^ (m + 1)` and `t ⊗ s ^ m`, and cancel the powers of `s`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h' := h (mapSection e.hom (tensorSection s (sectionPow s m)))
    (mapSection e.hom (tensorSection t (sectionPow s m)))
  rw [eval_mapSection, eval_mapSection, eval_mapSection, eval_mapSection, eval_tensorSection,
    eval_tensorSection, eval_tensorSection, eval_tensorSection, eval_sectionPow,
    eval_sectionPow] at h'
  have h'' : (eval s x ⊗ₜ[A.obj] pow (eval s x) m) ⊗ₜ[A.obj] (eval t y ⊗ₜ[A.obj] pow (eval s y) m) =
      (eval t x ⊗ₜ[A.obj] pow (eval s x) m) ⊗ₜ[A.obj] (eval s y ⊗ₜ[A.obj] pow (eval s y) m) :=
    (TensorProduct.congr (appEquiv e x) (appEquiv e y)).injective h'
  have hne : pow (eval s x) m ⊗ₜ[A.obj] pow (eval s y) m ≠ 0 :=
    tmul_ne_zero (PointModule.pow_ne_zero hA hs m) (PointModule.pow_ne_zero hA hs' m)
  refine tmul_left_injective_of_ne_zero (R := A.obj) hne _ ?_
  simpa only [tensorTensorTensorComm_tmul] using
    congr(tensorTensorTensorComm A.obj _ _ _ _ $h'')

/-- **Separation of points passes to multiples of the degree.** Let `x`, `y` be two points over a
field and let `N` be a positive tensor power of `M`, up to isomorphism. If the values of the
sections of `N` at `x` and at `y` are proportional, then so are those of the sections of `M`. -/
theorem eval_tmul_eval_comm_of_tensorPow_iso (hA : IsField A.obj) (hm : m ≠ 0)
    (e : tensorPow M m ≅ N)
    (h : ∀ s t : N.sections, (eval s x ⊗ₜ[A.obj] eval t y : N.value x ⊗[A.obj] N.value y) =
      eval t x ⊗ₜ[A.obj] eval s y) (s t : M.sections) :
    (eval s x ⊗ₜ[A.obj] eval t y : M.value x ⊗[A.obj] M.value y) =
      eval t x ⊗ₜ[A.obj] eval s y := by
  by_cases hst : eval s x ≠ 0 ∧ eval t y ≠ 0
  · exact eval_tmul_eval_comm_of_ne_zero hA hm e h hst.1 hst.2
  by_cases hts : eval t x ≠ 0 ∧ eval s y ≠ 0
  · exact (eval_tmul_eval_comm_of_ne_zero hA hm e h hts.1 hts.2).symm
  -- In the remaining case both sides are zero.
  have hz {a : M.value x} {b : M.value y} (hab : ¬(a ≠ 0 ∧ b ≠ 0)) :
      (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] M.value y) = 0 := by
    obtain rfl | rfl := or_iff_not_and_not.mpr hab
    · exact zero_tmul _ _
    · exact tmul_zero _ _
  exact (hz hst).trans (hz hts).symm

/-! ### Finitely many sections -/

/-- Let `F` have a noetherian cover, and let `s` be a family of sections of Cartesian modules `L i`
on `F` with projective values, for instance of vector bundles. There are finitely many `i` such
that, at every point over a perfect field where some `s i` does not vanish, one of these does not
vanish. -/
private theorem exists_finset_eval_ne_zero (hF : HasNoetherianCover F) {ι : Type*}
    {L : ι → PointModule F}
    [∀ i (A : PerfAlg.{u} p) (x : F.obj A), Module.Projective A.obj ((L i).value x)]
    (hL : ∀ i, (L i).IsCartesian) (s : ∀ i, (L i).sections) :
    ∃ T : Finset ι, ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K),
      (∃ i, eval (s i) x ≠ 0) → ∃ i ∈ T, eval (s i) x ≠ 0 := by
  let z (i : ι) : (L i).sections := mkSection (fun _ _ ↦ 0) fun _ _ _ _ _ _ ↦ map_zero _
  have hz {K : PerfAlg.{u} p} (x : F.obj K) (i : ι) : eval (z i) x = 0 := eval_mkSection _ _ x
  obtain ⟨T, hT⟩ := hF.exists_finset_forall_eval_eq hL s z
  refine ⟨T, fun K hK x ⟨i, hi⟩ ↦ ?_⟩
  by_contra! H
  exact hi ((hT K hK x (fun j hj ↦ (H j hj).trans (hz x j).symm) i).trans (hz x i))

/-- Let the pairs of points of `F` have a noetherian cover, and let `s i`, `t i` be a family of
pairs of sections of Cartesian modules `L i` on `F` with projective values. There are finitely many
`i` such that the values of all pairs at two points over a perfect field are proportional if they
are proportional for these. -/
private theorem exists_finset_eval_tmul_eval_comm
    (hF : HasNoetherianCover (FunctorToTypes.prod F F)) {ι : Type*} {L : ι → PointModule F}
    [∀ i (A : PerfAlg.{u} p) (x : F.obj A), Module.Projective A.obj ((L i).value x)]
    (hL : ∀ i, (L i).IsCartesian) (s t : ∀ i, (L i).sections) :
    ∃ T : Finset ι, ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x y : F.obj K),
      (∀ i ∈ T, (eval (s i) x ⊗ₜ[K.obj] eval (t i) y : (L i).value x ⊗[K.obj] (L i).value y) =
        eval (t i) x ⊗ₜ[K.obj] eval (s i) y) →
      ∀ i, (eval (s i) x ⊗ₜ[K.obj] eval (t i) y : (L i).value x ⊗[K.obj] (L i).value y) =
        eval (t i) x ⊗ₜ[K.obj] eval (s i) y := by
  -- Apply the noetherian property to the sections `s i ⊠ t i` and `t i ⊠ s i` on `F × F`.
  let c (i : ι) (s t : (L i).sections) := tensorSection
    (pullbackSection (FunctorToTypes.prod.fst (F := F) (G := F)) s)
    (pullbackSection (FunctorToTypes.prod.snd (F := F) (G := F)) t)
  have hc {K : PerfAlg.{u} p} (x y : F.obj K) (i : ι) (s t : (L i).sections) :
      eval (c i s t) (x := (x, y)) =
        (eval s x ⊗ₜ[K.obj] eval t y : (L i).value x ⊗[K.obj] (L i).value y) :=
    (eval_tensorSection _ _ _).trans
      (congrArg₂ (· ⊗ₜ[K.obj] ·) (eval_pullbackSection _ _ _) (eval_pullbackSection _ _ _))
  have hL' (i : ι) := ((hL i).pullback (FunctorToTypes.prod.fst (F := F) (G := F))).tensorObj
    ((hL i).pullback (FunctorToTypes.prod.snd (F := F) (G := F)))
  have (i : ι) (A : PerfAlg.{u} p) (z : (FunctorToTypes.prod F F).obj A) :
      Module.Projective A.obj (((pullback FunctorToTypes.prod.fst).obj (L i) ⊗
        (pullback FunctorToTypes.prod.snd).obj (L i) :
          PointModule (FunctorToTypes.prod F F)).value z) :=
    inferInstanceAs (Module.Projective A.obj ((L i).value z.1 ⊗[A.obj] (L i).value z.2))
  obtain ⟨T, hT⟩ := hF.exists_finset_forall_eval_eq hL'
    (fun i ↦ c i (s i) (t i)) fun i ↦ c i (t i) (s i)
  refine ⟨T, fun K hK x y h i ↦ ?_⟩
  exact (hc x y i _ _).symm.trans ((hT K hK (x, y) (fun j hj ↦
    (hc x y j _ _).trans ((h j hj).trans (hc x y j _ _).symm)) i).trans (hc x y i _ _))

/-- **Finitely many sections do as much as all sections.** Let `M` be a Cartesian module on `F` with
projective values, and let the pairs of points of `F` have a noetherian cover. There are finitely
many sections of `M` which generate `M` and separate points over perfect fields as far as all
sections of `M` do. -/
private theorem exists_finite_family_forall_sections
    (hF : HasNoetherianCover (FunctorToTypes.prod F F))
    [∀ (A : PerfAlg.{u} p) (x : F.obj A), Module.Projective A.obj (M.value x)]
    (hM : M.IsCartesian) :
    ∃ (N : ℕ) (s : Fin N → M.sections), ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
      (∀ x : F.obj K, (∃ t : M.sections, eval t x ≠ 0) → ∃ i, eval (s i) x ≠ 0) ∧
      ∀ x y : F.obj K,
        (∀ i j, (eval (s i) x ⊗ₜ[K.obj] eval (s j) y : M.value x ⊗[K.obj] M.value y) =
          eval (s j) x ⊗ₜ[K.obj] eval (s i) y) →
        ∀ t t' : M.sections, (eval t x ⊗ₜ[K.obj] eval t' y : M.value x ⊗[K.obj] M.value y) =
          eval t' x ⊗ₜ[K.obj] eval t y := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_eval_ne_zero hF.of_prod_self (fun _ : M.sections ↦ hM) id
  obtain ⟨T', hT'⟩ := exists_finset_eval_tmul_eval_comm hF
    (fun _ : M.sections × M.sections ↦ hM) Prod.fst Prod.snd
  let U : Finset M.sections := T ∪ (T'.image Prod.fst ∪ T'.image Prod.snd)
  have hU {t : M.sections} (ht : t ∈ U) : ∃ i, (U.equivFin.symm i).val = t :=
    ⟨U.equivFin ⟨t, ht⟩, by rw [Equiv.symm_apply_apply]⟩
  refine ⟨U.card, fun i ↦ U.equivFin.symm i, fun K hK ↦ ⟨fun x hx ↦ ?_, fun x y h t t' ↦ ?_⟩⟩
  · obtain ⟨t, ht, htx⟩ := hT K hK x hx
    obtain ⟨i, rfl⟩ := hU (Finset.mem_union_left _ ht)
    exact ⟨i, htx⟩
  · refine hT' K hK x y (fun q hq ↦ ?_) (t, t')
    obtain ⟨i, hi⟩ := hU (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hq)))
    obtain ⟨j, hj⟩ := hU (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hq)))
    rw [← hi, ← hj]
    exact h i j

/-! ### One degree -/

variable {L : ℕ → PointModule F}
  [∀ m (A : PerfAlg.{u} p) (x : F.obj A), Module.Projective A.obj ((L m).value x)]

/-- If sections of the modules `L m`, `m > 0`, generate them at all points over perfect fields, then
those of one degree do. -/
private theorem exists_pos_forall_exists_eval_ne_zero (hF : HasNoetherianCover F)
    (hL : ∀ m, (L m).IsCartesian) (e : ∀ m k, Nonempty (tensorPow (L m) k ≅ L (m * k)))
    (hgen : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K),
      ∃ m > 0, ∃ s : (L m).sections, eval s x ≠ 0) :
    ∃ m > 0, ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K),
      ∃ s : (L m).sections, eval s x ≠ 0 := by
  obtain ⟨T, hT⟩ := exists_finset_eval_ne_zero hF
    (fun i : Σ m : ℕ+, (L m).sections ↦ hL i.1) Sigma.snd
  refine ⟨∏ i ∈ T, (i.1 : ℕ), Finset.prod_pos fun i _ ↦ i.1.pos, fun K hK x ↦ ?_⟩
  obtain ⟨m, hm, s, hs⟩ := hgen K hK x
  obtain ⟨i, hi, hix⟩ := hT K hK x ⟨⟨⟨m, hm⟩, s⟩, hs⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i : Σ m : ℕ+, (L m).sections ↦ (i.1 : ℕ)) hi
  rw [hk]
  exact ⟨_, eval_mapSection_sectionPow_ne_zero hK (e _ k).some hix⟩

/-- **One degree and finitely many sections suffice to generate and to separate points.** Let `L m`
be Cartesian modules on `F` with projective values and with `(L m)^{⊗k} ≅ L (m * k)`, for instance
the powers of a line bundle, and let the pairs of points of `F` have a noetherian cover. Suppose
that, at every point over a perfect field, some section of some `L m`, `m > 0`, does not vanish, and
that two points over a perfect field are equal if the values of the sections of `L m` at these
points are proportional for all `m > 0`. Then there are one `m > 0` and finitely many sections of
`L m` with these two properties. -/
theorem exists_finite_family_separating (hF : HasNoetherianCover (FunctorToTypes.prod F F))
    (hL : ∀ m, (L m).IsCartesian) (e : ∀ m k, Nonempty (tensorPow (L m) k ≅ L (m * k)))
    (hgen : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K),
      ∃ m > 0, ∃ s : (L m).sections, eval s x ≠ 0)
    (hsep : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x y : F.obj K),
      (∀ m > 0, ∀ s t : (L m).sections,
        (eval s x ⊗ₜ[K.obj] eval t y : (L m).value x ⊗[K.obj] (L m).value y) =
          eval t x ⊗ₜ[K.obj] eval s y) → x = y) :
    ∃ m > 0, ∃ (N : ℕ) (s : Fin N → (L m).sections), ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj),
      (∀ x : F.obj K, ∃ i, eval (s i) x ≠ 0) ∧
      ∀ x y : F.obj K,
        (∀ i j, (eval (s i) x ⊗ₜ[K.obj] eval (s j) y : (L m).value x ⊗[K.obj] (L m).value y) =
          eval (s j) x ⊗ₜ[K.obj] eval (s i) y) → x = y := by
  obtain ⟨m₀, hm₀, hgen₀⟩ := exists_pos_forall_exists_eval_ne_zero hF.of_prod_self hL e hgen
  -- Finitely many pairs of sections separate the points. Take a common multiple `m₀ * d` of `m₀`
  -- and of their degrees.
  obtain ⟨T, hT⟩ := exists_finset_eval_tmul_eval_comm hF
    (fun i : Σ m : ℕ+, (L m).sections × (L m).sections ↦ hL i.1) (fun i ↦ i.2.1) fun i ↦ i.2.2
  let d := ∏ i ∈ T, (i.1 : ℕ)
  have hd : 0 < d := Finset.prod_pos fun i _ ↦ i.1.pos
  have hmd : m₀ * d ≠ 0 := (Nat.mul_pos hm₀ hd).ne'
  obtain ⟨N, s, hs⟩ := exists_finite_family_forall_sections hF (hL (m₀ * d))
  refine ⟨m₀ * d, Nat.pos_of_ne_zero hmd, N, s, fun K hK ↦ ⟨fun x ↦ (hs K hK).1 x ?_,
    fun x y h ↦ hsep K hK x y fun m hm t t' ↦ hT K hK x y (fun i hi ↦ ?_) ⟨⟨m, hm⟩, t, t'⟩⟩⟩
  · obtain ⟨t, ht⟩ := hgen₀ K hK x
    exact ⟨_, eval_mapSection_sectionPow_ne_zero hK (e m₀ d).some ht⟩
  obtain ⟨k, hk⟩ := (Finset.dvd_prod_of_mem (fun i : Σ m : ℕ+, (L m).sections × (L m).sections ↦
    (i.1 : ℕ)) hi).mul_left m₀
  exact eval_tmul_eval_comm_of_tensorPow_iso hK (right_ne_zero_of_mul (hk ▸ hmd))
    ((e _ k).some ≪≫ eqToIso (congrArg L hk.symm)) ((hs K hK).2 x y h) _ _

end TauCeti.PointModule
