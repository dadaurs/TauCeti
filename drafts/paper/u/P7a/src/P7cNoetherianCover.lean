/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.Topology.NoetherianSpace
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Functors of perfect rings covered by noetherian spectra

Let `F` be a functor from perfect rings in which `p = 0` to types. We say that `F` *has a noetherian
cover* (`TauCeti.HasNoetherianCover F`) if there are finitely many points `x k ∈ F(A k)` over
perfect rings `A k` with noetherian prime spectrum, such that every point of `F` over a perfect
field is the image of one of them. The rings `A k` themselves are rarely noetherian. The functor of
points of the perfection of a scheme of finite type over `𝔽_p` has a noetherian cover, and so does
every functor to which finitely many such schemes map, surjectively on points over fields.

Let `M` be a vector bundle on `F`, and `s`, `t` two sections. The points over fields where `s` and
`t` agree form a closed subset in each `Spec (A k)`: it is defined by the values of all linear forms
on the difference of `s` and `t` (`TauCeti.PointModule.IsCartesian.restrict_eq_restrict_iff`). So if
`F` has a noetherian cover, then a common locus of agreement of a family of pairs of sections is
already the locus for finitely many of them
(`TauCeti.HasNoetherianCover.exists_finset_forall_eval_eq`). The pairs may be sections of different
bundles. In this form the noetherian property of projective schemes over `𝔽_p` applies to a functor
such as a Witt vector Schubert variety before it is known to be representable.

## Main declarations

* `TauCeti.PointModule.IsCartesian.restrict_eq_restrict_iff`: linear forms detect the points where
  two elements of a projective value agree.
* `TauCeti.HasNoetherianCover F`: the points of `F` over perfect fields come from finitely many
  points over perfect rings with noetherian spectrum.
* `TauCeti.HasNoetherianCover.of_finite`, `TauCeti.HasNoetherianCover.of_surjective`: constructions
  from a finite family of points and from a finite family of maps of functors.
* `TauCeti.HasNoetherianCover.exists_finset_forall_eval_eq`: finitely many pairs of sections define
  the common locus of agreement.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), proof of Theorem 8.3.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti

variable {p : ℕ} {F : PerfAlg.{u} p ⥤ Type u} {A B : PerfAlg.{u} p}

/-- **Linear forms detect where two elements of a value agree.** Let `M` be a Cartesian module on
`F` with projective value at `x ∈ F(A)`. Two elements of this value have the same image under the
transition map along `f : A ⟶ B` if and only if their images under all linear forms agree in
`B`. -/
theorem PointModule.IsCartesian.restrict_eq_restrict_iff {M : PointModule F} (hM : M.IsCartesian)
    (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y)
    [Module.Projective A.obj (M.value x)] {a b : M.value x} :
    M.restrict f h a = M.restrict f h b ↔
      ∀ φ : Module.Dual A.obj (M.value x), f.hom.hom (φ a) = f.hom.hom (φ b) := by
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  have hl : IsBaseChange B.obj l := hM.isBaseChange f h rfl fun _ ↦ rfl
  have key : l a = l b ↔ (1 : B.obj) ⊗ₜ[A.obj] a = (1 : B.obj) ⊗ₜ[A.obj] b := by
    rw [← hl.equiv.injective.eq_iff, hl.equiv_tmul, hl.equiv_tmul, one_smul, one_smul]
  refine key.trans ⟨fun H φ ↦ ?_, fun H ↦ Module.Dual.eq_of_baseChange_eq fun φ ↦ ?_⟩
  · exact (φ.baseChange_apply_one_tmul a).symm.trans
      (congr(φ.baseChange B.obj $H).trans (φ.baseChange_apply_one_tmul b))
  · exact (φ.baseChange_apply_one_tmul a).trans
      ((H φ).trans (φ.baseChange_apply_one_tmul b).symm)

/-- `F` has a noetherian cover if there are finitely many points of `F` over perfect rings with
noetherian prime spectrum such that every point of `F` over a perfect field is the image of one of
them. -/
def HasNoetherianCover (F : PerfAlg.{u} p ⥤ Type u) : Prop :=
  ∃ (n : ℕ) (A : Fin n → PerfAlg.{u} p) (x : ∀ k, F.obj (A k)),
    (∀ k, NoetherianSpace (PrimeSpectrum (A k).obj)) ∧
      ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
        ∃ (k : Fin n) (f : A k ⟶ K), F.map f (x k) = y

/-- Unfolds `TauCeti.HasNoetherianCover`. -/
theorem hasNoetherianCover_iff :
    HasNoetherianCover F ↔ ∃ (n : ℕ) (A : Fin n → PerfAlg.{u} p) (x : ∀ k, F.obj (A k)),
      (∀ k, NoetherianSpace (PrimeSpectrum (A k).obj)) ∧
        ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
          ∃ (k : Fin n) (f : A k ⟶ K), F.map f (x k) = y :=
  Iff.rfl

namespace HasNoetherianCover

/-- A finite family of points over perfect rings with noetherian spectrum which gives all points
over perfect fields is a noetherian cover, for any finite index type. -/
theorem of_finite {κ : Type*} [Finite κ] {A : κ → PerfAlg.{u} p}
    [∀ k, NoetherianSpace (PrimeSpectrum (A k).obj)] (x : ∀ k, F.obj (A k))
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
      ∃ (k : κ) (f : A k ⟶ K), F.map f (x k) = y) : HasNoetherianCover F := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, fun i ↦ A (e.symm i), fun i ↦ x (e.symm i), fun _ ↦ inferInstance, fun K hK y ↦ ?_⟩
  obtain ⟨k, hk⟩ := h K hK y
  obtain ⟨i, rfl⟩ := e.symm.surjective k
  exact ⟨i, hk⟩

/-- If finitely many functors with noetherian covers map to `F`, jointly surjectively on points over
perfect fields, then `F` has a noetherian cover. -/
theorem of_surjective {κ : Type*} [Finite κ] {G : κ → PerfAlg.{u} p ⥤ Type u}
    (hG : ∀ k, HasNoetherianCover (G k)) (η : ∀ k, G k ⟶ F)
    (h : ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (y : F.obj K),
      ∃ (k : κ) (z : (G k).obj K), (η k).app K z = y) : HasNoetherianCover F := by
  choose n A x hA hx using hG
  have (i : Σ k, Fin (n k)) : NoetherianSpace (PrimeSpectrum (A i.1 i.2).obj) := hA i.1 i.2
  refine .of_finite (κ := Σ k, Fin (n k)) (A := fun i ↦ A i.1 i.2)
    (fun i ↦ (η i.1).app _ (x i.1 i.2)) fun K hK y ↦ ?_
  obtain ⟨k, z, rfl⟩ := h K hK y
  obtain ⟨i, f, rfl⟩ := hx k K hK z
  exact ⟨⟨k, i⟩, f, ((η k).naturality_apply f (x k i)).symm⟩

/-- If the pairs of points of `F` have a noetherian cover, then so do the points of `F`. -/
theorem of_prod_self (h : HasNoetherianCover (FunctorToTypes.prod F F)) : HasNoetherianCover F :=
  .of_surjective (κ := Unit) (fun _ ↦ h) (fun _ ↦ FunctorToTypes.prod.fst) fun _ _ y ↦
    ⟨(), (y, y), rfl⟩

open PointModule

/-- For one point `x ∈ F(A)` with `Spec A` noetherian: finitely many pairs of sections of vector
bundles define the common locus of agreement among the images of `x` over fields. -/
private theorem exists_finset_forall_eval_map_eq [NoetherianSpace (PrimeSpectrum A.obj)]
    (x : F.obj A) {ι : Type*} {M : ι → PointModule F} {r : ι → ℕ}
    (hM : ∀ i, (M i).IsVectorBundle (r i)) (s t : ∀ i, (M i).sections) :
    ∃ T : Finset ι, ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (f : A ⟶ K),
      (∀ i ∈ T, eval (s i) (F.map f x) = eval (t i) (F.map f x)) →
        ∀ i, eval (s i) (F.map f x) = eval (t i) (F.map f x) := by
  -- The locus of agreement of `s i` and `t i` is the zero locus of the values of linear forms.
  let Z (i : ι) : Set (PrimeSpectrum A.obj) := PrimeSpectrum.zeroLocus
    (Set.range fun φ : Module.Dual A.obj ((M i).value x) ↦ φ (eval (s i) x) - φ (eval (t i) x))
  have hZ (K : PerfAlg.{u} p) (hK : IsField K.obj) (f : A ⟶ K) :
      ∃ q : PrimeSpectrum A.obj, ∀ i, eval (s i) (F.map f x) = eval (t i) (F.map f x) ↔
        q ∈ Z i := by
    let := hK.toField
    refine ⟨⟨RingHom.ker f.hom.hom, RingHom.ker_isPrime _⟩, fun i ↦ ?_⟩
    have := (hM i).projective x
    have h := (hM i).isCartesian.restrict_eq_restrict_iff f rfl (a := eval (s i) x)
      (b := eval (t i) x)
    rw [restrict_eval, restrict_eval] at h
    refine h.trans ?_
    rw [PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]
    exact forall_congr' fun φ ↦ by rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
  obtain ⟨T, hT⟩ := (NoetherianSpace.isCompact (⋃ i, (Z i)ᶜ)).elim_finite_subcover
    (fun i ↦ (Z i)ᶜ) (fun i ↦ (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl) subset_rfl
  refine ⟨T, fun K hK f h i ↦ ?_⟩
  obtain ⟨q, hq⟩ := hZ K hK f
  by_contra hi
  obtain ⟨j, hj, hqj⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_iUnion.mpr ⟨i, mt (hq i).mpr hi⟩))
  exact hqj ((hq j).mp (h j hj))

/-- **The noetherian property for sections of vector bundles.** Let `F` have a noetherian cover and
let `s i`, `t i` be a family of pairs of sections of vector bundles `M i` on `F`. There are finitely
many `i` such that `s` and `t` agree for all `i` at every point over a perfect field at which they
agree for these. -/
theorem exists_finset_forall_eval_eq (hF : HasNoetherianCover F) {ι : Type*}
    {M : ι → PointModule F} {r : ι → ℕ} (hM : ∀ i, (M i).IsVectorBundle (r i))
    (s t : ∀ i, (M i).sections) :
    ∃ T : Finset ι, ∀ (K : PerfAlg.{u} p) (_ : IsField K.obj) (x : F.obj K),
      (∀ i ∈ T, eval (s i) x = eval (t i) x) → ∀ i, eval (s i) x = eval (t i) x := by
  classical
  obtain ⟨n, A, x, hA, hx⟩ := hF
  choose T hT using fun k ↦ exists_finset_forall_eval_map_eq (x k) hM s t
  refine ⟨Finset.univ.biUnion T, fun K hK y h ↦ ?_⟩
  obtain ⟨k, f, rfl⟩ := hx K hK y
  exact hT k K hK f fun i hi ↦ h i (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩)

end HasNoetherianCover

end TauCeti
