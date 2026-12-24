/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import TauCeti.AlgebraicGeometry.AdicSpace.PatchPresentation
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.DirectLimit
import TauCeti.RingTheory.Extension.Presentation.Models
import TauCeti.RingTheory.Valuation.FppfModel

/-!
# Finitely presented v-covers descend to a stage of a directed colimit

Let `L` be the colimit of a directed system of rings `A i` and let `B` be an `A i₀`-algebra of
finite presentation. If the base change `L → L ⊗[A i₀] B` is a v-cover, then so is
`A k → A k ⊗[A i₀] B` for every large enough `k`
(`RingHom.IsVCover.exists_stage_isVCover_tensorProduct`). In particular a v-cover of finite
presentation of an `R`-algebra is the base change of a v-cover of finite presentation of a
finitely generated `R`-subalgebra (`RingHom.IsVCover.exists_subalgebra_fg_isVCover`). This is
the affine case of Rydh's approximation of universally subtrusive morphisms of finite
presentation, and it reduces descent questions for finitely presented v-covers to Noetherian
bases. The index is a directed preorder, not a general filtered category.

## Proof

A homomorphism `φ : R → V` to a valuation domain has a point `comap φ (ofValuationRing V)` of
the valuation spectrum `Spv R`, and `φ` *lifts valuatively* along `f : R → S`
(`RingHom.HasValuativeLift`) if `f` passes the test of `RingHom.IsVCover` at `φ`.

* *Openness.* If `S` is of finite type over `R`, the kernel of `φ` is finitely generated and
  `φ` lifts valuatively along `R → S`, then so does every homomorphism to a valuation domain
  whose point lies in a suitable neighbourhood of the point of `φ` for the patch topology
  (`RingHom.HasValuativeLift.exists_isOpen_patchTopology`). After replacing `V` by a valuation
  subring of the fraction field `κ` of `R ⧸ ker φ`, the local fppf model
  (`ValuationSubring.exists_subalgebra_fg_faithfullyFlat_finitePresentation`) gives a finitely
  generated `R`-subalgebra `D` of `κ` contained in `V` and a faithfully flat `D`-algebra that
  receives `S`. Write the generators of `D` as fractions `a/b`. The neighbourhood consists of
  the points that vanish on generators of `ker φ`, do not vanish at `b`, and are at most the
  value of `b` at the numerators `a`. A homomorphism `φ'` with such a point extends to `D`, and
  the extension lifts along the faithfully flat `D`-algebra.
* *Compactness.* Closed subsets `K i` of the spaces `Spv (A i)` for the patch topology that
  are nonempty and respected by the transition maps contain the restrictions of a single point
  of `Spv L` (`TauCeti.ValuationSpectrum.exists_forall_comap_mem_of_isClosed_patchTopology`):
  the patch topology is compact Hausdorff and `Spv L` is the inverse limit of the `Spv (A i)`.
* *Descent to a stage.* The algebra `B` is the base change of an algebra of finite type over a
  finitely generated subring `R` of `A i₀`, which is Noetherian, so the openness statement
  applies at every point of `Spv R`. Let `U` be the union of the patch-open subsets of `Spv R`
  all of whose homomorphisms lift, so that a homomorphism lifts exactly when its point lies in `U`
  (`RingHom.exists_isOpen_patchTopology_forall_mem_iff_hasValuativeLift`), and let `K i`
  be the set of the points of `Spv (A i)` that are at most one everywhere and restrict outside
  `U`. If no `K i` were empty, the compactness statement would give a point of `Spv L`, hence a
  homomorphism from `L` to a valuation domain
  whose restriction to `R` does not lift, contradicting the hypothesis. At a stage where `K i`
  is empty every homomorphism to a valuation domain restricts into `U`, so it lifts.

The general statement needs no Noetherian hypothesis on the stages: only the auxiliary subring
`R` is Noetherian, and it is not required to be a stage.

## Main definitions

* `TauCeti.ValuationSpectrum.ofValuationRing`: the point of the valuation spectrum of a
  valuation domain, given by divisibility.
* `RingHom.HasValuativeLift`: a homomorphism to a valuation domain lifts along a ring
  homomorphism after an injective local homomorphism of valuation domains.

## Main results

* `TauCeti.ValuationSpectrum.exists_comap_ofValuationRing_eq`: a point of `Spv A` that is at
  most one everywhere is the point of a homomorphism to a valuation domain.
* `RingHom.HasValuativeLift.exists_isOpen_patchTopology`: openness of valuative lifting.
* `RingHom.exists_isOpen_patchTopology_forall_mem_iff_hasValuativeLift`: over a Noetherian ring the
  valuative lifting locus of an algebra of finite type is an open subset of the valuation spectrum
  for the patch topology.
* `TauCeti.ValuationSpectrum.exists_forall_comap_mem_of_isClosed_patchTopology`: patch
  compactness for the valuation spectrum of a directed colimit.
* `RingHom.IsVCover.exists_stage_forall_hasValuativeLift`,
  `RingHom.IsVCover.exists_stage_isVCover_tensorProduct`: a finitely presented v-cover of a
  directed colimit descends to a stage.
* `RingHom.IsVCover.exists_subalgebra_fg_isVCover`: a finitely presented v-cover descends to a
  finitely generated subalgebra.

## References

* D. Rydh, *Submersions and effective descent of étale morphisms*, Bull. Soc. Math. France 138
  (2010), Theorem 6.4.
* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2.
-/

public section

universe u

open TensorProduct

namespace TauCeti.ValuationSpectrum

open Topology

/-! ### The point of a homomorphism to a valuation domain -/

section ValuationRing

variable (V : Type*) [CommRing V] [IsDomain V] [ValuationRing V]

/-- The point of the valuation spectrum of a valuation domain `V` given by divisibility:
`x` is at most `y` when `y` divides `x`. -/
def ofValuationRing : Spv V :=
  ⟨{ vle x y := y ∣ x
     vle_total x y := ValuationRing.dvd_total y x
     vle_trans hxy hyz := dvd_trans hyz hxy
     vle_add hxz hyz := dvd_add hxz hyz
     mul_vle_mul_left h z := mul_dvd_mul_right h z
     vle_mul_cancel hz h := by
       refine (mul_dvd_mul_iff_right fun h0 ↦ hz ?_).mp h
       rw [h0]
     not_vle_one_zero h := zero_ne_one (zero_dvd_iff.mp h).symm
     vle_mul_comm {x y} := (mul_comm y x).dvd }⟩

variable {V}

/-- The point of a valuation domain compares by divisibility. -/
@[simp]
theorem vle_ofValuationRing {x y : V} : (ofValuationRing V).toValuativeRel.vle x y ↔ y ∣ x :=
  Iff.rfl

end ValuationRing

section Field

variable {K : Type*} [Field K]

/-- The point of a valuation subring of a field, defined by divisibility, is the restriction
of the point of the field with that valuation subring. -/
theorem comap_subtype_valuationSubring (w : Spv K) :
    comap w.valuation.valuationSubring.subtype w =
      ofValuationRing w.valuation.valuationSubring := by
  refine ext' fun x y ↦ ?_
  rw [comap_vle, vle_ofValuationRing, ← valuation_le_iff]
  exact (Valuation.integer.integers w.valuation).le_iff_dvd

end Field

section TestMap

variable {A : Type u} [CommRing A]

/-- The point of a homomorphism to a valuation domain is at most one on every element. -/
theorem vle_one_comap_ofValuationRing {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    (ψ : A →+* V) (a : A) : (comap ψ (ofValuationRing V)).toValuativeRel.vle a 1 := by
  rw [comap_vle, vle_ofValuationRing, map_one]
  exact one_dvd _

/-- A point of the valuation spectrum that is at most one on every element is the point of
a homomorphism to a valuation domain: the valuation subring of the fraction field of the
quotient by the support. -/
theorem exists_comap_ofValuationRing_eq (v : Spv A) (hv : ∀ a, v.toValuativeRel.vle a 1) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (ψ : A →+* V),
      comap ψ (ofValuationRing V) = v := by
  let K := FractionRing (A ⧸ v.supp)
  let q : Spv (A ⧸ v.supp) := quotientLift v.supp le_rfl
  have hq : comap (Ideal.Quotient.mk v.supp) q = v := comap_quotientLift v.supp le_rfl
  have hS : nonZeroDivisors (A ⧸ v.supp) ≤ q.supp.primeCompl := by
    intro x hx hmem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ v.supp := by
      rw [← hq, mem_supp_iff, comap_vle, map_zero]
      exact (mem_supp_iff _ _).mp hmem
    exact nonZeroDivisors.ne_zero hx (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  let w : Spv K := localizationComapSection (nonZeroDivisors (A ⧸ v.supp)) K q hS
  let ψ₀ : A →+* K := (algebraMap (A ⧸ v.supp) K).comp (Ideal.Quotient.mk v.supp)
  have hw : comap ψ₀ w = v := by
    rw [← comap_comap, comap_localizationComapSection, hq]
  have hmem (a : A) : ψ₀ a ∈ w.valuation.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, ← map_one w.valuation, valuation_le_iff,
      ← map_one ψ₀, ← comap_vle, hw]
    exact hv a
  refine ⟨w.valuation.valuationSubring, inferInstance, inferInstance, inferInstance,
    ψ₀.codRestrict w.valuation.valuationSubring.toSubring hmem, ?_⟩
  rw [← comap_subtype_valuationSubring, comap_comap]
  exact hw

end TestMap

/-! ### The patch topology -/

section Patch

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The condition `a ≤ b` is clopen for the patch topology. -/
theorem isClopen_patchTopology_setOf_vle (a b : A) :
    IsClopen[patchTopology A] {v : Spv A | v.toValuativeRel.vle a b} := by
  let : TopologicalSpace (Spv A) := patchTopology A
  have h : {v : Spv A | v.toValuativeRel.vle a b} =
      toPatch ⁻¹' {g : A × A → Bool | g (a, b) = true} := by
    ext v
    simp
  rw [h]
  exact ((isClopen_discrete {true}).preimage (continuous_apply (a, b))).preimage
    isClosedEmbedding_toPatch.continuous

/-- The patch topology is Hausdorff. -/
theorem t2Space_patchTopology : @T2Space (Spv A) (patchTopology A) :=
  let : TopologicalSpace (Spv A) := patchTopology A
  isClosedEmbedding_toPatch.isEmbedding.t2Space

/-- Pulling back along a ring homomorphism is continuous for the patch topologies. -/
theorem continuous_patchTopology_comap (φ : A →+* B) :
    Continuous[patchTopology B, patchTopology A] (comap φ) := by
  let : TopologicalSpace (Spv A) := patchTopology A
  let : TopologicalSpace (Spv B) := patchTopology B
  refine isClosedEmbedding_toPatch.isInducing.continuous_iff.mpr (continuous_pi fun p ↦ ?_)
  have h : (fun v : Spv B ↦ (toPatch ∘ comap φ) v p) = fun v ↦ toPatch v (φ p.1, φ p.2) := by
    funext v
    rw [Bool.eq_iff_iff]
    simp
  rw [h]
  exact (continuous_apply (φ p.1, φ p.2)).comp isClosedEmbedding_toPatch.continuous

end Patch

/-! ### The valuation spectrum of a directed colimit -/

section DirectLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {A : ι → Type*} [∀ i, CommRing (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j} [DirectedSystem A fun i j h ↦ t i j h]
  {L : Type*} [CommRing L] {φ : ∀ i, A i →+* L}

/-- **Patch compactness for the valuation spectrum of a directed colimit.** Let `L` be the
colimit of a directed system of rings `A i`, and let `K i` be nonempty patch-closed subsets of
the spaces `Spv (A i)` that the transition maps of the valuation spectra respect. Then some
point of `Spv L` restricts into every `K i`. -/
theorem exists_forall_comap_mem_of_isClosed_patchTopology
    (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a) (hcover : ∀ x : L, ∃ i a, φ i a = x)
    (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)
    (K : ∀ i, Set (Spv (A i))) (hK : ∀ i, IsClosed[patchTopology (A i)] (K i))
    (hne : ∀ i, (K i).Nonempty)
    (hmap : ∀ i j (h : i ≤ j), ∀ v ∈ K j, comap (t i j h) v ∈ K i) :
    ∃ v : Spv L, ∀ i, comap (φ i) v ∈ K i := by
  classical
  let : ∀ i, TopologicalSpace (Spv (A i)) := fun i ↦ patchTopology (A i)
  have : ∀ i, CompactSpace (Spv (A i)) := fun i ↦ compactSpace_patchTopology
  have : ∀ i, T2Space (Spv (A i)) := fun i ↦ t2Space_patchTopology
  have hcomap (i j) (h : i ≤ j) : Continuous (comap (t i j h)) :=
    continuous_patchTopology_comap _
  have htt (i j k) (hij : i ≤ j) (hjk : j ≤ k) :
      (t j k hjk).comp (t i j hij) = t i k (hij.trans hjk) :=
    RingHom.ext fun a ↦ DirectedSystem.map_map' (f := t) hij hjk a
  have : Nonempty ι := ⟨(hcover 0).choose⟩
  -- the families that are compatible below `j` and lie in `K j` at `j`
  let C : ι → Set (∀ i, Spv (A i)) := fun j ↦
    {w | w j ∈ K j ∧ ∀ i (h : i ≤ j), comap (t i j h) (w j) = w i}
  have hCcl (j) : IsClosed (C j) := by
    have hC : C j = (fun w ↦ w j) ⁻¹' K j ∩
        ⋂ i, ⋂ (h : i ≤ j), {w | comap (t i j h) (w j) = w i} := by
      ext w
      simp [C]
    rw [hC]
    exact ((hK j).preimage (continuous_apply j)).inter (isClosed_iInter fun i ↦
      isClosed_iInter fun h ↦ isClosed_eq ((hcomap i j h).comp (continuous_apply j))
        (continuous_apply i))
  have hCdir : Directed (· ⊇ ·) C := fun j₁ j₂ ↦ by
    obtain ⟨k, h₁, h₂⟩ := exists_ge_ge j₁ j₂
    have aux : ∀ j, j ≤ k → C k ⊆ C j := fun j hjk w hw ↦ by
      have hwj : w j = comap (t j k hjk) (w k) := (hw.2 j hjk).symm
      refine ⟨hwj ▸ hmap j k hjk _ hw.1, fun i h ↦ ?_⟩
      rw [hwj, comap_comap, htt, hw.2]
    exact ⟨k, aux j₁ h₁, aux j₂ h₂⟩
  have hCne (j) : (C j).Nonempty := by
    obtain ⟨v, hv⟩ := hne j
    have hself : comap (t j j le_rfl) v = v := by
      have hid : t j j le_rfl = RingHom.id _ :=
        RingHom.ext fun a ↦ DirectedSystem.map_self' (f := t) a
      rw [hid, comap_id, id]
    refine ⟨fun i ↦ if h : i ≤ j then comap (t i j h) v else (hne i).some, ?_, fun i h ↦ ?_⟩
    · simp only [dite_eq_left le_rfl, hself]
      exact hv
    · simp only [dite_eq_left le_rfl, dite_eq_left h, hself]
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hCdir
    hCne (fun j ↦ (hCcl j).isCompact) hCcl
  rw [Set.mem_iInter] at hw
  have hwr : w ∈ Set.range fun (v : Spv L) i ↦ comap (φ i) v := by
    rw [range_pi_comap hφt hcover hker]
    exact fun i j h ↦ (hw j).2 i h
  obtain ⟨v, rfl⟩ := hwr
  exact ⟨v, fun i ↦ (hw i).1⟩

end DirectLimit

end TauCeti.ValuationSpectrum

namespace RingHom

open TauCeti TauCeti.ValuationSpectrum Topology

/-! ### Valuative lifts -/

section HasValuativeLift

variable {A B : Type*} [CommRing A] [CommRing B] {V : Type u} [CommRing V]

/-- A homomorphism `φ : A →+* V` *lifts valuatively* along `f : A →+* B` if there are a
valuation domain `W`, an injective local homomorphism `e : V →+* W` and `ψ : B →+* W` with
`ψ ∘ f = e ∘ φ`. A homomorphism is a v-cover when every homomorphism to a valuation domain
lifts valuatively along it. -/
def HasValuativeLift (f : A →+* B) (φ : A →+* V) : Prop :=
  ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
    (ψ : B →+* W), Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ

/-- Unfolding `RingHom.HasValuativeLift`. -/
theorem hasValuativeLift_iff (f : A →+* B) (φ : A →+* V) :
    f.HasValuativeLift φ ↔
      ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (e : V →+* W)
        (ψ : B →+* W), Function.Injective e ∧ IsLocalHom e ∧ ψ.comp f = e.comp φ :=
  Iff.rfl

/-- If `φ` lifts valuatively along `f`, then its restriction along `g` lifts valuatively along
any `f'` forming a commutative square with `f` over `g`. -/
theorem HasValuativeLift.of_comp_eq {A' B' : Type*} [CommRing A'] [CommRing B'] {f : A →+* B}
    {φ : A →+* V} (h : f.HasValuativeLift φ) {f' : A' →+* B'} {g : A' →+* A} (u : B' →+* B)
    (hu : u.comp f' = f.comp g) : f'.HasValuativeLift (φ.comp g) := by
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := h
  exact ⟨W, i₁, i₂, i₃, e, ψ.comp u, he, he', by
    rw [RingHom.comp_assoc, hu, ← RingHom.comp_assoc, hψ, RingHom.comp_assoc]⟩

/-- Valuative lifts pass to pushouts: a homomorphism out of `S` lifts valuatively along
`S →+* S'` if its restriction to `R` lifts valuatively along `R →+* R'`, for a pushout square
of rings `R`, `S`, `R'`, `S'`. -/
theorem HasValuativeLift.of_isPushout (R S R' S' : Type*) [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']
    {φ : S →+* V} (h : (algebraMap R R').HasValuativeLift (φ.comp (algebraMap R S))) :
    (algebraMap S S').HasValuativeLift φ := by
  obtain ⟨W, i₁, i₂, i₃, e, ψ, he, he', hψ⟩ := h
  let _ : Algebra R W := ((e.comp φ).comp (algebraMap R S)).toAlgebra
  let F : S →ₐ[R] W := { e.comp φ with commutes' := fun _ ↦ rfl }
  let G : R' →ₐ[R] W := { ψ with commutes' := fun r ↦ congr($hψ r) }
  refine ⟨W, i₁, i₂, i₃, e, (Algebra.pushoutDesc S' F G fun _ _ ↦ mul_comm _ _).toRingHom, he,
    he', ?_⟩
  ext x
  exact Algebra.pushoutDesc_left S' F G (fun _ _ ↦ mul_comm _ _) x

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Valuative lifts pass to base changes: a homomorphism out of `S` lifts valuatively along
`S →+* S ⊗[R] T` if its restriction to `R` lifts valuatively along `R →+* T`. -/
theorem HasValuativeLift.tensorProduct {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] {φ : S →+* V}
    (h : (algebraMap R T).HasValuativeLift (φ.comp (algebraMap R S))) :
    (algebraMap S (S ⊗[R] T)).HasValuativeLift φ :=
  .of_isPushout R S T (S ⊗[R] T) h

end HasValuativeLift

/-- A homomorphism is a v-cover if and only if every homomorphism to a valuation domain lifts
valuatively along it. -/
theorem isVCover_iff_forall_hasValuativeLift {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) : f.IsVCover ↔ ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      (φ : A →+* V), f.HasValuativeLift φ :=
  isVCover_iff f

/-! ### Openness of valuative lifting -/

section Neighbourhood

variable {R : Type u} [CommRing R] {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V]

/-- A homomorphism `φ` from a ring `R` to a valuation domain `V` factors through a valuation
subring of the fraction field of `R ⧸ ker φ`, followed by an injective local homomorphism
to `V`. -/
private theorem exists_valuationSubring_fractionRing_quotient (φ : R →+* V) (p : Ideal R)
    [p.IsPrime] (hp : RingHom.ker φ = p) :
    ∃ (O : ValuationSubring (FractionRing (R ⧸ p)))
      (hO : ∀ r, algebraMap R (FractionRing (R ⧸ p)) r ∈ O) (e₀ : O →+* V),
      Function.Injective e₀ ∧ IsLocalHom e₀ ∧
        e₀.comp ((algebraMap R _).codRestrict O hO) = φ := by
  subst hp
  let κ := FractionRing (R ⧸ RingHom.ker φ)
  let K := FractionRing V
  have hinj : Function.Injective ((algebraMap V K).comp (RingHom.kerLift φ)) :=
    (IsFractionRing.injective V K).comp (RingHom.kerLift_injective φ)
  let ι : κ →+* K := IsFractionRing.lift hinj
  have hι (r : R) : ι (algebraMap R κ r) = algebraMap V K (φ r) := by
    rw [IsScalarTower.algebraMap_apply R (R ⧸ RingHom.ker φ) κ, IsFractionRing.lift_algebraMap]
    rfl
  let O : ValuationSubring κ := (ValuationRing.valuation V K).valuationSubring.comap ι
  have hmem (x : O) : ι x ∈ (ValuationRing.valuation V K).integer := x.property
  let e₀ : O →+* V := (ValuationRing.equivInteger V K).symm.toRingHom.comp
    ((ι.comp O.subtype).codRestrict _ hmem)
  have he₀ (x : O) : algebraMap V K (e₀ x) = ι x := by
    rw [← ValuationRing.coe_equivInteger_apply]
    simp [e₀]
    rfl
  have hO (r : R) : algebraMap R κ r ∈ O := by
    rw [ValuationSubring.mem_comap, hι]
    exact (ValuationRing.mem_integer_iff V K _).mpr ⟨φ r, rfl⟩
  refine ⟨O, hO, e₀, fun x y h ↦ ?_, ⟨fun x hx ↦ ?_⟩, ?_⟩
  · exact Subtype.ext (ι.injective (by rw [← he₀, ← he₀, h]))
  · obtain ⟨y, hy⟩ := hx.exists_right_inv
    have hxy : ι x * algebraMap V K y = 1 := by rw [← he₀, ← map_mul, hy, map_one]
    have hx0 : (x : κ) ≠ 0 := fun h0 ↦ by simp [h0] at hxy
    have hinv : (x : κ)⁻¹ ∈ O := by
      rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_right hxy]
      exact (ValuationRing.mem_integer_iff V K _).mpr ⟨y, rfl⟩
    exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · ext r
    exact IsFractionRing.injective V K (by rw [RingHom.comp_apply, he₀]; exact hι r)

/-- Let `s` be a set of elements of an `R`-algebra `κ` with a common denominator `b`, and let
`φ' : R →+* V'` be a homomorphism to a domain that kills the kernel of `R → κ`, does not kill
`b`, and makes `φ' b` divide the numerators. Then `φ'` extends to the subalgebra generated
by `s`. -/
private theorem exists_ringHom_adjoin_comp_algebraMap_eq {R κ V' : Type*} [CommRing R]
    [CommRing κ] [Algebra R κ] [CommRing V'] [IsDomain V'] (φ' : R →+* V')
    (hker : RingHom.ker (algebraMap R κ) ≤ RingHom.ker φ') (s : Set κ) (b : R) (hb : φ' b ≠ 0)
    (a : κ → R) (ha : ∀ x ∈ s, algebraMap R κ (a x) = algebraMap R κ b * x)
    (hdvd : ∀ x ∈ s, φ' b ∣ φ' (a x)) :
    ∃ θ : Algebra.adjoin R s →+* V', θ.comp (algebraMap R (Algebra.adjoin R s)) = φ' := by
  let _ : Algebra R V' := φ'.toAlgebra
  choose! y hy using hdvd
  -- the graph of the extension, as a subalgebra of the product
  let Γ : Subalgebra R (κ × V') := Algebra.adjoin R ((fun x ↦ (x, y x)) '' s)
  have key : ∀ z ∈ Γ, ∃ (n : ℕ) (r : R),
      algebraMap R κ b ^ n * z.1 = algebraMap R κ r ∧ φ' b ^ n * z.2 = φ' r := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨1, a x, by simp [ha x hx], by simp [hy x hx]⟩
    | algebraMap r => exact ⟨0, r, by simp, by simp [RingHom.algebraMap_toAlgebra]⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨n₁, r₁, h₁, h₁'⟩ := h₁
      obtain ⟨n₂, r₂, h₂, h₂'⟩ := h₂
      refine ⟨n₁ + n₂, b ^ n₂ * r₁ + b ^ n₁ * r₂, ?_, ?_⟩
      · simp only [Prod.fst_add, map_add, map_mul, map_pow, ← h₁, ← h₂]
        ring
      · simp only [Prod.snd_add, map_add, map_mul, map_pow, ← h₁', ← h₂']
        ring
    | mul z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨n₁, r₁, h₁, h₁'⟩ := h₁
      obtain ⟨n₂, r₂, h₂, h₂'⟩ := h₂
      refine ⟨n₁ + n₂, r₁ * r₂, ?_, ?_⟩
      · simp only [Prod.fst_mul, map_mul, ← h₁, ← h₂]
        ring
      · simp only [Prod.snd_mul, map_mul, ← h₁', ← h₂']
        ring
  have hfst : ∀ z : Γ, z.val.1 ∈ Algebra.adjoin R s := fun z ↦
    Algebra.adjoin_le (S := (Algebra.adjoin R s).comap (AlgHom.fst R κ V'))
      (by rintro _ ⟨x, hx, rfl⟩; exact Algebra.subset_adjoin hx) z.property
  let π₁ : Γ →ₐ[R] Algebra.adjoin R s := ((AlgHom.fst R κ V').comp Γ.val).codRestrict _ hfst
  have hinj : Function.Injective π₁ := by
    refine (injective_iff_map_eq_zero π₁).mpr fun z hz ↦ ?_
    have hz1 : z.val.1 = 0 := congrArg Subtype.val hz
    obtain ⟨n, r, hr, hr'⟩ := key z z.property
    rw [hz1, mul_zero] at hr
    have hr0 : φ' r = 0 := hker (RingHom.mem_ker.mpr hr.symm)
    rw [hr0] at hr'
    exact Subtype.ext (Prod.ext hz1 ((mul_eq_zero.mp hr').resolve_left (pow_ne_zero n hb)))
  have hsurj : Function.Surjective π₁ := fun d ↦ by
    have hle : Algebra.adjoin R s ≤ Γ.map (AlgHom.fst R κ V') :=
      Algebra.adjoin_le fun x hx ↦ ⟨(x, y x), Algebra.subset_adjoin ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨z, hz, hzd⟩ := hle d.property
    exact ⟨⟨z, hz⟩, Subtype.ext hzd⟩
  let θ : Algebra.adjoin R s →ₐ[R] V' := ((AlgHom.snd R κ V').comp Γ.val).comp
    (AlgEquiv.ofBijective π₁ ⟨hinj, hsurj⟩).symm.toAlgHom
  exact ⟨θ.toRingHom, RingHom.ext fun r ↦ θ.commutes r⟩

/-- Finitely many elements of the fraction field of `R ⧸ p`, for a prime ideal `p` of `R`, have a
common denominator in `R`. -/
private theorem exists_notMem_forall_exists_algebraMap_eq_mul (p : Ideal R) [p.IsPrime]
    (s : Finset (FractionRing (R ⧸ p))) :
    ∃ b ∉ p, ∀ x ∈ s, ∃ a : R, algebraMap R (FractionRing (R ⧸ p)) a =
      algebraMap R (FractionRing (R ⧸ p)) b * x := by
  obtain ⟨⟨b', hb'⟩, hb''⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (R ⧸ p)) s
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b'
  refine ⟨b, fun hbp ↦ nonZeroDivisors.ne_zero hb' (Ideal.Quotient.eq_zero_iff_mem.mpr hbp),
    fun x hx ↦ ?_⟩
  obtain ⟨a', ha'⟩ := hb'' x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  exact ⟨a, by
    simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply R (R ⧸ p) (FractionRing (R ⧸ p))]
      using ha'⟩

/-- Let `s` be a set of elements of an `R`-algebra `κ` with a common denominator `b`, and let `C` be
a faithfully flat algebra over the `R`-subalgebra generated by `s` that receives the `R`-algebra
`S`. Then a homomorphism `φ'` from `R` to a valuation domain that kills the kernel of `R → κ`, does
not kill `b`, and makes `φ' b` divide the numerators, lifts valuatively along `R → S`. -/
private theorem hasValuativeLift_of_faithfullyFlat_adjoin {S κ C : Type u} [CommRing S]
    [Algebra R S] [CommRing κ] [Algebra R κ] [CommRing C] (s : Set κ)
    [Algebra (Algebra.adjoin R s) C] [Module.FaithfullyFlat (Algebra.adjoin R s) C] (f : S →+* C)
    (hf : f.comp (algebraMap R S) =
      (algebraMap (Algebra.adjoin R s) C).comp (algebraMap R (Algebra.adjoin R s)))
    (φ' : R →+* V) (hker : RingHom.ker (algebraMap R κ) ≤ RingHom.ker φ') (b : R) (hb : φ' b ≠ 0)
    (a : κ → R) (ha : ∀ x ∈ s, algebraMap R κ (a x) = algebraMap R κ b * x)
    (hdvd : ∀ x ∈ s, φ' b ∣ φ' (a x)) : (algebraMap R S).HasValuativeLift φ' := by
  obtain ⟨θ, rfl⟩ := exists_ringHom_adjoin_comp_algebraMap_eq φ' hker s b hb a ha hdvd
  exact ((isVCover_iff_forall_hasValuativeLift _).mp (IsVCover.of_faithfullyFlat
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)) V θ).of_comp_eq f hf

/-- **The valuative lifting locus is open for the patch topology at points with finitely
generated support.** Let `S` be an `R`-algebra of finite type and `φ : R →+* V` a homomorphism
to a valuation domain with finitely generated kernel that lifts valuatively along `R → S`.
Then every homomorphism to a valuation domain whose point of `Spv R` lies in a suitable
patch neighbourhood of the point of `φ` lifts valuatively along `R → S`. -/
theorem HasValuativeLift.exists_isOpen_patchTopology {S : Type u} [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] {φ : R →+* V} (h : (algebraMap R S).HasValuativeLift φ)
    (hker : (RingHom.ker φ).FG) :
    ∃ N : Set (Spv R), IsOpen[patchTopology R] N ∧ comap φ (ofValuationRing V) ∈ N ∧
      ∀ (V' : Type u) [CommRing V'] [IsDomain V'] [ValuationRing V'] (φ' : R →+* V'),
        comap φ' (ofValuationRing V') ∈ N → (algebraMap R S).HasValuativeLift φ' := by
  classical
  obtain ⟨W, _, _, _, e, ψ, he, _, hψ⟩ := h
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let p := RingHom.ker φ
  obtain ⟨O, hO, e₀, he₀, _, hφ⟩ := exists_valuationSubring_fractionRing_quotient φ p rfl
  let κ := FractionRing (R ⧸ p)
  -- a faithfully flat model over a finitely generated subalgebra of the valuation subring
  obtain ⟨D, C, _, _, hD, hDO, hff, -, f, hf⟩ :=
    ValuationSubring.exists_subalgebra_fg_faithfullyFlat_finitePresentation (A := R) (B := S)
      O hO (e.comp e₀) (he.comp he₀) ψ (by rw [hψ, ← hφ, RingHom.comp_assoc])
  obtain ⟨s, rfl⟩ := hD
  -- a common denominator of the generators
  obtain ⟨b, hb, ha⟩ := exists_notMem_forall_exists_algebraMap_eq_mul p s
  choose! a ha using ha
  obtain ⟨G, hG⟩ := hker
  let N : Set (Spv R) := ((⋂ g ∈ G, {w | w.toValuativeRel.vle g 0}) ∩
    {w | w.toValuativeRel.vle b 0}ᶜ) ∩ ⋂ x ∈ s, {w | w.toValuativeRel.vle (a x) b}
  refine ⟨N, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · let : TopologicalSpace (Spv R) := patchTopology R
    exact ((G.finite_toSet.isOpen_biInter fun g _ ↦
      (isClopen_patchTopology_setOf_vle g 0).isOpen).inter
      (isClopen_patchTopology_setOf_vle b 0).compl.isOpen).inter
      (s.finite_toSet.isOpen_biInter fun x _ ↦ (isClopen_patchTopology_setOf_vle (a x) b).isOpen)
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq, comap_vle, vle_ofValuationRing, map_zero]
    intro g hg
    have hgp : g ∈ RingHom.ker φ := hG ▸ Ideal.subset_span hg
    rw [RingHom.mem_ker.mp hgp]
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, comap_vle, vle_ofValuationRing, map_zero,
      zero_dvd_iff]
    exact hb
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq, comap_vle, vle_ofValuationRing]
    intro x hx
    refine ⟨e₀ ⟨x, hDO x (Algebra.subset_adjoin hx)⟩, ?_⟩
    rw [← hφ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    exact congrArg e₀ (Subtype.ext (ha x hx))
  · intro V' _ _ _ φ' hφ'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hφ'
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, comap_vle, vle_ofValuationRing, map_zero,
      zero_dvd_iff, Set.mem_compl_iff] at h1 h2 h3
    refine hasValuativeLift_of_faithfullyFlat_adjoin (s : Set κ) f hf φ' (fun r hr ↦ ?_) b h2 a
      (fun x hx ↦ ha x hx) fun x hx ↦ h3 x hx
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R (R ⧸ p) κ,
      map_eq_zero_iff _ (IsFractionRing.injective (R ⧸ p) κ), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at hr
    exact Ideal.span_le.mpr (fun g hg ↦ h1 g hg) (hG.symm ▸ hr : r ∈ Ideal.span (G : Set R))

/-- **The valuative lifting locus over a Noetherian ring is open for the patch topology.** Let
`S` be an algebra of finite type over a Noetherian ring `R`. There is a patch-open subset `U` of
`Spv R` such that a homomorphism from `R` to a valuation domain lifts valuatively along `R → S` if
and only if its point lies in `U`. In particular valuative lifting only depends on the point of
the homomorphism. -/
theorem exists_isOpen_patchTopology_forall_mem_iff_hasValuativeLift [IsNoetherianRing R]
    {S : Type u} [CommRing S] [Algebra R S] [Algebra.FiniteType R S] :
    ∃ U : Set (Spv R), IsOpen[patchTopology R] U ∧
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (φ : R →+* V),
        comap φ (ofValuationRing V) ∈ U ↔ (algebraMap R S).HasValuativeLift φ := by
  refine ⟨⋃₀ {N | IsOpen[patchTopology R] N ∧
    ∀ (V' : Type u) [CommRing V'] [IsDomain V'] [ValuationRing V'] (φ' : R →+* V'),
      comap φ' (ofValuationRing V') ∈ N → (algebraMap R S).HasValuativeLift φ'},
    @isOpen_sUnion _ (patchTopology R) _ fun N hN ↦ hN.1, fun V _ _ _ φ ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · rintro ⟨N, hN, hmem⟩
    exact hN.2 V φ hmem
  · obtain ⟨N, hNo, hmem, hN⟩ :=
      h.exists_isOpen_patchTopology ((isNoetherianRing_iff_ideal_fg R).mp ‹_› _)
    exact ⟨N, ⟨hNo, hN⟩, hmem⟩

end Neighbourhood

/-! ### Descent to a stage -/

section Stage

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] {A : ι → Type u} [∀ i, CommRing (A i)]
  {t : ∀ i j, i ≤ j → A i →+* A j} [DirectedSystem A fun i j h ↦ t i j h]
  {L : Type u} [CommRing L] {φ : ∀ i, A i →+* L}
  (hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a) (hcover : ∀ x : L, ∃ i a, φ i a = x)
  (hker : ∀ i (a b : A i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b)

/-- The points of the valuation spectrum of the stage `i` that are at most one everywhere and, if
`i₀ ≤ i`, restrict along `s : R →+* A i₀` to a point outside `U`. -/
private def valuationsOutside {R : Type u} [CommRing R] (t : ∀ i j, i ≤ j → A i →+* A j) {i₀ : ι}
    (s : R →+* A i₀) (U : Set (Spv R)) (i : ι) : Set (Spv (A i)) :=
  {v | (∀ a, v.toValuativeRel.vle a 1) ∧ ∀ h : i₀ ≤ i, comap ((t i₀ i h).comp s) v ∉ U}

omit [IsDirectedOrder ι] [DirectedSystem A fun i j h ↦ t i j h] in
/-- `valuationsOutside t s U i` is closed for the patch topology if `U` is patch-open. -/
private theorem isClosed_valuationsOutside {R : Type u} [CommRing R] {i₀ : ι} (s : R →+* A i₀)
    {U : Set (Spv R)} (hU : IsOpen[patchTopology R] U) (i : ι) :
    IsClosed[patchTopology (A i)] (valuationsOutside t s U i) := by
  let : TopologicalSpace (Spv (A i)) := patchTopology (A i)
  let : TopologicalSpace (Spv R) := patchTopology R
  have hK : valuationsOutside t s U i = (⋂ a, {v | v.toValuativeRel.vle a 1}) ∩
      ⋂ (h : i₀ ≤ i), comap ((t i₀ i h).comp s) ⁻¹' Uᶜ := by
    ext v
    simp [valuationsOutside]
  rw [hK]
  exact (isClosed_iInter fun a ↦ (isClopen_patchTopology_setOf_vle a 1).isClosed).inter
    (isClosed_iInter fun h ↦ hU.isClosed_compl.preimage (continuous_patchTopology_comap _))

omit [IsDirectedOrder ι] in
/-- The transition maps respect the sets `valuationsOutside t s U i`. -/
private theorem comap_mem_valuationsOutside {R : Type u} [CommRing R] {i₀ : ι} (s : R →+* A i₀)
    (U : Set (Spv R)) (i j : ι) (h : i ≤ j) (v : Spv (A j)) (hv : v ∈ valuationsOutside t s U j) :
    comap (t i j h) v ∈ valuationsOutside t s U i := by
  refine ⟨fun a ↦ ?_, fun hi ↦ ?_⟩
  · rw [comap_vle, map_one]
    exact hv.1 _
  · have htt : (t i j h).comp (t i₀ i hi) = t i₀ j (hi.trans h) :=
      RingHom.ext fun a ↦ DirectedSystem.map_map' (f := t) hi h a
    rw [comap_comap, ← RingHom.comp_assoc, htt]
    exact hv.2 _

include hφt hcover hker in
/-- The compactness argument behind `RingHom.IsVCover.exists_stage_forall_hasValuativeLift`,
over a Noetherian ring `R` mapping to a stage of the directed system: if the restriction to `R`
of every homomorphism from the colimit to a valuation domain lifts valuatively along an
`R`-algebra `S` of finite type, then the same holds for the homomorphisms from some stage. -/
private theorem exists_stage_forall_hasValuativeLift_of_isNoetherianRing {R S : Type u}
    [CommRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (i₀ : ι) (s : R →+* A i₀)
    (hL : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (ψ : L →+* V),
      (algebraMap R S).HasValuativeLift (ψ.comp ((φ i₀).comp s))) :
    ∃ j, ∃ hj : i₀ ≤ j, ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V]
      (ψ : A j →+* V), (algebraMap R S).HasValuativeLift (ψ.comp ((t i₀ j hj).comp s)) := by
  -- the patch-open set of points whose homomorphisms lift
  obtain ⟨U, hUo, hU⟩ :=
    exists_isOpen_patchTopology_forall_mem_iff_hasValuativeLift (R := R) (S := S)
  -- the points of a stage that are at most one everywhere and restrict outside `U`
  let K : ∀ i, Set (Spv (A i)) := valuationsOutside t s U
  by_cases hKne : ∀ i, (K i).Nonempty
  · -- a point of the colimit restricting into every `K i` contradicts the hypothesis
    exfalso
    obtain ⟨v, hv⟩ := exists_forall_comap_mem_of_isClosed_patchTopology hφt hcover hker K
      (isClosed_valuationsOutside s hUo) hKne (comap_mem_valuationsOutside s U)
    have hvint : ∀ x, v.toValuativeRel.vle x 1 := by
      intro x
      obtain ⟨i, a, rfl⟩ := hcover x
      have h := (hv i).1 a
      rwa [comap_vle, map_one] at h
    obtain ⟨V, _, _, _, ψ, hψ⟩ := exists_comap_ofValuationRing_eq v hvint
    refine (hv i₀).2 le_rfl ?_
    have h := (hU V _).2 (hL V ψ)
    rw [← comap_comap, hψ] at h
    have hs : (φ i₀).comp ((t i₀ i₀ le_rfl).comp s) = (φ i₀).comp s :=
      RingHom.ext fun r ↦ hφt i₀ i₀ le_rfl (s r)
    rwa [comap_comap, hs]
  · -- a stage above one where `K` is empty works
    simp only [not_forall, Set.not_nonempty_iff_eq_empty] at hKne
    obtain ⟨i, hi⟩ := hKne
    obtain ⟨k, hik, h₀k⟩ := exists_ge_ge i i₀
    refine ⟨k, h₀k, fun V _ _ _ ψ ↦ (hU V _).1 ?_⟩
    have hnot : comap (t i k hik) (comap ψ (ofValuationRing V)) ∉ K i := by
      rw [hi]
      exact Set.notMem_empty _
    obtain ⟨h, hmem⟩ : ∃ h : i₀ ≤ i, comap ((t i₀ i h).comp s)
        (comap (t i k hik) (comap ψ (ofValuationRing V))) ∈ U := by
      by_contra hc
      exact hnot ⟨fun a ↦ by rw [comap_comap]; exact vle_one_comap_ofValuationRing _ a,
        fun h hmem ↦ hc ⟨h, hmem⟩⟩
    have htt : (t i k hik).comp (t i₀ i h) = t i₀ k h₀k :=
      RingHom.ext fun a ↦ DirectedSystem.map_map' (f := t) h hik a
    rwa [comap_comap, comap_comap, ← RingHom.comp_assoc s, htt] at hmem

include hφt hcover hker in
/-- **A finitely presented v-cover of a directed colimit descends to a stage**, lifting form.
Let `L` be the colimit of a directed system of rings `A i`, let `f : A i₀ →+* B` be of finite
presentation, and suppose that some v-cover `g : L →+* C` receives `B` compatibly with `f`,
for instance the base change of `f` to `L`. Then for every large enough `k`, the restriction to
`A i₀` of every homomorphism from `A k` to a valuation domain lifts valuatively along `f`, so
the base change of `f` to `A k` is a v-cover. -/
theorem IsVCover.exists_stage_forall_hasValuativeLift (i₀ : ι) {B : Type u} [CommRing B]
    {f : A i₀ →+* B} (hf : f.FinitePresentation) {C : Type u} [CommRing C] {g : L →+* C}
    (hg : g.IsVCover) (u : B →+* C) (hu : u.comp f = g.comp (φ i₀)) :
    ∃ j, i₀ ≤ j ∧ ∀ k (hk : i₀ ≤ k), j ≤ k →
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (ψ : A k →+* V),
        f.HasValuativeLift (ψ.comp (t i₀ k hk)) := by
  let _ : Algebra (A i₀) B := f.toAlgebra
  have : Algebra.FinitePresentation (A i₀) B := hf
  -- a model of `f` over a finitely generated, hence Noetherian, subring of `A i₀`
  obtain ⟨R, S, _, _, _, _, hR, _, _, -⟩ :=
    Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range ℤ (A i₀) B ∅
  have : IsNoetherianRing R := isNoetherianRing_of_fg hR
  obtain ⟨j, hj, H⟩ := exists_stage_forall_hasValuativeLift_of_isNoetherianRing hφt hcover hker
    (R := R) (S := S) i₀ (algebraMap R (A i₀)) fun V _ _ _ ψ ↦
      ((isVCover_iff_forall_hasValuativeLift g).mp hg V ψ).of_comp_eq
        (u.comp (algebraMap S B)) (RingHom.ext fun r ↦ by
          have h1 : algebraMap S B (algebraMap R S r) = f (algebraMap R (A i₀) r) := by
            rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R (A i₀) B]
            rfl
          simpa [h1] using congr($hu (algebraMap R (A i₀) r)))
  refine ⟨j, hj, fun k hk hjk V _ _ _ ψ ↦ ?_⟩
  refine HasValuativeLift.of_isPushout R (A i₀) S B ?_
  have h := H V (ψ.comp (t j k hjk))
  have htt : (t j k hjk).comp (t i₀ j hj) = t i₀ k hk :=
    RingHom.ext fun a ↦ DirectedSystem.map_map' (f := t) hj hjk a
  rwa [RingHom.comp_assoc, ← RingHom.comp_assoc _ (t i₀ j hj), htt, ← RingHom.comp_assoc] at h

include hφt hcover hker in
/-- **A finitely presented v-cover of a directed colimit descends to a stage.** Let `L` be the
colimit of a directed system of rings `A i` and let `B` be an `A i₀`-algebra of finite
presentation. If `L →+* L ⊗[A i₀] B` is a v-cover, then so is `A k →+* A k ⊗[A i₀] B` for every
large enough `k`. -/
theorem IsVCover.exists_stage_isVCover_tensorProduct (i₀ : ι) (B : Type u) [CommRing B]
    [Algebra (A i₀) B] [Algebra.FinitePresentation (A i₀) B]
    (h : letI := (φ i₀).toAlgebra
      (algebraMap L (L ⊗[A i₀] B)).IsVCover) :
    ∃ j, i₀ ≤ j ∧ ∀ k (hk : i₀ ≤ k), j ≤ k →
      letI := (t i₀ k hk).toAlgebra
      (algebraMap (A k) (A k ⊗[A i₀] B)).IsVCover := by
  let := (φ i₀).toAlgebra
  obtain ⟨j, hj, H⟩ := IsVCover.exists_stage_forall_hasValuativeLift hφt hcover hker i₀
    (f := algebraMap (A i₀) B) (finitePresentation_algebraMap.mpr inferInstance) h
    (Algebra.TensorProduct.includeRight (R := A i₀) (A := L) (B := B)).toRingHom
    (RingHom.ext fun x ↦ (Algebra.TensorProduct.tmul_one_eq_one_tmul x).symm)
  refine ⟨j, hj, fun k hk hjk ↦ ?_⟩
  let := (t i₀ k hk).toAlgebra
  exact (isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ ψ ↦ (H k hk hjk V ψ).tensorProduct

end Stage

section Subalgebra

/-- **A finitely presented v-cover descends to a finitely generated subalgebra.** Let `A` be an
`R`-algebra and `B` an `A`-algebra of finite presentation such that `A →+* B` is a v-cover. Then
`B` is the base change of a v-cover of finite presentation of a finitely generated
`R`-subalgebra of `A`. -/
theorem IsVCover.exists_subalgebra_fg_isVCover (R : Type*) [CommRing R] {A B : Type u}
    [CommRing A] [CommRing B] [Algebra R A] [Algebra A B] [Algebra.FinitePresentation A B]
    (h : (algebraMap A B).IsVCover) :
    ∃ (A₁ : Subalgebra R A) (B₁ : Type u) (_ : CommRing B₁) (_ : Algebra A₁ B₁),
      A₁.FG ∧ Algebra.FinitePresentation A₁ B₁ ∧ (algebraMap A₁ B₁).IsVCover ∧
        Nonempty (A ⊗[A₁] B₁ ≃ₐ[A] B) := by
  obtain ⟨A₀, B₀, _, _, _, _, hA₀, _, _, -⟩ :=
    Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range R A B ∅
  -- the directed system of the finitely generated subalgebras containing `A₀`
  let ι := {A₁ : Subalgebra R A // A₁.FG ∧ A₀ ≤ A₁}
  have : IsDirectedOrder ι := ⟨fun a b ↦
    ⟨⟨a.val ⊔ b.val, a.property.1.sup b.property.1, a.property.2.trans le_sup_left⟩,
      show a.val ≤ a.val ⊔ b.val from le_sup_left,
      show b.val ≤ a.val ⊔ b.val from le_sup_right⟩⟩
  let t : ∀ i j : ι, i ≤ j → i.val →+* j.val := fun i j hij ↦
    (Subalgebra.inclusion hij).toRingHom
  have : DirectedSystem (fun i : ι ↦ i.val) fun i j hij ↦ t i j hij :=
    ⟨fun i x ↦ rfl, fun k j i hij hjk x ↦ rfl⟩
  let i₀ : ι := ⟨A₀, hA₀, le_rfl⟩
  obtain ⟨j, hj, H⟩ := IsVCover.exists_stage_forall_hasValuativeLift (ι := ι)
    (A := fun i ↦ i.val) (t := t) (L := A) (φ := fun i ↦ i.val.val.toRingHom)
    (fun _ _ _ _ ↦ rfl)
    (fun x ↦ ⟨⟨A₀ ⊔ Algebra.adjoin R {x},
      hA₀.sup (Subalgebra.fg_def.mpr ⟨{x}, Set.finite_singleton x, rfl⟩), le_sup_left⟩,
      ⟨x, le_sup_right (α := Subalgebra R A) (Algebra.subset_adjoin rfl)⟩, rfl⟩)
    (fun i a b hab ↦ ⟨i, le_rfl, congrArg _ (Subtype.ext hab)⟩) i₀
    (f := algebraMap A₀ B₀) (finitePresentation_algebraMap.mpr inferInstance) h
    (algebraMap B₀ B) (RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply A₀ A B]
      rfl)
  let _ : Algebra A₀ j.val := (t i₀ j hj).toAlgebra
  have : IsScalarTower A₀ j.val A := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨j.val, j.val ⊗[A₀] B₀, inferInstance, inferInstance, j.property.1, inferInstance,
    (isVCover_iff_forall_hasValuativeLift _).mpr fun V _ _ _ ψ ↦
      (H j hj le_rfl V ψ).tensorProduct,
    ⟨(Algebra.TensorProduct.cancelBaseChange A₀ j.val A A B₀).trans
      (Algebra.IsPushout.equiv A₀ A B₀ B)⟩⟩

end Subalgebra

end RingHom
