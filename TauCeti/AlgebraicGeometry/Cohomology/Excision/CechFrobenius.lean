/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare
public import TauCeti.Topology.Sheaves.Cech.AlgComplex

import TauCeti.Algebra.Algebra.Pi
import TauCeti.AlgebraicGeometry.Cohomology.Cech.AlgComplex
import TauCeti.AlgebraicGeometry.Morphisms.AbstractBlowupSquare.Lifting
import TauCeti.AlgebraicGeometry.Morphisms.Separated.AffineIntersection
import TauCeti.AlgebraicGeometry.Morphisms.Separated.GraphSections
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.AlgComplex.IdealExact
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Excision up to Frobenius for the Čech complex of an abstract blowup square

Consider an abstract blowup square

```text
E --e--> X
|q       |f
Z --i--> Y
```

an affine open `V₀` of `Y` on which the prime `p` vanishes, and a finite cover of `f⁻¹ V₀` by affine
opens `U j`. Let `A = Γ(Y, V₀)`, let `I` be the ideal of `Z` in `A`, and let `L` be the augmented
Čech complex `0 → A → ∏ Γ(X, U j) → ⋯`. The subcomplex `I L` need not be exact, but it is exact up
to Frobenius: every cocycle in `I L` has a `p ^ k`-th power which is the coboundary of an element of
`I L`. After perfection this becomes exactness, which says that the functions on `X` and `Y` and
their higher cohomology differ in the same way from those on `E` and `Z`. This is excision for the
cohomology of the structure sheaf, a case of [BS17, Lemma 4.6 (i)].

By `TauCeti.AlgComplex.exists_mem_d_eq_pow` it is enough to consider the valuation rings `V` over
`A` with `I V ≠ 0`. By the valuative criterion, the morphism `Spec V ⟶ Y` lifts to a morphism
`s : Spec V ⟶ X`. The opens `s⁻¹ (U j)` cover `Spec V`, and one of them contains the closed point,
so it is all of `Spec V`. Hence their augmented Čech complex has a contraction. The comparison map
from `V ⊗ L` to this complex is surjective since `f` is separated. An element of `I (V ⊗ L)` in its
kernel is nilpotent: a homomorphism from `V ⊗ L` to a field that does not kill `I` is a point of a
fibre product of `Spec V` and an open of `X` over `Y`, which lies over the complement of `Z`. There
`f` is an isomorphism, so the homomorphism factors through the comparison map.

## Main results

* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.exists_cechAlgComplex_d_eq_pow`: exactness up to
  Frobenius of the ideal of `Z` in the augmented Čech complex.

## References

* [BS17] B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent.
  Math. 209 (2017), Section 4.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.Topology TensorProduct AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare

variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y} {V₀ : Y.Opens}
  (hV₀ : IsAffineOpen V₀) {ι : Type u} (U : ι → X.Opens) (hU : ∀ j, U j ≤ f ⁻¹ᵁ V₀) {V : Type u}
  [CommRing V] [Algebra Γ(Y, V₀) V] {s : Spec (.of V) ⟶ X}

/-! ### The comparison map

In this section `V` is an algebra over `Γ(Y, V₀)`, and `s : Spec V ⟶ X` is a lift of the morphism
`Spec V ⟶ Y`. -/

section Lift

variable (hs : s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V₀) V)) ≫ hV₀.fromSpec)
include hs

/-- The morphism `Spec V ⟶ Y` lands in `V₀`. -/
private theorem top_le_preimage : ⊤ ≤ (s ≫ f) ⁻¹ᵁ V₀ := by
  rw [hs]
  exact fun x _ ↦ hV₀.range_fromSpec.subset ⟨_, rfl⟩

/-- On functions, the morphism `Spec V ⟶ Y` is the structure morphism of `V`. -/
private theorem ΓSpecIso_inv_comp_algebraMap (e : ⊤ ≤ (s ≫ f) ⁻¹ᵁ V₀) :
    (Scheme.ΓSpecIso (.of V)).inv.hom.comp (algebraMap Γ(Y, V₀) V) =
      ((s ≫ f).appLE V₀ ⊤ e).hom := by
  have h : (s ≫ f).appLE V₀ ⊤ e =
      CommRingCat.ofHom (algebraMap Γ(Y, V₀) V) ≫ (Scheme.ΓSpecIso (.of V)).inv := by
    rw [Iso.eq_comp_inv, Scheme.Hom.appLE_ΓSpecIso_hom_naturality hV₀.fromSpec _ hs
      hV₀.fromSpec_preimage_self.ge, hV₀.fromSpec_appLE_self, Iso.inv_hom_id, Category.id_comp]
  rw [h, CommRingCat.hom_comp, CommRingCat.hom_ofHom]

/-- The structure morphism of `V` is the composition of the pullbacks of functions along `f` and
`s`. -/
private theorem ΓSpecIso_inv_comp_algebraMap_eq_comp :
    (Scheme.ΓSpecIso (.of V)).inv.hom.comp (algebraMap Γ(Y, V₀) V) =
      (s.appLE (f ⁻¹ᵁ V₀) ⊤ (top_le_preimage hV₀ hs)).hom.comp (f.app V₀).hom :=
  (ΓSpecIso_inv_comp_algebraMap hV₀ hs _).trans <|
    congrArg CommRingCat.Hom.hom (s.comp_appLE f V₀ ⊤ _)

end Lift

variable (s) in
/-- The augmented Čech complex `0 → V → ∏ Γ(Spec V, s⁻¹ (U j)) → ⋯`, as a complex of
`V`-algebras. -/
private abbrev specComplex : AlgComplex V :=
  cechAlgComplex (Scheme.ΓSpecIso (.of V)).inv.hom (fun j ↦ s ⁻¹ᵁ U j) (fun _ ↦ le_top)

variable (hs : s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V₀) V)) ≫ hV₀.fromSpec)

variable (s) in
/-- The pullback of cochains along `s : Spec V ⟶ X`. -/
private abbrev pullbackSpec (n : ℕ) :
    (cechAlgComplex (f.app V₀).hom U hU).K n →+* (specComplex U s).K n :=
  s.cechPullback (f.app V₀).hom (Scheme.ΓSpecIso (.of V)).inv.hom U hU (fun _ ↦ le_top)
    (algebraMap Γ(Y, V₀) V) n

/-- The comparison map from the base change `V ⊗ L` of the augmented Čech complex `L` of `X` to the
augmented Čech complex of `Spec V`. -/
private def comparison (n : ℕ) :
    V ⊗[Γ(Y, V₀)] (cechAlgComplex (f.app V₀).hom U hU).K n →ₐ[V] (specComplex U s).K n where
  __ := Algebra.TensorProduct.liftRingHom (algebraMap V _) (pullbackSpec U hU s n) <|
    RingHom.ext fun a ↦ (s.cechPullback_algebraMap U hU _
      (ΓSpecIso_inv_comp_algebraMap_eq_comp hV₀ hs) n a).symm
  commutes' v := by simp

/-- The comparison map on pure tensors. -/
private theorem comparison_tmul (n : ℕ) (v : V) (x : (cechAlgComplex (f.app V₀).hom U hU).K n) :
    comparison hV₀ U hU hs n (v ⊗ₜ x) = algebraMap V _ v * pullbackSpec U hU s n x :=
  Algebra.TensorProduct.liftRingHom_tmul ..

/-- The comparison map commutes with the differentials. -/
private theorem comparison_d (n : ℕ)
    (x : V ⊗[Γ(Y, V₀)] (cechAlgComplex (f.app V₀).hom U hU).K n) :
    comparison hV₀ U hU hs (n + 1) (((cechAlgComplex (f.app V₀).hom U hU).baseChange V).d n x) =
      (specComplex U s).d n (comparison hV₀ U hU hs n x) := by
  induction x with
  | tmul v x =>
    rw [LinearMap.baseChange_tmul, comparison_tmul, comparison_tmul, pullbackSpec,
      s.cechPullback_d U hU _ (ΓSpecIso_inv_comp_algebraMap_eq_comp hV₀ hs), ← Algebra.smul_def,
      ← Algebra.smul_def, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- In degree `1` the comparison map is the isomorphism `V ⊗[A] A ≃ V`. -/
private theorem comparison_one_injective : Function.Injective (comparison hV₀ U hU hs 1) := by
  have h (x) : comparison hV₀ U hU hs 1 x = Algebra.TensorProduct.rid Γ(Y, V₀) V V x := by
    induction x with
    | tmul v a =>
      rw [comparison_tmul, Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm, pullbackSpec,
        s.cechPullback_one]
      -- the term of degree `1` of the Čech complex is `V` itself
      exact congrArg (_ * ·) (Algebra.algebraMap_self_apply v)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact fun x y hxy ↦ (Algebra.TensorProduct.rid Γ(Y, V₀) V V).injective (by rwa [← h, ← h])

include hV₀ in
omit [Algebra Γ(Y, V₀) V] in
/-- The functions on the inverse image in `Spec V` of an affine open `W` of `X` are generated by the
functions on `W` and those on `Spec V`. -/
private theorem closure_range_appLE_mul_eq_top [IsSeparated f] {W : X.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V₀) (e : ⊤ ≤ (s ≫ f) ⁻¹ᵁ V₀) {W' : (Spec (.of V)).Opens} (hW' : W' = s ⁻¹ᵁ W) :
    AddSubgroup.closure (Set.range fun x : Γ(X, W) × Γ(Spec (.of V), ⊤) ↦
      s.appLE W W' hW'.le x.1 * (Spec (.of V)).presheaf.map (homOfLE le_top).op x.2) = ⊤ := by
  subst hW'
  simpa only [Scheme.Hom.appLE_eq_app] using f.closure_range_app_mul_eq_top hV₀ hW hWV s e

/-- The coordinates of the comparison map. -/
private theorem equivPi_comparison_tmul (m : ℕ) (v : V) (c : CechCochain (f.app V₀).hom U hU m)
    (σ : Fin (m + 1) → ι) :
    CechCochain.equivPi _ _ _ m (comparison hV₀ U hU hs (m + 2) (v ⊗ₜ c)) σ =
      (Spec (.of V)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of V)).inv v) *
        s.appLE _ (⨅ k, s ⁻¹ᵁ U (σ k)) (s.preimage_iInf _).ge
          (CechCochain.equivPi (f.app V₀).hom U hU m c σ) := by
  rw [comparison_tmul]
  refine (congr_fun (map_mul (CechCochain.equivPi _ _ _ m) _ _) σ).trans ?_
  rw [Pi.mul_apply, pullbackSpec, Scheme.Hom.equivPi_cechPullback, CechCochain.equivPi_algebraMap]

/-- The comparison map on cochains with one nonzero coordinate. -/
private theorem comparison_tmul_single [DecidableEq ι] (m : ℕ) (σ : Fin (m + 1) → ι)
    (x : Γ(X, ⨅ k, U (σ k))) (t : Γ(Spec (.of V), ⊤)) :
    comparison hV₀ U hU hs (m + 2) ((Scheme.ΓSpecIso (.of V)).hom t ⊗ₜ
        (CechCochain.equivPi (f.app V₀).hom U hU m).symm (Pi.single σ x)) =
      (CechCochain.equivPi _ _ _ m).symm (Pi.single σ
        (s.appLE _ (⨅ k, s ⁻¹ᵁ U (σ k)) (s.preimage_iInf _).ge x *
          (Spec (.of V)).presheaf.map (homOfLE le_top).op t)) := by
  rw [RingEquiv.eq_symm_apply]
  funext τ
  rw [equivPi_comparison_tmul, RingEquiv.apply_symm_apply, Iso.hom_inv_id_apply]
  obtain rfl | h := eq_or_ne τ σ
  · rw [Pi.single_eq_same, Pi.single_eq_same, mul_comm]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero, mul_zero]

/-- The comparison map is surjective if `f` is separated and the opens `U j` are affine. -/
private theorem comparison_surjective [Finite ι] [IsSeparated f] (hUa : ∀ j, IsAffineOpen (U j))
    (n : ℕ) : Function.Surjective (comparison hV₀ U hU hs n) := by
  match n with
  | 0 => exact fun _ ↦ ⟨0, rfl⟩
  | 1 =>
    refine fun v ↦ ⟨v ⊗ₜ 1, ?_⟩
    rw [comparison_tmul, map_one, mul_one]
    -- the term of degree `1` of the Čech complex is `V` itself
    exact Algebra.algebraMap_self_apply v
  | m + 2 =>
    classical
    let S := CechCochain.equivPi (Scheme.ΓSpecIso (.of V)).inv.hom (fun j ↦ s ⁻¹ᵁ U j)
      (fun _ ↦ le_top) m
    have key (σ : Fin (m + 1) → ι) (y) :
        S.symm (Pi.single σ y) ∈ (comparison hV₀ U hU hs (m + 2)).range := by
      have hσ : IsAffineOpen (⨅ k, U (σ k)) :=
        hV₀.iInf_of_le_preimage f (fun k ↦ hUa _) fun k ↦ hU _
      have hy := (closure_range_appLE_mul_eq_top hV₀ hσ ((iInf_le _ (0 : Fin (m + 1))).trans (hU _))
        (top_le_preimage hV₀ hs) (s.preimage_iInf _).symm).ge (AddSubgroup.mem_top y)
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨⟨x, t⟩, rfl⟩ := hy
        exact ⟨_, comparison_tmul_single hV₀ U hU hs m σ x t⟩
      | zero => simp
      | add y y' _ _ hy hy' => simpa only [Pi.single_add, map_add] using add_mem hy hy'
      | neg y _ hy => simpa only [Pi.single_neg, map_neg] using neg_mem hy
    intro y
    obtain ⟨y, rfl⟩ := S.symm.surjective y
    cases nonempty_fintype ι
    rw [← Finset.univ_sum_single y, map_sum]
    exact sum_mem fun σ _ ↦ key σ _

/-- A homomorphism of rings `χ` from `V ⊗ L` to a domain sees only one coordinate of the
cochains. -/
private theorem exists_apply_one_tmul_eq [Finite ι] {m : ℕ} {κ : Type*} [CommRing κ] [IsDomain κ]
    (χ : V ⊗[Γ(Y, V₀)] CechCochain (f.app V₀).hom U hU m →+* κ) :
    ∃ (σ : Fin (m + 1) → ι) (α : Γ(X, ⨅ k, U (σ k)) →+* κ),
      ∀ c, χ (1 ⊗ₜ c) = α (CechCochain.equivPi (f.app V₀).hom U hU m c σ) := by
  obtain ⟨σ, α, hα⟩ := AlgHom.exists_eq_comp_piEvalAlgHom (R := ℤ)
    ((χ.comp Algebra.TensorProduct.includeRight.toRingHom).comp
      (CechCochain.equivPi (f.app V₀).hom U hU m).symm.toRingHom).toIntAlgHom
  exact ⟨σ, α, fun c ↦ by simpa using congr($hα (CechCochain.equivPi (f.app V₀).hom U hU m c))⟩

include hs in
/-- The uniqueness of lifts away from the centre, for the morphism `s : Spec V ⟶ X` and an affine
open `W` of `X`. -/
private theorem exists_ringHom_apply_eq
    (h : IsAbstractBlowupSquare e q f i) {W : X.Opens} (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V₀) {W' : (Spec (.of V)).Opens} (hW' : W' = s ⁻¹ᵁ W) {κ : Type u} [Field κ]
    (α : Γ(X, W) →+* κ) (β : V →+* κ)
    (hαβ : α.comp (f.appLE V₀ W hWV).hom = β.comp (algebraMap Γ(Y, V₀) V)) {z : Γ(Y, V₀)}
    (hz : i.app V₀ z = 0) (hzα : α (f.appLE V₀ W hWV z) ≠ 0) :
    ∃ γ : Γ(Spec (.of V), W') →+* κ, (∀ x, γ (s.appLE W W' hW'.le x) = α x) ∧
      ∀ v, γ ((Spec (.of V)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (.of V)).inv v)) = β v := by
  subst hW'
  have hβ : (β.comp (Scheme.ΓSpecIso (.of V)).hom.hom).comp (Scheme.ΓSpecIso (.of V)).inv.hom = β :=
    RingHom.ext fun v ↦ congrArg β (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of V)) v)
  obtain ⟨γ, hγα, hγβ⟩ := h.exists_ringHom_comp_eq hV₀ hW hWV s (top_le_preimage hV₀ hs) α
    (β.comp (Scheme.ΓSpecIso (.of V)).hom.hom)
    (by rw [hαβ, ← ΓSpecIso_inv_comp_algebraMap hV₀ hs, ← RingHom.comp_assoc, hβ]) hz (.mk0 _ hzα)
  refine ⟨γ, fun x ↦ ?_, fun v ↦ congr($hγβ _).trans congr($hβ v)⟩
  rw [Scheme.Hom.appLE_eq_app]
  exact congr($hγα x)

/-- In an abstract blowup square, a homomorphism of rings from `V ⊗ L` to a field which does not
kill the ideal of `Z` factors through the comparison map, so it kills the kernel of this map. -/
private theorem map_eq_zero_of_comparison_eq_zero [Finite ι]
    (h : IsAbstractBlowupSquare e q f i) (hUa : ∀ j, IsAffineOpen (U j)) {m : ℕ}
    {κ : Type u} [Field κ]
    (χ : V ⊗[Γ(Y, V₀)] CechCochain (f.app V₀).hom U hU m →+* κ) {z : Γ(Y, V₀)}
    (hz : i.app V₀ z = 0) (hχ : χ (algebraMap _ _ z) ≠ 0)
    {x : V ⊗[Γ(Y, V₀)] CechCochain (f.app V₀).hom U hU m}
    (hx : comparison hV₀ U hU hs (m + 2) x = 0) : χ x = 0 := by
  have := h.isProper
  obtain ⟨σ, α, hα⟩ := exists_apply_one_tmul_eq U hU χ
  have hσ : IsAffineOpen (⨅ k, U (σ k)) :=
    hV₀.iInf_of_le_preimage f (fun k ↦ hUa _) fun k ↦ hU _
  have hσV : ⨅ k, U (σ k) ≤ f ⁻¹ᵁ V₀ := (iInf_le _ (0 : Fin (m + 1))).trans (hU _)
  have hαz (a : Γ(Y, V₀)) : χ (algebraMap _ _ a) = α (f.appLE V₀ _ hσV a) := by
    rw [Algebra.TensorProduct.algebraMap_apply', hα, CechCochain.equivPi_algebraMap,
      Scheme.Hom.appLE, CommRingCat.comp_apply]
  -- so `χ` comes from a homomorphism on the functions on the open `s ⁻¹ᵁ ⨅ k, U (σ k)` of `Spec V`
  obtain ⟨γ, hγα, hγβ⟩ := exists_ringHom_apply_eq hV₀ hs h hσ hσV (s.preimage_iInf _).symm α
    (χ.comp (algebraMap V _)) (RingHom.ext fun a ↦ (hαz a).symm.trans <|
      congrArg χ (IsScalarTower.algebraMap_apply Γ(Y, V₀) V _ a)) hz (by rwa [← hαz])
  have key (x) :
      χ x = γ (CechCochain.equivPi _ _ _ m (comparison hV₀ U hU hs (m + 2) x) σ) := by
    induction x with
    | tmul v c =>
      rw [equivPi_comparison_tmul, map_mul, hγα, hγβ, ← hα, RingHom.comp_apply, ← map_mul,
        Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, Algebra.algebraMap_self_apply]
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  rw [key, hx, map_zero, Pi.zero_apply, map_zero]

/-- In an abstract blowup square, an element of `I (V ⊗ L)` in the kernel of the comparison map is
nilpotent, where `I` is the ideal of `Z`. -/
private theorem isNilpotent_of_comparison_eq_zero [Finite ι]
    (h : IsAbstractBlowupSquare e q f i) (hUa : ∀ j, IsAffineOpen (U j)) (n : ℕ)
    {x : V ⊗[Γ(Y, V₀)] (cechAlgComplex (f.app V₀).hom U hU).K n}
    (hx : x ∈ (RingHom.ker (i.app V₀).hom).map (algebraMap Γ(Y, V₀) _))
    (hx₀ : comparison hV₀ U hU hs n x = 0) : IsNilpotent x := by
  match n with
  | 0 => exact ⟨1, Subsingleton.elim (α := V ⊗[Γ(Y, V₀)] PUnit) _ _⟩
  | 1 =>
    rw [comparison_one_injective hV₀ U hU hs (hx₀.trans (map_zero _).symm)]
    exact .zero
  | m + 2 =>
    refine nilpotent_iff_mem_prime.mpr fun P hP ↦ ?_
    rw [← Ideal.algebraMap_residueField_eq_zero]
    let χ := algebraMap (V ⊗[Γ(Y, V₀)] CechCochain (f.app V₀).hom U hU m) P.ResidueField
    by_cases hI : ∀ z ∈ RingHom.ker (i.app V₀).hom, χ (algebraMap _ _ z) = 0
    · exact (Ideal.map_le_iff_le_comap (K := RingHom.ker χ)).mpr hI hx
    · push Not at hI
      obtain ⟨z, hz, hχ⟩ := hI
      exact map_eq_zero_of_comparison_eq_zero hV₀ U hU hs h hUa χ hz hχ hx₀

/-- If a function `z` on `V₀` vanishes on `Z` and does not vanish in the domain `V`, then the
generic point of `Spec V` is not mapped into `Z`. -/
private theorem apply_bot_notMem_range (i : Z ⟶ Y) [IsDomain V] {z : Γ(Y, V₀)}
    (hz : i.app V₀ z = 0) (hzV : algebraMap Γ(Y, V₀) V z ≠ 0) :
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V₀) V)) ≫ hV₀.fromSpec) (⊥ : PrimeSpectrum V) ∉
      Set.range i := by
  rintro ⟨w, hw⟩
  have hb : (⊥ : PrimeSpectrum V) ∈
      Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V₀) V)) ⁻¹ᵁ hV₀.fromSpec ⁻¹ᵁ Y.basicOpen z := by
    rwa [hV₀.fromSpec_preimage_basicOpen]
  have hw' : w ∈ i ⁻¹ᵁ Y.basicOpen z := by
    rw [Scheme.Hom.mem_preimage, hw]
    exact hb
  rwa [Scheme.preimage_basicOpen, hz, Scheme.basicOpen_zero] at hw'

/-! ### Exactness up to Frobenius -/

variable {U}

/-- **Excision up to Frobenius for the Čech complex.** Consider an abstract blowup square, an affine
open `V₀` of `Y` on which the prime `p` vanishes, and a finite cover of `f ⁻¹ᵁ V₀` by affine opens
`U j`. Let `I` be the ideal of functions on `V₀` which vanish on `Z`, and let `L` be the augmented
Čech complex `0 → Γ(Y, V₀) → ∏ Γ(X, U j) → ⋯`. Then for every cocycle `x` of positive degree in
`I L` some power `x ^ p ^ k` is the coboundary of an element of `I L`. -/
theorem exists_cechAlgComplex_d_eq_pow (h : IsAbstractBlowupSquare e q f i) {p : ℕ}
    [Fact p.Prime] (hV₀ : IsAffineOpen V₀) (hp : (p : Γ(Y, V₀)) = 0) [Finite ι]
    (hUa : ∀ j, IsAffineOpen (U j)) (hU : ∀ j, U j ≤ f ⁻¹ᵁ V₀) (hUt : ⨆ j, U j = f ⁻¹ᵁ V₀) {n : ℕ}
    {x : (cechAlgComplex (f.app V₀).hom U hU).K (n + 1)}
    (hx : x ∈ (RingHom.ker (i.app V₀).hom).map (algebraMap Γ(Y, V₀) _))
    (hdx : (cechAlgComplex (f.app V₀).hom U hU).d (n + 1) x = 0) :
    ∃ (k : ℕ) (y : (cechAlgComplex (f.app V₀).hom U hU).K n),
      y ∈ (RingHom.ker (i.app V₀).hom).map (algebraMap Γ(Y, V₀) _) ∧
        (cechAlgComplex (f.app V₀).hom U hU).d n y = x ^ p ^ k := by
  have := h.isProper
  refine AlgComplex.exists_mem_d_eq_pow hp (inferInstanceAs (Subsingleton PUnit))
    (fun V _ _ _ _ hI ↦ ?_) hx hdx
  obtain ⟨z, hz, hzV⟩ : ∃ z ∈ RingHom.ker (i.app V₀).hom, algebraMap Γ(Y, V₀) V z ≠ 0 := by
    contrapose! hI
    exact (Ideal.map_eq_bot_iff_le_ker _).mpr hI
  obtain ⟨s, hs⟩ := h.exists_lift_of_valuationRing (V := V)
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V₀) V)) ≫ hV₀.fromSpec)
    (apply_bot_notMem_range hV₀ i hz hzV)
  obtain ⟨j, hj⟩ : ∃ j, s (IsLocalRing.closedPoint V) ∈ U j := by
    rw [← TopologicalSpace.Opens.mem_iSup, hUt]
    exact top_le_preimage hV₀ hs (Set.mem_univ _)
  obtain ⟨c, hc⟩ := exists_contraction_cechAlgComplex (Scheme.ΓSpecIso (.of V)).inv.hom
    (fun j ↦ s ⁻¹ᵁ U j) (fun _ ↦ le_top) (ConcreteCategory.bijective_of_isIso _)
    ((IsLocalRing.closed_point_mem_iff (U := s ⁻¹ᵁ U j)).mp hj).ge
  exact ⟨specComplex U s, comparison hV₀ U hU hs, c, comparison_d hV₀ U hU hs,
    comparison_surjective hV₀ U hU hs hUa, hc,
    fun n x hx hx₀ ↦ isNilpotent_of_comparison_eq_zero hV₀ U hU hs h hUa n hx hx₀⟩

end TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare
