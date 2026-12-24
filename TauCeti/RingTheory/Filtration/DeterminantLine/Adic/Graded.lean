/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Line
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.Filtration.AssociatedGraded
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Subquotient

/-!
# The `I`-adic graded module over `A ⧸ I` and its determinant

Let `I` be an ideal of a commutative ring `A` and `M` an `A`-module. The associated graded module
`⨁ m, I ^ m M ⧸ I ^ (m + 1) M` of the `I`-adic filtration of `M` is killed by `I`. This file regards
it as an `A ⧸ I`-module, the `I`-adic graded module `I.AdicGraded M`. An element `x ∈ I ^ m M` has a
symbol in it, its class in degree `m` (`Ideal.adicSymbol`), and the symbols span.

The symbols of the elements of a submodule `P` of `M` span a graded submodule
(`Ideal.adicSymbolSpan`), the associated graded module of `P` for the filtration by the submodules
`P ∩ I ^ m M`.

For `I` maximal and `M` of finite length with `I ^ n M = 0` for some `n`, `I.AdicGraded M` is a
vector space over `A ⧸ I` whose dimension is the length of `M`. Its determinant `I.AdicDet M` is a
line that depends only on `M`.
The determinant lines of the filtrations of `M` are compared through it in
`TauCeti.RingTheory.Filtration.DeterminantLine.Adic.Basic`.

## Implementation notes

As for the subquotients of a filtration (`Ideal.Filtration.ReducedSubquotient`), the
`A ⧸ I`-module structure is that of the base change to `A ⧸ I`.

## Main definitions

* `Ideal.AdicGraded`: the `I`-adic graded module over `A ⧸ I`.
* `Ideal.adicSymbol`: the symbol in degree `m` of an element of `I ^ m M`.
* `Ideal.adicComponent`: the component in degree `m`.
* `Ideal.adicSymbolSpan`: the span of the symbols of the elements of a submodule.
* `Ideal.adicGradedMap`, `Ideal.adicGradedCongr`: functoriality in `M`.
* `Ideal.AdicDet`, `Ideal.adicDetCongr`: the determinant line of the `I`-adic graded module, and its
  functoriality for isomorphisms.

## Main results

* `Ideal.adicSymbol_eq_zero_iff`: the symbol in degree `m` of `x` vanishes exactly when
  `x ∈ I ^ (m + 1) M`.
* `Ideal.exists_adicComponent_eq_of_mem_adicSymbolSpan`: the span of the symbols of a submodule is
  graded.

## References

* The Stacks project, Algebra, Section 10.58.
* B. Bhatt, P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), 8.8.
-/

public section

open Module TauCeti TensorProduct

/-- If `I • p ≤ q`, so that `p / q` is its own reduction modulo `I`, the class of `x ∈ p` in this
reduction vanishes exactly when `x ∈ q`. -/
theorem Submodule.one_tmul_subquotient_mk_eq_zero_iff {A : Type*} [CommRing A] {M : Type*}
    [AddCommGroup M] [Module A M] {I : Ideal A} {p q : Submodule A M} (h : I • p ≤ q) (x : p) :
    (1 : A ⧸ I) ⊗ₜ[A] (Submodule.Quotient.mk x : p.Subquotient q) = 0 ↔ (x : M) ∈ q := by
  rw [← TensorProduct.mk_apply, map_eq_zero_iff _ (mk_one_subquotient_bijective h).injective,
    Subquotient.mk_eq_zero_iff]

namespace Ideal

variable {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M]

/-- The associated graded module `⨁ m, I ^ m M ⧸ I ^ (m + 1) M` of the `I`-adic filtration of `M`,
as a module over `A ⧸ I`. -/
abbrev AdicGraded : Type _ :=
  (A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded

variable {M}

/-! ### Symbols -/

/-- The symbol in degree `m` of an element of `I ^ m M`: its class in `I ^ m M ⧸ I ^ (m + 1) M`, as
an element of the `I`-adic graded module of `M`. -/
noncomputable def adicSymbol (m : ℕ) :
    (I.stableFiltration (⊤ : Submodule A M)).N m →ₗ[A] I.AdicGraded M :=
  TensorProduct.mk A (A ⧸ I) _ 1 ∘ₗ
    Filtration.AssociatedGraded.mk (I.stableFiltration (⊤ : Submodule A M)) m

/-- The symbol of `x` is `1 ⊗ x̄`, for the class `x̄` of `x` in the associated graded module. -/
theorem adicSymbol_apply (m : ℕ) (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicSymbol m x = 1 ⊗ₜ Filtration.AssociatedGraded.mk (I.stableFiltration ⊤) m x :=
  (rfl)

variable (M) in
/-- The component in degree `m` of the `I`-adic graded module of `M`. -/
noncomputable def adicComponent (m : ℕ) :
    I.AdicGraded M →ₗ[A ⧸ I]
      (A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).GradedPiece m :=
  (DirectSum.component A ℕ _ m).baseChange (A ⧸ I)

/-- The symbol in degree `m` of `x` has component `[x]` in degree `m`. -/
@[simp]
theorem adicComponent_adicSymbol_self (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicComponent M m (I.adicSymbol m x) = 1 ⊗ₜ Submodule.Quotient.mk x := by
  simp [adicComponent, adicSymbol_apply, Filtration.AssociatedGraded.mk_apply,
    ← DirectSum.lof_eq_of A]

/-- The symbol in degree `n` of `x` has no component in the degrees `m ≠ n`. -/
theorem adicComponent_adicSymbol_of_ne {m n : ℕ} (h : n ≠ m)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N n) :
    I.adicComponent M m (I.adicSymbol n x) = 0 := by
  simp [adicComponent, adicSymbol_apply, Filtration.AssociatedGraded.mk_apply,
    ← DirectSum.lof_eq_of A, DirectSum.component.of, h]

/-- The symbol in degree `m` of `x ∈ I ^ m M` vanishes exactly when `x ∈ I ^ (m + 1) M`. -/
@[simp]
theorem adicSymbol_eq_zero_iff {m : ℕ} (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicSymbol m x = 0 ↔ (x : M) ∈ (I.stableFiltration (⊤ : Submodule A M)).N (m + 1) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Submodule.one_tmul_subquotient_mk_eq_zero_iff (Filtration.smul_le _ m) x,
      ← adicComponent_adicSymbol_self, h, map_zero]
  · rw [adicSymbol_apply, (Filtration.AssociatedGraded.mk_eq_zero_iff x).2 h, tmul_zero]

variable (M) in
/-- The `I`-adic graded module is spanned by the symbols. -/
theorem span_adicSymbol_eq_top : Submodule.span (A ⧸ I)
    (⋃ m, Set.range (I.adicSymbol (M := M) m)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v ↦ ?_
  obtain ⟨x, rfl⟩ := TensorProduct.exists_one_tmul_eq
    (M := (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded) I v
  induction x using Filtration.AssociatedGraded.induction_on with
  | zero => simp
  | mk n x => exact Submodule.subset_span (Set.mem_iUnion.2 ⟨n, x, rfl⟩)
  | add x y hx hy => rw [tmul_add]; exact add_mem hx hy

variable {I} in
/-- Two linear maps out of the `I`-adic graded module agree if they agree on symbols. -/
@[ext high]
theorem adicGraded_linearMap_ext {N : Type*} [AddCommMonoid N] [Module (A ⧸ I) N]
    {f g : I.AdicGraded M →ₗ[A ⧸ I] N}
    (h : ∀ m x, f (I.adicSymbol m x) = g (I.adicSymbol m x)) : f = g := by
  refine LinearMap.ext_on (I.span_adicSymbol_eq_top M) fun v hv ↦ ?_
  obtain ⟨m, x, rfl⟩ := Set.mem_iUnion.1 hv
  exact h m x

/-! ### The symbols of a submodule -/

/-- The span of the symbols of the elements of a submodule `P` of `M` in the `I`-adic graded module
of `M`. -/
noncomputable def adicSymbolSpan (P : Submodule A M) : Submodule (A ⧸ I) (I.AdicGraded M) :=
  Submodule.span (A ⧸ I) (⋃ m, I.adicSymbol m '' {x | (x : M) ∈ P})

section SymbolSpan

variable {I} {P Q : Submodule A M}

/-- The symbols of the elements of `P` lie in the span of the symbols of `P`. -/
theorem adicSymbol_mem_adicSymbolSpan {m : ℕ}
    {x : (I.stableFiltration (⊤ : Submodule A M)).N m} (hx : (x : M) ∈ P) :
    I.adicSymbol m x ∈ I.adicSymbolSpan P :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨m, x, hx, rfl⟩)

/-- The span of the symbols of `P` lies in `S` exactly when `S` contains the symbols of the elements
of `P`. -/
theorem adicSymbolSpan_le_iff {S : Submodule (A ⧸ I) (I.AdicGraded M)} :
    I.adicSymbolSpan P ≤ S ↔ ∀ m (x : (I.stableFiltration (⊤ : Submodule A M)).N m), (x : M) ∈ P →
      I.adicSymbol m x ∈ S := by
  simp [adicSymbolSpan, Submodule.span_le, Set.subset_def]

/-- The span of the symbols grows with the submodule. -/
@[gcongr]
theorem adicSymbolSpan_mono (h : P ≤ Q) : I.adicSymbolSpan P ≤ I.adicSymbolSpan Q :=
  adicSymbolSpan_le_iff.2 fun _ _ hx ↦ adicSymbol_mem_adicSymbolSpan (h hx)

/-- The zero submodule has no nonzero symbols. -/
@[simp]
theorem adicSymbolSpan_bot : I.adicSymbolSpan (⊥ : Submodule A M) = ⊥ :=
  eq_bot_iff.2 <| adicSymbolSpan_le_iff.2 fun m x hx ↦ by simp [(Submodule.mem_bot A).1 hx]

/-- The symbols of all elements of `M` span the `I`-adic graded module. -/
@[simp]
theorem adicSymbolSpan_top : I.adicSymbolSpan (⊤ : Submodule A M) = ⊤ := by
  simpa [adicSymbolSpan] using I.span_adicSymbol_eq_top M

/-- The span of the symbols of `P` is graded: the components of its elements are the classes of
elements of `P`. -/
theorem exists_adicComponent_eq_of_mem_adicSymbolSpan {v : I.AdicGraded M}
    (hv : v ∈ I.adicSymbolSpan P) (m : ℕ) :
    ∃ x : (I.stableFiltration (⊤ : Submodule A M)).N m, (x : M) ∈ P ∧
      I.adicComponent M m v = 1 ⊗ₜ Submodule.Quotient.mk x := by
  simp only [← adicComponent_adicSymbol_self]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.1 hv
    obtain rfl | h := eq_or_ne n m
    · exact ⟨x, hx, rfl⟩
    · exact ⟨0, P.zero_mem, by rw [adicComponent_adicSymbol_of_ne I h, map_zero, map_zero]⟩
  | zero => exact ⟨0, P.zero_mem, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, hx, hx'⟩ := hv
    obtain ⟨y, hy, hy'⟩ := hw
    exact ⟨x + y, P.add_mem hx hy, by simp only [map_add, hx', hy']⟩
  | smul r v _ hv =>
    obtain ⟨x, hx, hx'⟩ := hv
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨r • x, P.smul_mem r hx, ?_⟩
    rw [map_smul, hx', map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
      LinearMap.map_smul_of_tower]

end SymbolSpan

/-! ### Functoriality -/

variable {M' : Type*} [AddCommGroup M'] [Module A M'] {M'' : Type*} [AddCommGroup M'']
  [Module A M'']

/-- A linear map `M → M'` sends `I ^ m M` to `I ^ m M'`. -/
theorem map_mem_stableFiltration_top_N (f : M →ₗ[A] M') {m : ℕ} {x : M}
    (hx : x ∈ (I.stableFiltration (⊤ : Submodule A M)).N m) :
    f x ∈ (I.stableFiltration (⊤ : Submodule A M')).N m :=
  Submodule.smul_top_le_comap_smul_top (I ^ m) f hx

/-- The map of `I`-adic graded modules induced by a linear map `M → M'`. -/
noncomputable def adicGradedMap (f : M →ₗ[A] M') : I.AdicGraded M →ₗ[A ⧸ I] I.AdicGraded M' :=
  (DirectSum.lmap fun m ↦ Submodule.Subquotient.map f
    (fun _ ↦ I.map_mem_stableFiltration_top_N f (m := m))
    (fun _ ↦ I.map_mem_stableFiltration_top_N f (m := m + 1))).baseChange (A ⧸ I)

/-- The map of `I`-adic graded modules induced by `f` sends the symbol of `x` to that of `f x`. -/
@[simp]
theorem adicGradedMap_adicSymbol (f : M →ₗ[A] M') (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicGradedMap f (I.adicSymbol m x) =
      I.adicSymbol m ⟨f x, I.map_mem_stableFiltration_top_N f x.property⟩ := by
  simp only [adicGradedMap, adicSymbol_apply, Filtration.AssociatedGraded.mk_apply,
    LinearMap.baseChange_tmul, DirectSum.lmap_of]
  rw [Submodule.Subquotient.map_mk]

variable (M) in
/-- The identity induces the identity on `I`-adic graded modules. -/
@[simp]
theorem adicGradedMap_id : I.adicGradedMap (LinearMap.id : M →ₗ[A] M) = LinearMap.id := by
  ext m x
  simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem adicGradedMap_comp (g : M' →ₗ[A] M'') (f : M →ₗ[A] M') :
    I.adicGradedMap (g ∘ₗ f) = I.adicGradedMap g ∘ₗ I.adicGradedMap f := by
  ext m x
  simp

/-- The isomorphism of `I`-adic graded modules induced by an isomorphism `M ≃ M'`. -/
noncomputable def adicGradedCongr (e : M ≃ₗ[A] M') : I.AdicGraded M ≃ₗ[A ⧸ I] I.AdicGraded M' :=
  .ofLinearMap (I.adicGradedMap e.toLinearMap) (I.adicGradedMap e.symm.toLinearMap)
    (by rw [← adicGradedMap_comp]; simp) (by rw [← adicGradedMap_comp]; simp)

/-- As a linear map, the isomorphism of `I`-adic graded modules induced by `e` is the map induced by
`e`. -/
@[simp]
theorem toLinearMap_adicGradedCongr (e : M ≃ₗ[A] M') :
    (I.adicGradedCongr e).toLinearMap = I.adicGradedMap e.toLinearMap :=
  (rfl)

/-- The isomorphism of `I`-adic graded modules induced by `e` sends the symbol of `x` to that of
`e x`. -/
@[simp]
theorem adicGradedCongr_adicSymbol (e : M ≃ₗ[A] M') (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicGradedCongr e (I.adicSymbol m x) =
      I.adicSymbol m ⟨e x, I.map_mem_stableFiltration_top_N e.toLinearMap x.property⟩ :=
  I.adicGradedMap_adicSymbol e.toLinearMap m x

variable (M) in
/-- The identity induces the identity on `I`-adic graded modules. -/
@[simp]
theorem adicGradedCongr_refl : I.adicGradedCongr (.refl A M) = .refl (A ⧸ I) _ :=
  LinearEquiv.toLinearMap_injective (by simp)

/-- Isomorphisms of `I`-adic graded modules compose as the isomorphisms of modules inducing them. -/
@[simp]
theorem adicGradedCongr_trans (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'') :
    I.adicGradedCongr e ≪≫ₗ I.adicGradedCongr e' = I.adicGradedCongr (e ≪≫ₗ e') :=
  LinearEquiv.toLinearMap_injective (by simp [← LinearEquiv.comp_coe])

/-- The inverse of the isomorphism of `I`-adic graded modules induced by `e` is induced by
`e⁻¹`. -/
@[simp]
theorem adicGradedCongr_symm (e : M ≃ₗ[A] M') :
    (I.adicGradedCongr e).symm = I.adicGradedCongr e.symm :=
  (rfl)

/-! ### The determinant -/

variable (M) in
/-- The determinant line of the `I`-adic graded module of `M`, over `A ⧸ I`. -/
abbrev AdicDet : Type _ :=
  detLine (A ⧸ I) (I.AdicGraded M)

/-- The isomorphism of determinants of `I`-adic graded modules induced by an isomorphism
`M ≃ M'`. -/
noncomputable abbrev adicDetCongr (e : M ≃ₗ[A] M') : I.AdicDet M ≃ₗ[A ⧸ I] I.AdicDet M' :=
  (I.adicGradedCongr e).detLineCongr

variable (M) in
/-- The identity induces the identity on the determinants of `I`-adic graded modules. For the
inverse of `I.adicDetCongr e`, `simp` uses `LinearEquiv.detLineCongr_symm`. -/
@[simp]
theorem adicDetCongr_refl : I.adicDetCongr (.refl A M) = .refl (A ⧸ I) _ := by
  rw [adicDetCongr, adicGradedCongr_refl, LinearEquiv.detLineCongr_refl]

/-- The isomorphism of determinants of `I`-adic graded modules induced by a composite is the
composite of the induced isomorphisms. -/
@[simp]
theorem adicDetCongr_trans (e : M ≃ₗ[A] M') (e' : M' ≃ₗ[A] M'') :
    I.adicDetCongr (e ≪≫ₗ e') = I.adicDetCongr e ≪≫ₗ I.adicDetCongr e' := by
  rw [adicDetCongr, ← adicGradedCongr_trans, LinearEquiv.detLineCongr_trans]

end Ideal
