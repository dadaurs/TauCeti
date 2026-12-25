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
# The adic graded module over the residue ring, and its determinant
-/

public section

open Module TauCeti TensorProduct

/-- If `I • p ≤ q`, the class of `x ∈ p` in the reduction of `p / q` modulo `I`, which is `p / q`
itself, vanishes exactly when `x ∈ q`. -/
@[simp]
theorem Submodule.one_tmul_subquotient_mk_eq_zero_iff {A : Type*} [CommRing A] {M : Type*}
    [AddCommGroup M] [Module A M] {I : Ideal A} {p q : Submodule A M} (h : I • p ≤ q) (x : p) :
    (1 : A ⧸ I) ⊗ₜ[A] (Submodule.Quotient.mk x : p.Subquotient q) = 0 ↔ (x : M) ∈ q := by
  have h₁ := map_eq_zero_iff (TensorProduct.mk A (A ⧸ I) (p.Subquotient q) 1)
    (mk_one_subquotient_bijective h).injective (x := Submodule.Quotient.mk x)
  rw [TensorProduct.mk_apply] at h₁
  rw [h₁, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

namespace Ideal

variable {A : Type*} [CommRing A] (I : Ideal A) (M : Type*) [AddCommGroup M] [Module A M]
  {M' : Type*} [AddCommGroup M'] [Module A M'] {M'' : Type*} [AddCommGroup M''] [Module A M'']

/-- The associated graded module `⨁ m, I ^ m M ⧸ I ^ (m + 1) M` of the `I`-adic filtration of `M`,
as a module over `A ⧸ I`. -/
abbrev AdicGraded : Type _ :=
  (A ⧸ I) ⊗[A] (I.stableFiltration (⊤ : Submodule A M)).AssociatedGraded

/-- The determinant line of the `I`-adic graded module of `M`, over `A ⧸ I`. -/
abbrev AdicDet : Type _ :=
  detLine (A ⧸ I) (I.AdicGraded M)

variable {M}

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
  · rw [← Submodule.one_tmul_subquotient_mk_eq_zero_iff (Filtration.smul_le _ m) x, ← adicComponent_adicSymbol_self, h, map_zero]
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

/-! ### Functoriality -/

/-- A linear map `M → M'` sends `I ^ m M` to `I ^ m M'`. -/
theorem map_mem_stableFiltration_top_N (f : M →ₗ[A] M') {m : ℕ} {x : M}
    (hx : x ∈ (I.stableFiltration (⊤ : Submodule A M)).N m) :
    f x ∈ (I.stableFiltration (⊤ : Submodule A M')).N m := by
  rw [stableFiltration_N] at hx ⊢
  have := Submodule.mem_map_of_mem (f := f) hx
  rw [Submodule.map_smul''] at this
  exact Submodule.smul_mono le_rfl le_top this

/-- The map of `I`-adic graded modules induced by a linear map `M → M'`. -/
noncomputable def adicGradedMap (f : M →ₗ[A] M') : I.AdicGraded M →ₗ[A ⧸ I] I.AdicGraded M' :=
  (DirectSum.lmap fun m ↦ Submodule.mapQ _ _
    (f.restrict fun _ ↦ I.map_mem_stableFiltration_top_N f (m := m))
    fun _ ↦ I.map_mem_stableFiltration_top_N f (m := m + 1)).baseChange (A ⧸ I)

/-- The map of `I`-adic graded modules induced by `f` sends the symbol of `x` to that of `f x`. -/
@[simp]
theorem adicGradedMap_adicSymbol (f : M →ₗ[A] M') (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicGradedMap f (I.adicSymbol m x) =
      I.adicSymbol m ⟨f x, I.map_mem_stableFiltration_top_N f x.property⟩ := by
  simp [adicGradedMap, adicSymbol_apply, Filtration.AssociatedGraded.mk_apply]
  trace_state
  rfl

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

/-- The isomorphism of `I`-adic graded modules induced by `e` sends the symbol of `x` to that of
`e x`. -/
@[simp]
theorem adicGradedCongr_adicSymbol (e : M ≃ₗ[A] M') (m : ℕ)
    (x : (I.stableFiltration (⊤ : Submodule A M)).N m) :
    I.adicGradedCongr e (I.adicSymbol m x) =
      I.adicSymbol m ⟨e x, I.map_mem_stableFiltration_top_N e.toLinearMap x.property⟩ :=
  I.adicGradedMap_adicSymbol e.toLinearMap m x

/-- The isomorphism of determinants of `I`-adic graded modules induced by an isomorphism
`M ≃ M'`. -/
noncomputable abbrev adicDetCongr (e : M ≃ₗ[A] M') : I.AdicDet M ≃ₗ[A ⧸ I] I.AdicDet M' :=
  (I.adicGradedCongr e).detLineCongr

end Ideal
