/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.CategoryTheory.Monoidal.TensorPow.Mul
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Tensor powers of modules on functors of perfect rings

Modules on a functor `F` of perfect rings form a monoidal category, in which the value of `M ⊗ N` at
a point `x ∈ F(A)` is `M_x ⊗[A] N_x`. An element `a` of the value `M_x` has powers
`a ^ m = a ⊗ ⋯ ⊗ a` in the value of the tensor power `M^{⊗m}` at `x`, and a section of `M` has
powers in the sections of `M^{⊗m}`. They are compatible with the transition maps, with morphisms,
with pullback along maps of functors and with `(M^{⊗m})^{⊗k} ≅ M^{⊗(m * k)}`.

Pullback is strong monoidal, and its comparison maps are the identity on values. Tensor products and
tensor powers of vector bundles are vector bundles. Over a field, powers and tensor products of
nonzero elements are nonzero.

These are the operations on sections of powers of a line bundle by which a functor is embedded in a
projective space, without a scheme that represents it.

## Main declarations

* `TauCeti.PointModule.pow`, `TauCeti.PointModule.sectionPow`: powers of elements and of sections.
* `TauCeti.PointModule.restrict_pow`, `TauCeti.PointModule.appAt_tensorPowMap_pow`,
  `TauCeti.PointModule.appAt_tensorPowMulIso_hom_pow`: compatibility of powers with transition maps,
  morphisms and iterated powers.
* `TauCeti.PointModule.tensorSection`: the tensor product of two sections.
* `TauCeti.PointModule.pullbackMonoidal`, `TauCeti.PointModule.pullbackTensorPowIso`: pullback is
  monoidal, and commutes with tensor powers.
  `TauCeti.PointModule.appAt_pullbackTensorPowIso_hom_pow` is the compatibility with powers of
  elements, and `TauCeti.PointModule.pullbackTensorPowMulIso` describes the tensor powers of the
  pullback of `M^{⊗m}`.
* `TauCeti.PointModule.IsVectorBundle.tensorObj`, `TauCeti.PointModule.IsVectorBundle.tensorPow`:
  tensor products and powers of vector bundles.
* `TauCeti.PointModule.IsVectorBundle.exists_generator`, `TauCeti.PointModule.pow_ne_zero`,
  `TauCeti.PointModule.smul_tmul_injective`: values over a field.
* `TauCeti.PointModule.eval_mapSection_sectionPow_ne_zero`,
  `TauCeti.PointModule.eval_mapSection_sectionPow_eq_zero_iff`: a section and its positive powers
  have the same zeros over fields.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 8.
-/

public section

open CategoryTheory MonoidalCategory Opposite TensorProduct

universe u

namespace TauCeti

namespace PointModule

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {A B : PerfAlg.{u} p}

/-! ### Tensor products -/

/-- The transition maps of the unit module are the ring homomorphisms. -/
theorem restrict_unit (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y) (r : A.obj) :
    (𝟙_ (PointModule F)).restrict f h r = f.hom.hom r := by
  rw [restrict_eq_map]
  rfl

/-- The transition maps of a tensor product are the tensor products of the transition maps. The
values of the transition maps are read as elements of the `B`-modules `M_y` and `N_y`. -/
theorem restrict_tmul (M N : PointModule F) (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) (a : M.value x) (b : N.value x) :
    (M ⊗ N : PointModule F).restrict f h (a ⊗ₜ[A.obj] b : M.value x ⊗[A.obj] N.value x) =
      ((show M.value y from M.restrict f h a) ⊗ₜ[B.obj] (show N.value y from N.restrict f h b) :
        M.value y ⊗[B.obj] N.value y) := by
  simp only [restrict_eq_map]
  exact PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul _ a b

/-! ### Powers of elements -/

/-- The power `a ⊗ ⋯ ⊗ a` of an element of the value at a point. It is `1` for `m = 0`. -/
noncomputable def pow {M : PointModule F} {x : F.obj A} (a : M.value x) :
    ∀ m : ℕ, (tensorPow M m : PointModule F).value x
  | 0 => (1 : A.obj)
  | m + 1 => (a ⊗ₜ[A.obj] pow a m : M.value x ⊗[A.obj] (tensorPow M m : PointModule F).value x)

variable {M N : PointModule F} {x : F.obj A}

/-- The power with exponent `0` is the unit of the unit module. -/
protected theorem pow_zero (a : M.value x) : pow a 0 = (1 : A.obj) :=
  (rfl)

/-- The power with exponent `m + 1` is `a ⊗ a ^ m`. -/
protected theorem pow_succ (a : M.value x) (m : ℕ) :
    pow a (m + 1) =
      (a ⊗ₜ[A.obj] pow a m : M.value x ⊗[A.obj] (tensorPow M m : PointModule F).value x) :=
  (rfl)

/-- Powers are homogeneous: `(r • a) ^ m = r ^ m • a ^ m`. -/
protected theorem smul_pow (r : A.obj) (a : M.value x) (m : ℕ) :
    pow (r • a) m = r ^ m • pow a m := by
  induction m with
  | zero => exact ((congrArg (· • pow a 0) (pow_zero r)).trans (one_smul _ _)).symm
  | succ m ih =>
    rw [PointModule.pow_succ, ih, PointModule.pow_succ, pow_succ']
    exact TensorProduct.smul_tmul_smul r (r ^ m) a (pow a m)

/-- Positive powers of zero vanish. -/
protected theorem zero_pow {m : ℕ} (hm : m ≠ 0) : pow (0 : M.value x) m = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  exact zero_tmul _ _

/-- Morphisms are compatible with powers. -/
@[simp]
theorem appAt_tensorPowMap_pow (φ : M ⟶ N) (a : M.value x) (m : ℕ) :
    appAt (tensorPowMap φ m) x (pow a m) = pow (appAt φ x a) m := by
  induction m with
  | zero =>
    rw [tensorPowMap_zero]
    rfl
  | succ m ih =>
    rw [tensorPowMap_succ]
    exact congrArg (fun b ↦ (appAt φ x a ⊗ₜ[A.obj] b :
      N.value x ⊗[A.obj] (tensorPow N m : PointModule F).value x)) ih

/-- The transition maps are compatible with powers. -/
theorem restrict_pow (M : PointModule F) (f : A ⟶ B) {y : F.obj B} (h : F.map f x = y)
    (a : M.value x) (m : ℕ) :
    (tensorPow M m : PointModule F).restrict f h (pow a m) =
      pow (M := M) (x := y) (M.restrict f h a) m := by
  induction m with
  | zero => exact (restrict_unit f h 1).trans (map_one f.hom.hom)
  | succ m ih =>
    -- As in `restrict_tmul`, the values of the transition maps are read as elements of `B`-modules.
    exact (restrict_tmul M _ f h a (pow a m)).trans (congrArg (fun b ↦
      (show M.value y from M.restrict f h a) ⊗ₜ[B.obj]
        (show (tensorPow M m : PointModule F).value y from b)) ih)

/-- The power of a section. -/
noncomputable def sectionPow (s : M.sections) (m : ℕ) : (tensorPow M m : PointModule F).sections :=
  mkSection (fun _ x ↦ pow (eval s x) m) fun _ _ _ _ _ _ ↦ by rw [restrict_pow, restrict_eval]

/-- The value of the power of a section is the power of its value. -/
@[simp]
theorem eval_sectionPow (s : M.sections) (m : ℕ) (x : F.obj A) :
    eval (sectionPow s m) x = pow (eval s x) m :=
  eval_mkSection _ _ x

/-- The tensor product `s ⊗ t` of two sections, with value `s(x) ⊗ t(x)` at `x`. -/
noncomputable def tensorSection (s : M.sections) (t : N.sections) :
    (M ⊗ N : PointModule F).sections :=
  mkSection (fun A x ↦ (eval s x ⊗ₜ[A.obj] eval t x : M.value x ⊗[A.obj] N.value x))
    fun _ _ f _ _ h ↦ by rw [restrict_tmul, restrict_eval, restrict_eval]

/-- The value of a tensor product of sections is the tensor product of the values. -/
@[simp]
theorem eval_tensorSection (s : M.sections) (t : N.sections) (x : F.obj A) :
    eval (tensorSection s t) x =
      (eval s x ⊗ₜ[A.obj] eval t x : M.value x ⊗[A.obj] N.value x) :=
  eval_mkSection _ _ x

/-! ### Iterated powers -/

/-- Under `M^{⊗ m} ⊗ M^{⊗ n} ≅ M^{⊗ (n + m)}`, `a ^ m ⊗ a ^ n` corresponds to `a ^ (n + m)`. -/
theorem appAt_tensorPowAddIso_hom_pow_tmul_pow (a : M.value x) (m n : ℕ) :
    appAt (tensorPowAddIso M m n).hom x (pow a m ⊗ₜ[A.obj] pow a n :
      (tensorPow M m : PointModule F).value x ⊗[A.obj] (tensorPow M n : PointModule F).value x) =
      pow a (n + m) := by
  induction m with
  | zero =>
    rw [tensorPowAddIso_zero]
    exact one_smul A.obj (pow a n)
  | succ m ih =>
    rw [tensorPowAddIso_succ_hom]
    exact congrArg (fun b ↦ (a ⊗ₜ[A.obj] b :
      M.value x ⊗[A.obj] (tensorPow M (n + m) : PointModule F).value x)) ih

/-- Transport along an equality of exponents is compatible with powers. -/
theorem appAt_eqToHom_pow (a : M.value x) {m n : ℕ} (h : m = n) :
    appAt (eqToHom (congrArg (tensorPow M) h)) x (pow a m) = pow a n := by
  subst h
  rfl

/-- Under `(M^{⊗ m})^{⊗ k} ≅ M^{⊗ (m * k)}`, `(a ^ m) ^ k` corresponds to `a ^ (m * k)`. -/
@[simp]
theorem appAt_tensorPowMulIso_hom_pow (M : PointModule F) (m k : ℕ) (x : F.obj A) (a : M.value x) :
    appAt (tensorPowMulIso M m k).hom x (pow (pow a m) k) = pow a (m * k) := by
  induction k with
  | zero =>
    rw [tensorPowMulIso_zero]
    rfl
  | succ k ih =>
    rw [tensorPowMulIso_succ_hom, ← appAt_eqToHom_pow a (Nat.mul_succ m k).symm,
      ← appAt_tensorPowAddIso_hom_pow_tmul_pow a m (m * k), ← ih]
    rfl

/-! ### Pullback -/

/-- Pullback of modules along a map of functors is lax monoidal. The comparison maps are the
identity on values. -/
noncomputable instance pullbackLaxMonoidal (η : F ⟶ G) : (pullback η).LaxMonoidal :=
  TauCeti.PresheafOfModules.pushforwardLaxMonoidal (NatTrans.mapElements η).op (R := pointRing G)
    (𝟙 (pointRing F))

/-- On values, the unit comparison of the pullback is the identity. -/
theorem appAt_pullback_ε (η : F ⟶ G) (x : F.obj A) (r : A.obj) :
    appAt (Functor.LaxMonoidal.ε (pullback η)) x r = r :=
  TauCeti.PresheafOfModules.pushforward_ε_app_apply (NatTrans.mapElements η).op (R := pointRing G)
    (𝟙 (pointRing F)) (op (op (F.elementsMk A x))) r

/-- On values, the tensor comparison of the pullback is the identity. -/
theorem appAt_pullback_μ_tmul (η : F ⟶ G) (M N : PointModule G) (x : F.obj A)
    (a : M.value (η.app A x)) (b : N.value (η.app A x)) :
    appAt (Functor.LaxMonoidal.μ (pullback η) M N) x
        (a ⊗ₜ[A.obj] b : ((pullback η).obj M).value x ⊗[A.obj] ((pullback η).obj N).value x) =
      (a ⊗ₜ[A.obj] b : M.value (η.app A x) ⊗[A.obj] N.value (η.app A x)) :=
  TauCeti.PresheafOfModules.pushforward_μ_app_tmul (NatTrans.mapElements η).op (R := pointRing G)
    (𝟙 (pointRing F)) M N (op (op (F.elementsMk A x))) a b

/-- The unit comparison of the pullback is an isomorphism. -/
instance isIso_pullback_ε (η : F ⟶ G) : IsIso (Functor.LaxMonoidal.ε (pullback η)) := by
  have (X : (F.Elementsᵒᵖ)ᵒᵖ) : IsIso ((Functor.LaxMonoidal.ε (pullback η)).app X) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ((funext (appAt_pullback_ε η X.unop.unop.val) :
        ⇑(ConcreteCategory.hom ((Functor.LaxMonoidal.ε (pullback η)).app X)) = id) ▸
          Function.bijective_id)
  exact (PresheafOfModules.isoMk (fun X ↦ asIso ((Functor.LaxMonoidal.ε (pullback η)).app X))
    fun _ _ f ↦ (Functor.LaxMonoidal.ε (pullback η)).naturality f).isIso_hom

/-- The tensor comparison of the pullback is an isomorphism. -/
instance isIso_pullback_μ (η : F ⟶ G) (M N : PointModule G) :
    IsIso (Functor.LaxMonoidal.μ (pullback η) M N) :=
  TauCeti.PresheafOfModules.isIso_pushforward_μ_of_surjective (NatTrans.mapElements η).op
    (R := pointRing G) (𝟙 (pointRing F)) (fun _ ↦ Function.surjective_id) M N

/-- Pullback of modules along a map of functors is strong monoidal. -/
noncomputable instance pullbackMonoidal (η : F ⟶ G) : (pullback η).Monoidal :=
  .ofLaxMonoidal _

/-- On values, the inverse of the tensor comparison of the pullback is the identity. -/
theorem appAt_pullback_δ_tmul (η : F ⟶ G) (M N : PointModule G) (x : F.obj A)
    (a : M.value (η.app A x)) (b : N.value (η.app A x)) :
    appAt (Functor.OplaxMonoidal.δ (pullback η) M N) x
        (a ⊗ₜ[A.obj] b : M.value (η.app A x) ⊗[A.obj] N.value (η.app A x)) =
      (a ⊗ₜ[A.obj] b : ((pullback η).obj M).value x ⊗[A.obj] ((pullback η).obj N).value x) := by
  have h := congr(appAt $(Functor.Monoidal.μ_δ (pullback η) M N) x
    (a ⊗ₜ[A.obj] b : ((pullback η).obj M).value x ⊗[A.obj] ((pullback η).obj N).value x))
  exact (congrArg (appAt (Functor.OplaxMonoidal.δ (pullback η) M N) x)
    (appAt_pullback_μ_tmul η M N x a b)).symm.trans h

/-- On values, the inverse of the unit comparison of the pullback is the identity. -/
theorem appAt_pullback_η (η : F ⟶ G) (x : F.obj A) (r : A.obj) :
    appAt (Functor.OplaxMonoidal.η (pullback η)) x r = r :=
  (congrArg (appAt (Functor.OplaxMonoidal.η (pullback η)) x) (appAt_pullback_ε η x r)).symm.trans
    congr(appAt $(Functor.Monoidal.ε_η (pullback η)) x r)

/-- Pullback commutes with tensor powers. -/
noncomputable abbrev pullbackTensorPowIso (η : F ⟶ G) (M : PointModule G) (m : ℕ) :
    (pullback η).obj (tensorPow M m) ≅ tensorPow ((pullback η).obj M) m :=
  (pullback η).mapTensorPowIso M m

/-- The comparison of pullback with tensor powers preserves powers of elements. -/
@[simp]
theorem appAt_pullbackTensorPowIso_hom_pow (η : F ⟶ G) (M : PointModule G) (m : ℕ) (x : F.obj A)
    (a : M.value (η.app A x)) :
    appAt (pullbackTensorPowIso η M m).hom x (pow (M := M) (x := η.app A x) a m) =
      pow (M := (pullback η).obj M) (x := x) a m := by
  induction m with
  | zero =>
    rw [pullbackTensorPowIso, Functor.mapTensorPowIso_zero]
    exact appAt_pullback_η η x 1
  | succ m ih =>
    rw [pullbackTensorPowIso, Functor.mapTensorPowIso_succ_hom]
    refine (congrArg (appAt ((pullback η).obj M ◁ ((pullback η).mapTensorPowIso M m).hom) x)
      (appAt_pullback_δ_tmul η M _ x a (pow a m))).trans ?_
    exact congrArg (fun b ↦ (a ⊗ₜ[A.obj] b : ((pullback η).obj M).value x ⊗[A.obj]
      (tensorPow ((pullback η).obj M) m : PointModule F).value x)) ih

/-- The `k`-th tensor power of the pullback of `M^{⊗m}` is the pullback of `M^{⊗(m * k)}`. -/
noncomputable abbrev pullbackTensorPowMulIso (η : F ⟶ G) (M : PointModule G) (m k : ℕ) :
    tensorPow ((pullback η).obj (tensorPow M m)) k ≅ (pullback η).obj (tensorPow M (m * k)) :=
  (pullbackTensorPowIso η (tensorPow M m) k).symm ≪≫ (pullback η).mapIso (tensorPowMulIso M m k)

/-! ### Tensor products of vector bundles -/

/-- The unit module is Cartesian. -/
theorem isCartesian_unit : (𝟙_ (PointModule F)).IsCartesian := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let := f.hom.hom.toAlgebra
  let : Module A.obj ((𝟙_ (PointModule F)).value y) := inferInstanceAs (Module A.obj B.obj)
  have : IsScalarTower A.obj B.obj ((𝟙_ (PointModule F)).value y) :=
    inferInstanceAs (IsScalarTower A.obj B.obj B.obj)
  let l : (𝟙_ (PointModule F)).value x →ₗ[A.obj] (𝟙_ (PointModule F)).value y :=
    Algebra.linearMap A.obj B.obj
  exact (isIso_homEquiv_symm_restrict_iff (𝟙_ (PointModule F)) f h rfl (l := l)
    fun r ↦ (restrict_unit f h r).symm).mpr (IsBaseChange.linearMap A.obj B.obj)

/-- The tensor product of Cartesian modules is Cartesian. -/
theorem IsCartesian.tensorObj (hM : M.IsCartesian) (hN : N.IsCartesian) :
    (M ⊗ N : PointModule F).IsCartesian := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let := f.hom.hom.toAlgebra
  let := Module.compHom (M.value y) f.hom.hom
  let := Module.compHom (N.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (M.value y) := ⟨fun r b a ↦ mul_smul (f.hom.hom r) b a⟩
  have : IsScalarTower A.obj B.obj (N.value y) := ⟨fun r b a ↦ mul_smul (f.hom.hom r) b a⟩
  let l : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  let l' : N.value x →ₗ[A.obj] N.value y := (N.restrict f h).hom
  have hl : IsBaseChange B.obj l := hM.isBaseChange f h rfl fun _ ↦ rfl
  have hl' : IsBaseChange B.obj l' := hN.isBaseChange f h rfl fun _ ↦ rfl
  let : Module A.obj ((M ⊗ N : PointModule F).value y) :=
    inferInstanceAs (Module A.obj (M.value y ⊗[B.obj] N.value y))
  have : IsScalarTower A.obj B.obj ((M ⊗ N : PointModule F).value y) :=
    inferInstanceAs (IsScalarTower A.obj B.obj (M.value y ⊗[B.obj] N.value y))
  refine (isIso_homEquiv_symm_restrict_iff (M ⊗ N : PointModule F) f h rfl fun z ↦ ?_).mpr
    (hl.tensorProduct hl')
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact (restrict_tmul M N f h a b).symm
  | add z w hz hw =>
    exact (map_add _ z w).trans ((congrArg₂ (· + ·) hz hw).trans (map_add _ z w).symm)

/-- The unit module is a vector bundle of rank `1`. -/
theorem isVectorBundle_unit : (𝟙_ (PointModule F)).IsVectorBundle 1 where
  isCartesian := isCartesian_unit
  finite {A} _ := inferInstanceAs (Module.Finite A.obj A.obj)
  projective {A} _ := inferInstanceAs (Module.Projective A.obj A.obj)
  rank {A} _ q :=
    have := q.nontrivial
    congrFun (Module.rankAtStalk_self (R := A.obj)) q

/-- The tensor product of vector bundles is a vector bundle, and its rank is the product of the
ranks. -/
theorem IsVectorBundle.tensorObj {r r' : ℕ} (hM : M.IsVectorBundle r) (hN : N.IsVectorBundle r') :
    (M ⊗ N : PointModule F).IsVectorBundle (r * r') where
  isCartesian := hM.isCartesian.tensorObj hN.isCartesian
  finite {A} x :=
    have := hM.finite x
    have := hN.finite x
    inferInstanceAs (Module.Finite A.obj (M.value x ⊗[A.obj] N.value x))
  projective {A} x :=
    have := hM.projective x
    have := hN.projective x
    inferInstanceAs (Module.Projective A.obj (M.value x ⊗[A.obj] N.value x))
  rank {A} x q := by
    have := hM.finite x
    have := hN.finite x
    have := hM.projective x
    have := hN.projective x
    exact (congrFun (Module.rankAtStalk_tensorProduct (R := A.obj) (M := M.value x)
      (N.value x)) q).trans (congrArg₂ (· * ·) (hM.rank x q) (hN.rank x q))

/-- The `m`-th tensor power of a vector bundle of rank `r` is a vector bundle of rank `r ^ m`. -/
theorem IsVectorBundle.tensorPow {r : ℕ} (hM : M.IsVectorBundle r) (m : ℕ) :
    PointModule.IsVectorBundle (F := F) (TauCeti.tensorPow M m) (r ^ m) := by
  induction m with
  | zero => exact isVectorBundle_unit
  | succ m ih =>
    rw [pow_succ']
    exact hM.tensorObj ih

/-- The tensor powers of a line bundle are line bundles. -/
theorem IsVectorBundle.tensorPow_of_rank_one (hM : M.IsVectorBundle 1) (m : ℕ) :
    PointModule.IsVectorBundle (F := F) (TauCeti.tensorPow M m) 1 := by
  simpa using hM.tensorPow m

/-! ### Values over a field -/

/-- Over a field, the value of a line bundle has a generator. -/
theorem IsVectorBundle.exists_generator (hM : M.IsVectorBundle 1) (hA : IsField A.obj)
    (x : F.obj A) : ∃ g : M.value x, g ≠ 0 ∧ ∀ a : M.value x, ∃ r : A.obj, a = r • g := by
  let := hA.toField
  have := hM.projective x
  have := hM.finite x
  have h : Module.finrank A.obj (M.value x) = 1 :=
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A.obj) (M := M.value x)) ⊥).symm.trans
      (hM.rank x ⊥)
  obtain ⟨g, hg, H⟩ := finrank_eq_one_iff'.mp h
  exact ⟨g, hg, fun a ↦ (H a).imp fun _ h ↦ h.symm⟩

/-- Over a field, scalars can be compared on a tensor product of nonzero elements. -/
theorem smul_tmul_injective {N : PointModule G} (hA : IsField A.obj) {x : F.obj A} {y : G.obj A}
    {a : M.value x} {b : N.value y} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective fun r : A.obj ↦ (r • (a ⊗ₜ b) : M.value x ⊗[A.obj] N.value y) := by
  let := hA.toField
  exact smul_left_injective A.obj (tmul_ne_zero ha hb)

/-- Over a field, the powers of a nonzero element are nonzero. -/
protected theorem pow_ne_zero (hA : IsField A.obj) {a : M.value x} (ha : a ≠ 0) (m : ℕ) :
    pow a m ≠ 0 := by
  induction m with
  | zero =>
    have := hA.nontrivial
    exact one_ne_zero (α := A.obj)
  | succ m ih =>
    let := hA.toField
    exact tmul_ne_zero ha ih

/-- If a section does not vanish at a point over a field, then neither do its powers. The tensor
power `N` of `M` is given up to isomorphism. -/
theorem eval_mapSection_sectionPow_ne_zero {m : ℕ} (hA : IsField A.obj) (e : tensorPow M m ≅ N)
    {s : M.sections} (hs : eval s x ≠ 0) :
    eval (mapSection e.hom (sectionPow s m)) x ≠ 0 := by
  rw [eval_mapSection, eval_sectionPow]
  exact (map_ne_zero_iff _ (appEquiv e x).injective).mpr (PointModule.pow_ne_zero hA hs m)

/-- At points over fields, the `m`-th power of a section, `m > 0`, vanishes exactly where the
section does. The tensor power `N` of `M` is given up to isomorphism. -/
theorem eval_mapSection_sectionPow_eq_zero_iff {m : ℕ} (hA : IsField A.obj) (hm : m ≠ 0)
    (e : tensorPow M m ≅ N) {s : M.sections} :
    eval (mapSection e.hom (sectionPow s m)) x = 0 ↔ eval s x = 0 := by
  refine ⟨not_imp_not.mp (eval_mapSection_sectionPow_ne_zero hA e), fun h ↦ ?_⟩
  rw [eval_mapSection, eval_sectionPow, h, PointModule.zero_pow hm, map_zero]

end PointModule

end TauCeti
