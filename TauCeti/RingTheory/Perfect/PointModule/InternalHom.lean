/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.Basic

import TauCeti.LinearAlgebra.TensorProduct.Hom
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.HomGluing

/-!
# Modules of homomorphisms on functors of perfect rings

Let `N` and `M` be modules on a functor `F` from perfect rings in which `p = 0` to types, and let
`N` be Cartesian, for instance a vector bundle. A linear map `N_x → M_x` between the values at a
point `x ∈ F(A)` extends uniquely to the values at the images of `x` over all perfect rings over
`A`. So the modules `Hom_A(N_x, M_x)` are the values of a module on `F`
(`TauCeti.PointModule.IsCartesian.internalHom`), whose sections are the morphisms `N ⟶ M`. If the
values of `N` are finite projective and `M` is Cartesian, then this module is Cartesian.

This is used to reduce statements on morphisms of vector bundles to statements on sections. In
particular, if every section of the pullback of the module of homomorphisms along a map `η : F ⟶ G`
is the pullback of a unique section, then the morphisms `N ⟶ M` correspond to the morphisms between
the pullbacks of `N` and `M`.

## Main definitions

* `TauCeti.PointModule.IsCartesian.internalHom`: the module of homomorphisms.
* `TauCeti.PointModule.IsCartesian.internalHomValueEquiv`: its values.
* `TauCeti.PointModule.IsCartesian.internalHomSectionsEquiv`: its sections are the morphisms.

## Main results

* `TauCeti.PointModule.IsCartesian.internalHomValueEquiv_restrict_apply`: its transition maps.
* `TauCeti.PointModule.IsCartesian.isCartesian_internalHom`: it is Cartesian if the values of `N`
  are finite projective and `M` is Cartesian. Its values are flat if moreover those of `M` are
  (`TauCeti.PointModule.IsCartesian.flat_value_internalHom`).
* `TauCeti.PointModule.IsCartesian.bijective_pullback_map`: morphisms are determined by their
  pullbacks along `η`, and every morphism between the pullbacks descends, if this holds for the
  sections of the module of homomorphisms.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), the first step of the proof of Proposition 6.1.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.PointModule.IsCartesian

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {A B C : PerfAlg.{u} p}

section InternalHom

variable {N : PointModule F} (hN : N.IsCartesian) (M : PointModule F)

/-- The unique extension of a linear map `N_x → M_x` along `f : A ⟶ B`. -/
private noncomputable def extend (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y)
    (θ : N.value x →ₗ[A.obj] M.value x) : N.value y →ₗ[B.obj] M.value y :=
  (hN.existsUnique_linearMap_restrict f h θ).choose

private theorem extend_restrict (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y)
    (θ : N.value x →ₗ[A.obj] M.value x) (n : N.value x) :
    hN.extend M f h θ (N.restrict f h n) = M.restrict f h (θ n) :=
  (hN.existsUnique_linearMap_restrict f h θ).choose_spec.1 n

private theorem eq_extend {f : A ⟶ B} {x : F.obj A} {y : F.obj B} {h : F.map f x = y}
    {θ : N.value x →ₗ[A.obj] M.value x} {φ : N.value y →ₗ[B.obj] M.value y}
    (hφ : ∀ n, φ (N.restrict f h n) = M.restrict f h (θ n)) : φ = hN.extend M f h θ :=
  (hN.existsUnique_linearMap_restrict f h θ).choose_spec.2 φ hφ

variable (N) in
/-- The module of linear maps `N_x → M_x`. -/
private noncomputable abbrev homValue (x : F.obj A) : ModuleCat.{u} A.obj :=
  ModuleCat.of A.obj (N.value x →ₗ[A.obj] M.value x)

/-- The transition map of the module of homomorphisms sends a linear map to its extension. -/
private noncomputable def internalHomRestrict (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) :
    homValue N M x ⟶ (ModuleCat.restrictScalars f.hom.hom).obj (homValue N M y) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f.hom.hom).obj (homValue N M y))
    { toFun θ := hN.extend M f h θ
      map_add' θ θ' := .symm <| hN.eq_extend M fun n ↦
        (congrArg₂ (· + ·) (hN.extend_restrict M f h θ n) (hN.extend_restrict M f h θ' n)).trans
          (map_add (M.restrict f h).hom _ _).symm
      map_smul' r θ := .symm <| hN.eq_extend M fun n ↦
        (congrArg (f.hom.hom r • ·) (hN.extend_restrict M f h θ n)).trans
          (M.restrict_smul f h r _).symm }

/-- **The module of homomorphisms** from a Cartesian module `N` to a module `M` on a functor `F` of
perfect rings: its value at `x ∈ F(A)` is the `A`-module of linear maps `N_x → M_x`, and the
transition maps extend linear maps. See `TauCeti.PointModule.IsCartesian.internalHomValueEquiv` and
`TauCeti.PointModule.IsCartesian.internalHomValueEquiv_restrict_apply`. -/
noncomputable def internalHom : PointModule F where
  obj X := homValue N M X.unop.unop.val
  map g := hN.internalHomRestrict M g.unop.unop.hom g.unop.unop.map_val
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun θ ↦ .symm <| hN.eq_extend M fun n ↦
    (congrArg θ (N.restrict_id _ (by simp) n)).trans (M.restrict_id _ (by simp) (θ n)).symm
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun θ ↦ .symm <| hN.eq_extend M
    fun n ↦ by
      have hf := f.unop.unop.map_val
      have hg := g.unop.unop.map_val
      refine (congrArg _ (N.restrict_restrict _ _ hf hg n).symm).trans ?_
      refine (hN.extend_restrict M _ hg _ _).trans ?_
      exact (congrArg _ (hN.extend_restrict M _ hf θ n)).trans (M.restrict_restrict _ _ hf hg _)

/-- The value of the module of homomorphisms at `x` is the module of linear maps `N_x → M_x`. -/
noncomputable def internalHomValueEquiv (x : F.obj A) :
    (hN.internalHom M).value x ≃ₗ[A.obj] (N.value x →ₗ[A.obj] M.value x) :=
  .refl _ _

/-- The transition maps of the module of homomorphisms extend linear maps `θ : N_x → M_x`: the image
of `θ` is the unique linear map between the values at `y` which commutes with the transition maps
of `N` and `M`. -/
@[simp]
theorem internalHomValueEquiv_restrict_apply (f : A ⟶ B) {x : F.obj A} {y : F.obj B}
    (h : F.map f x = y) (θ : (hN.internalHom M).value x) (n : N.value x) :
    hN.internalHomValueEquiv M y ((hN.internalHom M).restrict f h θ) (N.restrict f h n) =
      M.restrict f h (hN.internalHomValueEquiv M x θ n) := by
  rw [restrict_eq_map]
  exact hN.extend_restrict M f h θ n

/-- The elements of the values of the module of homomorphisms at `x` and at `y` correspond under the
transition map if the linear maps commute with the transition maps of `N` and `M`. -/
theorem restrict_internalHom_eq (f : A ⟶ B) {x : F.obj A} {y : F.obj B} (h : F.map f x = y)
    {θ : (hN.internalHom M).value x} {φ : (hN.internalHom M).value y}
    (hφ : ∀ n, hN.internalHomValueEquiv M y φ (N.restrict f h n) =
      M.restrict f h (hN.internalHomValueEquiv M x θ n)) :
    (hN.internalHom M).restrict f h θ = φ :=
  (hN.internalHomValueEquiv M y).injective <|
    (hN.existsUnique_linearMap_restrict f h (hN.internalHomValueEquiv M x θ)).unique
      (hN.internalHomValueEquiv_restrict_apply M f h θ) hφ

variable {M} in
/-- The module of homomorphisms between Cartesian modules is Cartesian, if the values of the source
are finite projective. -/
theorem isCartesian_internalHom (hM : M.IsCartesian)
    [∀ (A : PerfAlg.{u} p) (x : F.obj A), Module.Finite A.obj (N.value x)]
    [∀ (A : PerfAlg.{u} p) (x : F.obj A), Module.Projective A.obj (N.value x)] :
    (hN.internalHom M).IsCartesian := by
  refine isCartesian_iff.mpr fun A B f x y h ↦ ?_
  let := f.hom.hom.toAlgebra
  let := Module.compHom (N.value y) f.hom.hom
  let := Module.compHom (M.value y) f.hom.hom
  have : IsScalarTower A.obj B.obj (N.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A.obj B.obj (M.value y) := .of_algebraMap_smul fun _ _ ↦ rfl
  let j : N.value x →ₗ[A.obj] N.value y := (N.restrict f h).hom
  let k : M.value x →ₗ[A.obj] M.value y := (M.restrict f h).hom
  have hj : IsBaseChange B.obj j := hN.isBaseChange f h rfl fun _ ↦ rfl
  have hk : IsBaseChange B.obj k := hM.isBaseChange f h rfl fun _ ↦ rfl
  -- The value at `y` is the module of linear maps `N_y → M_y`, on which `A` acts through `M_y`.
  let : Module A.obj ((hN.internalHom M).value y) :=
    (inferInstance : Module A.obj (N.value y →ₗ[B.obj] M.value y))
  have : IsScalarTower A.obj B.obj ((hN.internalHom M).value y) :=
    (inferInstance : IsScalarTower A.obj B.obj (N.value y →ₗ[B.obj] M.value y))
  refine ((hN.internalHom M).isIso_homEquiv_symm_restrict_iff f h rfl fun θ ↦ ?_).mpr
    (hj.linearMapLeftRight_of_projective hk)
  exact (hN.restrict_internalHom_eq M f h (hj.linearMapLeftRightHom_comp_apply k θ)).symm

/-- The module of homomorphisms has flat values at the points where `N` has finite projective values
and `M` has flat values. -/
theorem flat_value_internalHom (x : F.obj A) [Module.Finite A.obj (N.value x)]
    [Module.Projective A.obj (N.value x)] [Module.Flat A.obj (M.value x)] :
    Module.Flat A.obj ((hN.internalHom M).value x) :=
  .of_linearEquiv ((dualTensorHomEquiv A.obj (N.value x) (M.value x)).trans
    (hN.internalHomValueEquiv M x).symm).symm

end InternalHom

/-- The sections of the module of homomorphisms from `N` to `M` are the morphisms `N ⟶ M`: the value
at `x` of the section given by a morphism is its component at `x`. -/
noncomputable def internalHomSectionsEquiv {N : PointModule F} (hN : N.IsCartesian)
    (M : PointModule F) : (N ⟶ M) ≃ (hN.internalHom M).sections where
  toFun φ := mkSection (fun _ x ↦ (hN.internalHomValueEquiv M x).symm (appAt φ x).hom)
    fun _ _ f _ _ h ↦ hN.restrict_internalHom_eq M f h fun n ↦ by
      simpa using appAt_restrict φ f h n
  invFun s := homMk (fun _ x ↦ hN.internalHomValueEquiv M x (eval s x)) fun _ _ f _ _ h n ↦ by
    rw [← restrict_eval s f h, internalHomValueEquiv_restrict_apply]
  left_inv φ := hom_ext fun _ x n ↦ by simp
  right_inv s := sections_ext fun _ x ↦ (hN.internalHomValueEquiv M x).injective <| by
    ext n
    simp

/-- The value at `x` of the section given by a morphism is its component at `x`. -/
@[simp]
theorem internalHomValueEquiv_eval_internalHomSectionsEquiv {N M : PointModule F}
    (hN : N.IsCartesian) (φ : N ⟶ M) (x : F.obj A) (n : N.value x) :
    hN.internalHomValueEquiv M x (eval (hN.internalHomSectionsEquiv M φ) x) n = appAt φ x n := by
  simp [internalHomSectionsEquiv]

/-- Linear maps between the values of `N` and `M` at the image points of `η : F ⟶ G`, compatible
with the transition maps, are the values of a section of the pullback of the module of
homomorphisms. -/
private theorem exists_pullback_section {η : F ⟶ G} {N M : PointModule G} (hN : N.IsCartesian)
    (l : ∀ (A : PerfAlg.{u} p) (y : F.obj A),
      N.value (η.app A y) →ₗ[A.obj] M.value (η.app A y))
    (hl : ∀ {A B : PerfAlg.{u} p} (f : A ⟶ B) (y : F.obj A) (z : F.obj B) (_ : F.map f y = z)
      (h : G.map f (η.app A y) = η.app B z) (n : N.value (η.app A y)),
      l B z (N.restrict f h n) = M.restrict f h (l A y n)) :
    ∃ s : ((PointModule.pullback η).obj (hN.internalHom M)).sections,
      ∀ (A : PerfAlg.{u} p) (y : F.obj A),
        hN.internalHomValueEquiv M (η.app A y) (eval s y) = l A y :=
  ⟨mkSection (fun A y ↦ (hN.internalHomValueEquiv M (η.app A y)).symm (l A y))
    fun _ _ f y z h ↦ (restrict_pullback η _ f h _).trans <|
      hN.restrict_internalHom_eq M f _ fun n ↦ by simpa using hl f y z h _ n,
    fun A y ↦ (congrArg _ (eval_mkSection _ _ y)).trans (LinearEquiv.apply_symm_apply _ _)⟩

/-- **Descent of morphisms from descent of sections.** Let `η : F ⟶ G` be a map of functors, and let
`N` and `M` be modules on `G`, where `N` is Cartesian. If every section of the pullback along `η` of
the module of homomorphisms from `N` to `M` is the pullback of a unique section, then every morphism
from the pullback of `N` to the pullback of `M` is the pullback of a unique morphism `N ⟶ M`. -/
theorem bijective_pullback_map {η : F ⟶ G} {N M : PointModule G} (hN : N.IsCartesian)
    (h : Function.Bijective (pullbackSection η (M := hN.internalHom M))) :
    Function.Bijective fun φ : N ⟶ M ↦ (PointModule.pullback η).map φ := by
  have key (φ : N ⟶ M) {A : PerfAlg.{u} p} (y : F.obj A) (n : N.value (η.app A y)) :
      hN.internalHomValueEquiv M (η.app A y)
        (eval (pullbackSection η (hN.internalHomSectionsEquiv M φ)) y) n =
          appAt ((PointModule.pullback η).map φ) y n := by
    rw [eval_pullbackSection]
    exact hN.internalHomValueEquiv_eval_internalHomSectionsEquiv φ (η.app A y) n
  refine ⟨fun φ φ' hφ ↦ (hN.internalHomSectionsEquiv M).injective <| h.1 <|
    sections_ext fun A y ↦ (hN.internalHomValueEquiv M (η.app A y)).injective <|
      LinearMap.ext fun n ↦ ?_, fun ψ ↦ ?_⟩
  · exact (key φ y n).trans (congr(appAt $hφ y n).trans (key φ' y n).symm)
  · obtain ⟨s, hs⟩ := hN.exists_pullback_section (η := η) (fun A y ↦ (appAt ψ y).hom)
      fun f y z h _ n ↦ (congrArg (appAt ψ z) (restrict_pullback η N f h n)).symm.trans
        ((appAt_restrict ψ f h n).trans (restrict_pullback η M f h _))
    obtain ⟨w, rfl⟩ := h.2 s
    obtain ⟨φ, rfl⟩ := (hN.internalHomSectionsEquiv M).surjective w
    exact ⟨φ, hom_ext fun A y n ↦ (key φ y n).symm.trans congr($(hs A y) n)⟩

end TauCeti.PointModule.IsCartesian
