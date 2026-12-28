/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.Filtration
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Graded pieces of the exterior filtration on diagrams

Let `S : K ⟶ L ⟶ M` be a short exact sequence of diagrams of modules over a commutative ring.
If each `M(a)` is projective, there is a natural short exact sequence of diagrams
`Fⁱ⁺¹ ⋀ⁱ⁺ʲ L ⟶ Fⁱ ⋀ⁱ⁺ʲ L ⟶ ⋀ⁱ K ⊗ ⋀ʲ M`. The projection sends `f(x) ∧ y` to `x ⊗ g(y)`
for `f` and `g` the two arrows of `S`. This gives the graded pieces in DerivedModuleAlgebra §0.17.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory ModuleCat.exteriorPower
open scoped TensorProduct

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R] {J : Type*} [Category* J]
  {S T : ShortComplex (J ⥤ ModuleCat.{u} R)} (hS : S.ShortExact)

include hS

/-- Exactness of the underlying linear maps at every object of the diagram. -/
lemma exact_app (a : J) :
    Function.Exact (S.f.app a).hom (S.g.app a).hom :=
  (moduleCat_exact_iff_function_exact _).mp (hS.map_of_exact ((evaluation _ _).obj a)).exact

/-- Injectivity at every object of the diagram. -/
lemma injective_app_f (a : J) : Function.Injective (S.f.app a).hom :=
  (hS.map_of_exact ((evaluation _ _).obj a)).moduleCat_injective_f

/-- Surjectivity at every object of the diagram. -/
lemma surjective_app_g (a : J) : Function.Surjective (S.g.app a).hom :=
  (hS.map_of_exact ((evaluation _ _).obj a)).moduleCat_surjective_g

variable [∀ a, Projective (S.X₃.obj a)]

/-- Projection from the `i`th filtration step to `⋀ⁱ K ⊗ ⋀ʲ M` in total degree `i + j`. -/
def exteriorPowerFiltrationπ (i j : ℕ) :
    filtration S.f (i + j) i ⟶
      (S.X₁ ⋙ functor R i) ⊗ (S.X₃ ⋙ functor R j) where
  app a := ModuleCat.ofHom ((hS.exact_app a).exteriorPowerGradedComponent
    (hS.injective_app_f a) (hS.surjective_app_g a) i j)
  naturality a b u := by
    apply ModuleCat.hom_ext
    exact (hS.exact_app a).exteriorPowerGradedComponent_naturality
      (hS.injective_app_f a) (hS.surjective_app_g a) (hS.exact_app b)
      (hS.injective_app_f b) (hS.surjective_app_g b) (α := (S.X₁.map u).hom)
      (β := (S.X₂.map u).hom) (γ := (S.X₃.map u).hom)
      (congrArg ModuleCat.Hom.hom (S.f.naturality u).symm)
      (congrArg ModuleCat.Hom.hom (S.g.naturality u)) i j

/-- On the image of the wedge map, the projection acts by applying `⋀ʲ g` to the second factor. -/
@[simp]
lemma exteriorPowerFiltrationπ_app_wedge (a : J) {i j : ℕ}
    (x : ⋀[R]^i (S.X₁.obj a)) (y : ⋀[R]^j (S.X₂.obj a))
    (h : (S.f.app a).hom.exteriorPowerWedge i j (x ⊗ₜ[R] y) ∈
      (S.f.app a).hom.range.exteriorPowerFiltration (i + j) i) :
    (hS.exteriorPowerFiltrationπ i j).app a
        ⟨(S.f.app a).hom.exteriorPowerWedge i j (x ⊗ₜ[R] y), h⟩ =
      x ⊗ₜ[R] exteriorPower.map j (S.g.app a).hom y :=
  (hS.exact_app a).exteriorPowerGradedComponent_exteriorPowerWedge_tmul
    (hS.injective_app_f a) (hS.surjective_app_g a) x y h

/-- The kernel of the projection at each object is the next filtration step. -/
lemma exteriorPowerFiltration_exact_app (a : J) (i j : ℕ) :
    Function.Exact ((filtrationInclusion S.f (i + j) (Nat.le_succ i)).app a).hom
      ((hS.exteriorPowerFiltrationπ i j).app a).hom := by
  rw [LinearMap.exact_iff]
  exact ((hS.exact_app a).ker_exteriorPowerGradedComponent
    (hS.injective_app_f a) (hS.surjective_app_g a) i j).trans
    (Submodule.range_inclusion _ _
      ((S.f.app a).hom.range.exteriorPowerFiltration_antitone (i + j) (Nat.le_succ i))).symm

@[reassoc (attr := simp)]
lemma filtrationInclusion_exteriorPowerFiltrationπ (i j : ℕ) :
    filtrationInclusion S.f (i + j) (Nat.le_succ i) ≫ hS.exteriorPowerFiltrationπ i j = 0 := by
  refine NatTrans.ext (funext fun a ↦ ModuleCat.hom_ext ?_)
  exact (hS.exteriorPowerFiltration_exact_app a i j).linearMap_comp_eq_zero

/-- The short complex of consecutive filtration steps and their graded piece. -/
@[simps!]
def exteriorPowerFiltrationSequence (i j : ℕ) : ShortComplex (J ⥤ ModuleCat.{u} R) :=
  ShortComplex.mk _ _ (hS.filtrationInclusion_exteriorPowerFiltrationπ i j)

/-- **Graded pieces of the exterior filtration** for a short exact sequence of diagrams whose
quotient is pointwise projective. In particular this holds for simplicial projective modules. -/
theorem shortExact_exteriorPowerFiltrationSequence (i j : ℕ) :
    (hS.exteriorPowerFiltrationSequence i j).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun a ↦
    ModuleCat.shortComplex_shortExact _ (hS.exteriorPowerFiltration_exact_app a i j)
      (Submodule.inclusion_injective
        ((S.f.app a).hom.range.exteriorPowerFiltration_antitone (i + j) (Nat.le_succ i))) ?_
  exact (hS.exact_app a).exteriorPowerGradedComponent_surjective
    (hS.injective_app_f a) (hS.surjective_app_g a) i j

variable [∀ a, Projective (T.X₃.obj a)] (hT : T.ShortExact)

/-- Naturality of the graded projection for morphisms of extensions of diagrams. -/
@[reassoc]
lemma exteriorPowerFiltrationπ_naturality (φ : S ⟶ T) (i j : ℕ) :
    filtrationMap φ.comm₁₂.symm (i + j) i ≫ hT.exteriorPowerFiltrationπ i j =
      hS.exteriorPowerFiltrationπ i j ≫
        (Functor.whiskerRight φ.τ₁ (functor R i) ⊗ₘ Functor.whiskerRight φ.τ₃ (functor R j)) := by
  refine NatTrans.ext (funext fun a ↦ ModuleCat.hom_ext ?_)
  exact (hS.exact_app a).exteriorPowerGradedComponent_naturality
    (hS.injective_app_f a) (hS.surjective_app_g a) (hT.exact_app a)
    (hT.injective_app_f a) (hT.surjective_app_g a) (α := (φ.τ₁.app a).hom)
    (β := (φ.τ₂.app a).hom) (γ := (φ.τ₃.app a).hom)
    (congrArg ModuleCat.Hom.hom (NatTrans.congr_app φ.comm₁₂.symm a))
    (congrArg ModuleCat.Hom.hom (NatTrans.congr_app φ.comm₂₃ a)) i j

/-- The morphism between the short exact sequences of filtration steps induced by a morphism of
extensions of diagrams. -/
@[simps]
def exteriorPowerFiltrationSequenceMap (φ : S ⟶ T) (i j : ℕ) :
    hS.exteriorPowerFiltrationSequence i j ⟶ hT.exteriorPowerFiltrationSequence i j where
  τ₁ := filtrationMap φ.comm₁₂.symm (i + j) (i + 1)
  τ₂ := filtrationMap φ.comm₁₂.symm (i + j) i
  τ₃ := Functor.whiskerRight φ.τ₁ (functor R i) ⊗ₘ Functor.whiskerRight φ.τ₃ (functor R j)
  comm₁₂ := (filtrationInclusion_naturality φ.comm₁₂.symm (i + j) (Nat.le_succ i)).symm
  comm₂₃ := hS.exteriorPowerFiltrationπ_naturality hT φ i j

end CategoryTheory.ShortComplex.ShortExact
