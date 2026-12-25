/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

import Batteries.Linter
import Mathlib.Tactic.Linter
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

/-!
# Exterior multiplication is an epimorphism

The wedge product `⋀ⁱ M ⊗ ⋀ʲ M ⟶ ⋀ⁱ⁺ʲ M` is surjective for a module `M`, because `⋀ⁱ⁺ʲ M` is
spanned by the pure wedges, and a pure wedge of `i + j` vectors is the product of the wedge of the
first `i` and the wedge of the last `j`. So it is an epimorphism of presheaves of modules, and,
after sheafification, of sheaves of modules. In particular `⋀ⁿ M ⊗ ⋀¹ M ⟶ ⋀ⁿ⁺¹ M` is an
epimorphism: the exterior algebra is generated in degree one.

The statements follow `ModuleCat.symmetricPower.mul_surjective` and
`SheafOfModules.epi_symmetricPowerMul`, their analogues for symmetric powers.

## Main results

* `ModuleCat.exteriorPower.mul_surjective`: exterior multiplication of a module is surjective.
* `PresheafOfModulesOfCommRing.epi_exteriorPowerMul`: exterior multiplication of a presheaf of
  modules is an epimorphism.
* `SheafOfModules.epi_exteriorPowerMul`: exterior multiplication of a sheaf of modules is an
  epimorphism.

## References

* [The Stacks Project, Section 17.21, Symmetric and exterior
  powers](https://stacks.math.columbia.edu/tag/01CF)
-/

section

open CategoryTheory MonoidalCategory

universe u v w

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- Exterior multiplication `⋀ⁱ M ⊗ ⋀ʲ M ⟶ ⋀ⁱ⁺ʲ M` is surjective: a pure wedge of `i + j` vectors
is the product of the wedge of the first `i` and the wedge of the last `j`. -/
lemma mul_surjective (M : ModuleCat.{u} R) (i j : ℕ) : Function.Surjective (mul M i j) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  refine (_root_.exteriorPower.ιMulti_span R (i + j) M).ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨m, rfl⟩
  exact ⟨mk (fun a ↦ m (Fin.castAdd j a)) ⊗ₜ[R] mk (fun a ↦ m (Fin.natAdd i a)),
    (mul_mk M _ _).trans (congrArg mk (Fin.append_castAdd_natAdd (f := m)))⟩

/-- Exterior multiplication `⋀ⁱ M ⊗ ⋀ʲ M ⟶ ⋀ⁱ⁺ʲ M` is an epimorphism. -/
instance epi_mul (M : ModuleCat.{u} R) (i j : ℕ) : Epi (mul M i j) :=
  (ModuleCat.epi_iff_surjective _).2 (mul_surjective M i j)

end ModuleCat.exteriorPower

namespace PresheafOfModulesOfCommRing

variable {C : Type v} [Category.{w} C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- Exterior multiplication of a presheaf of modules is an epimorphism: it is surjective on
sections (`ModuleCat.exteriorPower.mul_surjective`). -/
instance epi_exteriorPowerMul (M : PresheafOfModulesOfCommRing.{u} R) (i j : ℕ) :
    Epi (exteriorPowerMul M i j) :=
  PresheafOfModules.epi_of_surjective fun X ↦ by
    rw [exteriorPowerMul_app]
    exact ModuleCat.exteriorPower.mul_surjective (M.obj X) i j

end PresheafOfModulesOfCommRing

namespace SheafOfModules

open TauCeti.SheafOfModules (ringCatSheaf)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}

/-- Exterior multiplication of a sheaf of modules is an epimorphism: up to isomorphisms, it is the
sheafification of the sectionwise multiplication, which is an epimorphism. -/
instance epi_exteriorPowerMul (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    Epi (exteriorPowerMul M i j) := by
  rw [exteriorPowerMul_def]
  -- The sectionwise multiplication and the tensor comparison of sheafification are stated for
  -- presheaves of modules over `R.obj ⋙ forget₂ _ _` rather than `(ringCatSheaf R).obj`; the two
  -- agree only after unfolding `sheafCompose`, so their instances are supplied by hand.
  refine epi_comp' inferInstance (epi_comp' ?_ (epi_comp' ?_ inferInstance))
  · exact (Functor.Monoidal.μIso _ _ _).isIso_hom.epi_of_iso
  · exact @Functor.map_epi _ _ _ _ _ _ _ _ _
      (PresheafOfModulesOfCommRing.epi_exteriorPowerMul M.val i j)

end SheafOfModules

#lint
