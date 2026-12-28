/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Differentials.ExtendScalars
public import TauCeti.RingTheory.CotangentComplex.TowerDifferentials

/-!
# Transitivity of differentials with coefficients

Given a tower `A → S → T` and a ring map `π : T →+* C`, the sequence

`C ⊗[S] Ω[S⁄A] → C ⊗[T] Ω[T⁄A] → C ⊗[T] Ω[T⁄S] → 0`

is exact. If `T` is formally smooth over `S`, in particular if it is a polynomial algebra
over `S`, it is split short exact. This is the termwise sequence for transitivity of cotangent
complexes. The maps are canonical and the splitting is chosen separately in each degree.

We first split the sequence over `T` using Jacobi–Zariski and projectivity of `Ω[T⁄S]`,
then extend scalars. Consequently no flatness of `C` is required.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace TauCeti.tensorDifferentials

variable (A S : Type u) {T C : Type u} [CommRing A] [CommRing S] [CommRing T] [CommRing C]
  [Algebra A S] [Algebra A T] [Algebra S T] [IsScalarTower A S T] (π : T →+* C)

/-- The map that makes the differentials of elements of `S` vanish. -/
def changeBase : tensorDifferentials A π ⟶ tensorDifferentials S π :=
  desc (D S π) (D_add π) (D_mul π) (fun r ↦ by
    rw [IsScalarTower.algebraMap_apply A S T, D_algebraMap])

@[simp]
lemma changeBase_D (t : T) :
    (changeBase A S π).hom (D A π t) = D S π t := desc_D ..

/-- The transitivity sequence of differentials for `A → S → T` with coefficients in `C`. -/
@[expose] def tower : ShortComplex (ModuleCat.{u} C) :=
  ShortComplex.mk
    (map (π := π.comp (algebraMap S T)) (π' := π)
      (IsScalarTower.toAlgHom A S T) (fun _ ↦ rfl))
    (changeBase A S π) (by
      apply hom_ext
      intro s
      exact (congrArg (changeBase A S π).hom
        (map_D (π := π.comp (algebraMap S T)) (π' := π)
          (IsScalarTower.toAlgHom A S T) (fun _ ↦ rfl) s)).trans
            ((changeBase_D A S π _).trans (D_algebraMap π s)))

@[simp]
lemma tower_f_D (s : S) :
    (tower A S π).f.hom (D A (π.comp (algebraMap S T)) s) =
      D A π (algebraMap S T s) :=
  map_D (π := π.comp (algebraMap S T)) (π' := π)
    (IsScalarTower.toAlgHom A S T) (fun _ ↦ rfl) s

@[simp]
lemma tower_g_D (t : T) : (tower A S π).g.hom (D A π t) = D S π t :=
  changeBase_D A S π t

/-- Identification with the ordinary tensor product sequence, when the coefficients
carry the algebra structures given by the specified maps. -/
def towerIso [Algebra T C] [Algebra S C] [IsScalarTower S T C]
    (h : algebraMap T C = π) : tower A S π ≅ withCoefficients A S T C := by
  have h' : algebraMap S C = π.comp (algebraMap S T) := by
    rw [← h, ← IsScalarTower.algebraMap_eq S T C]
  refine ShortComplex.isoMk (isoTensorProduct (A := A) h')
    (isoTensorProduct (A := A) h) (isoTensorProduct (A := S) h) ?_ ?_
  · apply hom_ext
    intro s
    exact (congrArg (firstWithCoefficients A S T C)
      (isoTensorProduct_hom_D (A := A) h' s)).trans
        ((firstWithCoefficients_tmul_D A S T C 1 s).trans
          ((congrArg (isoTensorProduct (A := A) h).hom.hom (tower_f_D A S π s)).trans
            (isoTensorProduct_hom_D h _)).symm)
  · apply hom_ext
    intro t
    refine (congrArg ((KaehlerDifferential.map A S T T).baseChange C)
      (isoTensorProduct_hom_D (A := A) h t)).trans ?_
    rw [LinearMap.baseChange_tmul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply]
    exact ((congrArg (isoTensorProduct (A := S) h).hom.hom (tower_g_D A S π t)).trans
      (isoTensorProduct_hom_D h t)).symm

lemma tower_exact : (tower A S π).Exact := by
  let := π.toAlgebra
  let := (π.comp (algebraMap S T)).toAlgebra
  have : IsScalarTower S T C := .of_algebraMap_eq' rfl
  exact (ShortComplex.exact_iff_of_iso (towerIso A S π rfl)).mpr
    (withCoefficients_exact A S T C)

instance tower_epi : Epi (tower A S π).g where
  left_cancellation f g h := by
    apply hom_ext
    intro t
    exact (congrArg f.hom (tower_g_D A S π t).symm).trans
      ((ConcreteCategory.congr_hom h (D A π t)).trans (congrArg g.hom (tower_g_D A S π t)))

/-- A splitting after arbitrary extension of scalars, for a formally smooth upper map. -/
def towerSplitting [Algebra.FormallySmooth S T] : (tower A S π).Splitting :=
  letI := π.toAlgebra
  letI := (π.comp (algebraMap S T)).toAlgebra
  haveI : IsScalarTower S T C := .of_algebraMap_eq' rfl
  (withCoefficientsSplitting A S T C).ofIso (towerIso A S π rfl).symm

lemma tower_shortExact [Algebra.FormallySmooth S T] : (tower A S π).ShortExact :=
  (towerSplitting A S π).shortExact

end TauCeti.tensorDifferentials
