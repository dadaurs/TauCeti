/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.IntegerLimit
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InverseLimit.PadicKoszulInt

/-!
# Functoriality of integer-indexed p-adic Koszul cochains

Coordinate action differences commute with equivariant coefficient maps.
The resulting map of complexes intertwines the alternating evaluations.
-/

public noncomputable section

namespace TauCeti.IntegerLattice

open CategoryTheory TopRep HomologicalComplex

variable (p : ℕ) [Fact p.Prime] (d : ℕ) {R : Type} [CommRing R] [TopologicalSpace R]

local notation "Γ" => Multiplicative (Fin d → ℤ_[p])

/-- The integer-indexed Koszul complex of coordinate differences. -/
abbrev padicKoszulInt (M : TopRep.{0} R Γ) :=
  koszulCochainComplex (differences p d M) (commute p d M)

variable {M N : TopRep.{0} R (Multiplicative (Fin d → ℤ_[p]))}

/-- Apply a continuous intertwiner to each Koszul coordinate. -/
@[expose] def padicKoszulIntMap (f : M ⟶ N) : padicKoszulInt p d M ⟶ padicKoszulInt p d N where
  f n := ModuleCat.ofHom
    ((f.hom.toContinuousLinearMap.toLinearMap.compLeft (Finset (Fin d))).restrict
    (p := koszulCochainsInt R (Fin d) M.V n) (q := koszulCochainsInt R (Fin d) N.V n)
    (fun _ h ↦ comp_mem_koszulCochainsInt f.hom.toContinuousLinearMap.toLinearMap h))
  comm' := by
    rintro i j (rfl : i + 1 = j)
    ext x : 2
    apply Subtype.ext
    change ((padicKoszulInt p d N).d i (i + 1) _).val =
      f.hom ∘ ((padicKoszulInt p d M).d i (i + 1) x).val
    rw [koszulCochainComplex_d_apply _ _ rfl, koszulCochainComplex_d_apply _ _ rfl]
    change koszulCochainDifferential _ (f.hom ∘ x.val) = _
    funext J
    simp only [koszulCochainDifferential_apply, Function.comp_apply, map_sum, map_zsmul_unit,
      differences, LinearMap.sub_apply, one_apply_eq_self, map_sub,
      ContinuousLinearMap.coe_coe, hom_comm_apply]

theorem padicKoszulIntMap_apply (f : M ⟶ N) (i : ℤ) (x : (padicKoszulInt p d M).X i) :
    ((padicKoszulIntMap p d f).f i x).val = f.hom ∘ x.val := rfl

variable (R) in
/-- The coordinate Koszul functor on topological representations. -/
@[expose, simps]
def padicKoszulFunctor : TopRep.{0} R Γ ⥤ CochainComplex (ModuleCat R) ℤ where
  obj M := padicKoszulInt p d M
  map f := padicKoszulIntMap p d f
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[reassoc]
theorem continuousKoszulMapInt_naturality
    (hM : Continuous fun q : Γ × M.V ↦ M.ρ q.1 q.2)
    (hN : Continuous fun q : Γ × N.V ↦ N.ρ q.1 q.2) (f : M ⟶ N) :
    continuousCochainsIntMap (ContinuousMonoidHom.id Γ) f hM hN ≫ continuousKoszulMapInt p d N hN =
      continuousKoszulMapInt p d M hM ≫ padicKoszulIntMap p d f := by
  ext i : 1
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi
    ext x : 2
    apply Subtype.ext
    funext J
    rw [comp_f, comp_f, ModuleCat.comp_apply, ModuleCat.comp_apply, padicKoszulIntMap_apply,
      Function.comp_apply, continuousKoszulMapInt_apply, continuousKoszulMapInt_apply,
      continuousCochainsIntMap_f (ContinuousMonoidHom.id Γ) f hM hN i]
    unfold continuousCochainsIntXIso
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
    let y := (continuousCochainsIntXIso M hM i).hom x
    have e : ⇑((continuousInhomogeneousCochainsMap M N (ContinuousMonoidHom.id Γ) f hM hN).f i y) =
        fun t ↦ f.hom (y t) := funext
      (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id Γ) f hM hN i y)
    exact (congrArg (fun z ↦ alternatingEval (padicDirection p d) i z J) e).trans
      (alternatingEval_map (padicDirection p d) f.hom y J)
  · exact (isZero_continuousCochainsInt_X M hM (lt_of_not_ge hi)).eq_of_src _ _

variable {J : Type*} [Category* J] (F : J ⥤ TopRep.{0} R (Multiplicative (Fin d → ℤ_[p])))
  (hF : ∀ i, Continuous fun q : Multiplicative (Fin d → ℤ_[p]) × (F.obj i).V ↦ (F.obj i).ρ q.1 q.2)

/-- Simultaneous comparison for a diagram of jointly continuous representations. -/
@[expose, simps]
def padicKoszulComparison :
    continuousCochainsIntDiagram F hF ⟶ F ⋙ padicKoszulFunctor p d R where
  app i := continuousKoszulMapInt p d (F.obj i) (hF i)
  naturality i j f := continuousKoszulMapInt_naturality p d (hF i) (hF j) (F.map f)

theorem quasiIso_padicKoszulComparison_app (i : J) [DiscreteTopology (F.obj i).V]
    (hp : IsAddPGroup p (F.obj i).V) :
    QuasiIso ((padicKoszulComparison p d F hF).app i) :=
  quasiIso_continuousKoszulMapInt p d (F.obj i) (hF i)
    (quasiIso_continuousKoszulMap_discrete p d (F.obj i) (hF i) hp)

end TauCeti.IntegerLattice
