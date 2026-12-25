import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.FiniteType
open CategoryTheory MonoidalCategory AlgebraicGeometry
universe u
theorem mul_surj {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (i j : ℕ) :
    Function.Surjective (ModuleCat.exteriorPower.mul M i j) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  refine (exteriorPower.ιMulti_span R (i + j) M).ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨m, rfl⟩
  refine ⟨(ModuleCat.exteriorPower.mk fun a ↦ m (Fin.castAdd j a)) ⊗ₜ[R]
    (ModuleCat.exteriorPower.mk fun a ↦ m (Fin.natAdd i a)), ?_⟩
  refine (ModuleCat.exteriorPower.mul_mk _ _ _).trans ?_
  exact congrArg ModuleCat.exteriorPower.mk (Fin.append_castAdd_natAdd (f := m))

section
variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}
instance epiMul (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) (i j : ℕ) :
    Epi (SheafOfModules.exteriorPowerMul M i j) := by
  have : Epi (PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j) :=
    PresheafOfModules.epi_of_surjective fun X ↦ mul_surj _ i j
  have : Epi ((PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).map
        (PresheafOfModulesOfCommRing.exteriorPowerMul M.val i j)) :=
    @Functor.map_epi _ _ _ _ _ (Functor.preservesEpimorphisms_of_adjunction
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj))) _ _ _ this
  rw [SheafOfModules.exteriorPowerMul_def]
  have h1 := MonoidalCategory.tensor_isIso (SheafOfModules.exteriorPowerIso (R := R) i M).hom
    (SheafOfModules.exteriorPowerIso (R := R) j M).hom
  exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' (IsIso.epi_of_iso _)
    (epi_comp' this (IsIso.epi_of_iso _)))
end

theorem ft {X : Scheme.{u}} (n : ℕ) (M : X.Modules) [M.IsFiniteType] :
    ((Scheme.Modules.exteriorPower n).obj M).IsFiniteType := by
  induction n with
  | zero =>
    exact SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf)
      (M := SheafOfModules.unit X.ringCatSheaf)
      ((SheafOfModules.exteriorPowerZeroIso X.sheaf).app M).symm
  | succ n ih =>
    have : ((Scheme.Modules.exteriorPower 1).obj M).IsFiniteType :=
      SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) (M := M)
        ((SheafOfModules.exteriorPowerOneIso X.sheaf).app M).symm
    have : Epi (C := X.Modules) (SheafOfModules.exteriorPowerMul (R := X.sheaf) M n 1) :=
      epiMul (R := X.sheaf) M n 1
    exact Scheme.Modules.isFiniteType_of_epi (M := (Scheme.Modules.exteriorPower n).obj M ⊗
      (Scheme.Modules.exteriorPower 1).obj M)
      (SheafOfModules.exteriorPowerMul (R := X.sheaf) M n 1)
#print axioms ft
