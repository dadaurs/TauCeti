module
public import TauCeti.Algebra.Category.Ring.PerfAlg
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public section
open CategoryTheory Opposite TensorProduct
universe u
theorem aux {R S : Type u} [CommRing R] [CommRing S] {g : R →+* S} {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (φ : M ⟶ (ModuleCat.restrictScalars g).obj N) [iS : Algebra R S]
    (hg : algebraMap R S = g) [iN : Module R N] [IsScalarTower R S N] {l : M →ₗ[R] N}
    (hl : ∀ m, l m = φ m) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj g).homEquiv _ _).symm φ) ↔ IsBaseChange S l := by
  obtain rfl : iN = Module.compHom N g :=
    Module.ext' _ _ fun r n ↦ (algebraMap_smul S r n).symm.trans congr($hg r • n)
  obtain rfl : iS = g.toAlgebra := Algebra.algebra_ext _ _ fun r ↦ RingHom.congr_fun hg r
  let := g.toAlgebra
  let := Module.compHom N g
  rw [ConcreteCategory.isIso_iff_bijective, IsBaseChange.iff_liftBaseChange_bijective]
  refine iff_of_eq (congrArg Function.Bijective (funext fun z ↦ ?_))
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    refine Eq.trans ?_ ((l.liftBaseChange_tmul S s m).trans
      (congrArg (fun n : N ↦ (show S from s) • n) (hl m))).symm
    exact (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply g φ _).trans
      (TensorProduct.lift.tmul _ _)
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
