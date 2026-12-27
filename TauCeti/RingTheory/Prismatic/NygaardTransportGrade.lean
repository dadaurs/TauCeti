/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardTransport
import TauCeti.LinearAlgebra.LinearMap.Ker
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Grades of transported ideals

Identify the grade of a transported filtration with the degree-zero
cohomology of the transported grade, compatibly with the quotient maps.
This uses only right t-exactness and the lower bounds on the graded terms
in Bhatt–Scholze, Proposition 12.8 (3).
-/

public noncomputable section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe w w' u

namespace TauCeti.Prismatic.Nygaard

variable {A B : Type u} [CommRing A] [CommRing B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]
  (F : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
  (e : (transportH0 F).obj (.of A A) ≅ ModuleCat.of B B)

local notation "G" => transportH0 F

/-- The unit ideal transports to the unit ideal. -/
theorem transportIdeal_top : transportIdeal F e ⊤ = ⊤ := by
  let a : ModuleCat.of A (⊤ : Ideal A) ≅ ModuleCat.of A A := Submodule.topEquiv.toModuleIso
  exact LinearMap.range_eq_top.mpr (((G).mapIso a ≪≫ e).toLinearEquiv.surjective)

/-- A smaller ideal has smaller image after transport. -/
theorem transportIdeal_mono : Monotone (transportIdeal F e) := by
  intro K L h
  have he : ModuleCat.ofHom K.subtype =
      ModuleCat.ofHom (Submodule.inclusion h) ≫ ModuleCat.ofHom L.subtype := rfl
  unfold transportIdeal transportInclusion
  rw [he, Functor.map_comp, Category.assoc, ModuleCat.hom_comp]
  exact LinearMap.range_comp_le_range _ _

variable [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]

/-- A short exact sequence transports to a right exact sequence on H⁰.
There is no lower bound hypothesis on the quotient. -/
theorem rightExact_transportH0 {S : ShortComplex (ModuleCat.{u} A)} (hs : S.ShortExact) :
    Function.Exact ((G).map S.f).hom ((G).map S.g).hom ∧ Function.Surjective ((G).map S.g).hom := by
  have h := F.map_distinguished _ hs.singleTriangle_distinguished
  exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (HomologySequence.exact₂ _ h 0), (ModuleCat.epi_iff_surjective _).mp
    (Pretriangulated.Triangle.epi_homologyFunctor_map_mor₂_of_isLE _ h (isLE_transport F _) le_rfl)⟩

/-- Compare the transported quotient with a concrete quotient, by checking
the kernel on the transported middle term. -/
def transportCokernelEquiv {S : ShortComplex (ModuleCat.{u} A)} (hs : S.ShortExact)
    {N : Type u} [AddCommGroup N] [Module B N] (p : (G).obj S.X₂ →ₗ[B] N)
    (hp : Function.Surjective p) (hk : Function.Exact ((G).map S.f).hom p) :
    (G).obj S.X₃ ≃ₗ[B] N :=
  LinearMap.equivOfSurjectiveOfKerEq _ _ (rightExact_transportH0 F hs).2 hp
    ((LinearMap.exact_iff.mp (rightExact_transportH0 F hs).1).trans (LinearMap.exact_iff.mp hk).symm)

theorem transportCokernelEquiv_apply {S : ShortComplex (ModuleCat.{u} A)} (hs : S.ShortExact)
    {N : Type u} [AddCommGroup N] [Module B N] (p : (G).obj S.X₂ →ₗ[B] N)
    (hp : Function.Surjective p) (hk : Function.Exact ((G).map S.f).hom p) (x : (G).obj S.X₂) :
    transportCokernelEquiv F hs p hp hk (((G).map S.g).hom x) = p x :=
  LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ _

variable (M : ℕ → Ideal A) (hzero : M 0 = ⊤) (hanti : Antitone M)
  (hgr : ∀ i, ((transport F).obj (.of A (M i ⧸ Submodule.comap (Submodule.subtype (M i)) (M (i + 1))))).IsGE 0)

local notation "K" => transportIdeal F e
local notation "E" => transportIdealEquiv F M hzero hanti hgr e
local notation "D" i => Submodule.comap (Submodule.subtype (M i)) (M (i + 1))
local notation "D'" i => Submodule.comap (Submodule.subtype (K (M i))) (K (M (i + 1)))

include hzero hanti hgr in
private theorem exact_transportGrade (i : ℕ) :
    Function.Exact ((G).map (ModuleCat.ofHom (D i).subtype)).hom
      ((D' i).mkQ.comp (E i).toLinearMap) := by
  let a := (Submodule.comapSubtypeEquivOfLe (hanti (Nat.le_succ i))).toModuleIso
  have ha : ModuleCat.ofHom (D i).subtype ≫ ModuleCat.ofHom (M i).subtype =
      a.hom ≫ ModuleCat.ofHom (M (i + 1)).subtype := rfl
  have hcomp : transportInclusion F e (M i) ∘ₗ ((G).map (ModuleCat.ofHom (D i).subtype)).hom =
      transportInclusion F e (M (i + 1)) ∘ₗ ((G).map a.hom).hom := by
    unfold transportInclusion
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ha, Functor.map_comp]
  intro x
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change transportInclusion F e (M i) x ∈ LinearMap.range (transportInclusion F e (M (i + 1))) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := ((G).mapIso a).toLinearEquiv.surjective y
    refine ⟨z, (E i).injective (Subtype.ext ?_)⟩
    exact (LinearMap.congr_fun hcomp z).trans hy
  · rintro ⟨z, rfl⟩
    exact ⟨_, (LinearMap.congr_fun hcomp z).symm⟩

/-- H⁰ of the transported grade is the grade of the image ideals. -/
def transportGradeEquiv (i : ℕ) :
    (G).obj (.of A (M i ⧸ D i)) ≃ₗ[B] (K (M i) ⧸ D' i) :=
  transportCokernelEquiv F (D i).shortExact_quotientShortComplex
    ((D' i).mkQ.comp (E i).toLinearMap) ((D' i).mkQ_surjective.comp (E i).surjective)
    (exact_transportGrade F e M hzero hanti hgr i)

/-- The comparison respects projection to the grade. -/
theorem transportGradeEquiv_apply (i : ℕ) (x : (G).obj (.of A (M i))) :
    transportGradeEquiv F e M hzero hanti hgr i (((G).map (ModuleCat.ofHom (D i).mkQ)).hom x) =
      Submodule.Quotient.mk (E i x) :=
  transportCokernelEquiv_apply F (D i).shortExact_quotientShortComplex _ _ _ x

end TauCeti.Prismatic.Nygaard
