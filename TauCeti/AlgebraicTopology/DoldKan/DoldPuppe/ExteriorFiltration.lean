/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import TauCeti.Algebra.Category.ModuleCat.ExteriorPower.FiltrationGraded
public import TauCeti.AlgebraicTopology.DoldKan.DoldPuppe.Basic
public import TauCeti.AlgebraicTopology.DoldKan.Projective.Basic
public import TauCeti.AlgebraicTopology.SimplicialObject.EilenbergZilber

/-!
# The Dold–Puppe exterior filtration

Consider a short exact sequence `K ⟶ L ⟶ M` of nonnegative chain complexes of modules.
Suppose that `M` is degreewise projective. Applying the inverse Dold–Kan equivalence gives
a short exact sequence of simplicial modules with degreewise projective quotient. Its
exterior filtration yields, on alternating chains, a finite decreasing filtration of
the Dold–Puppe complex for `⋀ⁿ L`. For `n = i + j` the cokernel of the inclusion from
step `i + 1` to step `i` is chain homotopy equivalent to the tensor product of the
Dold–Puppe complexes for `⋀ⁱ K` and `⋀ʲ M`, by Alexander–Whitney and shuffle.

For degreewise projective representatives this is the complex-level exterior filtration
of DerivedModuleAlgebra §0.17. The grading is homological, with differential of degree `-1`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicTopology
open CategoryTheory.Idempotents.DoldKan ModuleCat.exteriorPower Opposite
open scoped Simplicial

namespace CategoryTheory.ShortComplex.ShortExact

/-- Alternating face complexes preserve short exact sequences of simplicial objects.
In degree `n` this is evaluation at `[n]`. -/
theorem alternatingFaceMapComplex_shortExact {C : Type*} [Category* C] [Abelian C]
    {S : ShortComplex (SimplicialObject C)} (hS : S.ShortExact) :
    (S.map (alternatingFaceMapComplex C)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    hS.map_of_exact ((evaluation _ C).obj (Opposite.op ⦋n⦌))

end CategoryTheory.ShortComplex.ShortExact

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)

/-- The `i`th subcomplex of the Dold–Puppe exterior power of degree `n` along `f`. -/
def doldPuppeFiltration (n i : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  (alternatingFaceMapComplex _).obj (filtration (Γ.map f) n i)

/-- The inclusion of the `i`th filtration step into the Dold–Puppe exterior power. -/
def doldPuppeFiltrationι (n i : ℕ) :
    doldPuppeFiltration f n i ⟶ (functor R n).doldPuppeFunctor.obj L :=
  (alternatingFaceMapComplex _).map (filtrationι (Γ.map f) n i)

instance (n i : ℕ) : Mono (doldPuppeFiltrationι f n i) :=
  inferInstanceAs (Mono ((alternatingFaceMapComplex _).map (filtrationι (Γ.map f) n i)))

instance (n : ℕ) : IsIso (doldPuppeFiltrationι f n 0) :=
  inferInstanceAs (IsIso ((alternatingFaceMapComplex _).map (filtrationι (Γ.map f) n 0)))

/-- The Dold–Puppe exterior filtration vanishes above the exterior degree. -/
lemma isZero_doldPuppeFiltration_of_lt {n i : ℕ} (h : n < i) :
    IsZero (doldPuppeFiltration f n i) :=
  (alternatingFaceMapComplex _).map_isZero (isZero_filtration_of_lt (Γ.map f) h)

/-- Inclusions of the subcomplexes of the Dold–Puppe exterior filtration. -/
def doldPuppeFiltrationInclusion (n : ℕ) {i k : ℕ} (h : i ≤ k) :
    doldPuppeFiltration f n k ⟶ doldPuppeFiltration f n i :=
  (alternatingFaceMapComplex _).map (filtrationInclusion (Γ.map f) n h)

@[reassoc (attr := simp)]
lemma doldPuppeFiltrationInclusion_ι (n : ℕ) {i k : ℕ} (h : i ≤ k) :
    doldPuppeFiltrationInclusion f n h ≫ doldPuppeFiltrationι f n i =
      doldPuppeFiltrationι f n k := by
  exact ((alternatingFaceMapComplex _).map_comp (filtrationInclusion (Γ.map f) n h)
    (filtrationι (Γ.map f) n i)).symm.trans
    (congrArg (alternatingFaceMapComplex _).map (filtrationInclusion_ι (Γ.map f) n h))

instance (n : ℕ) {i k : ℕ} (h : i ≤ k) : Mono (doldPuppeFiltrationInclusion f n h) :=
  mono_of_mono_fac (doldPuppeFiltrationInclusion_ι f n h)

end ModuleCat.exteriorPower

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [CommRing R] {S : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ)}
  (hS : S.ShortExact) [∀ n, Projective (S.X₃.X n)]
include hS

/-- The short exact sequence of alternating complexes for consecutive steps of the
Dold–Puppe exterior filtration. Its last term is the alternating complex of the pointwise
tensor product. -/
theorem doldPuppeExteriorFiltration_shortExact (i j : ℕ) :
    ∃ π : doldPuppeFiltration S.f (i + j) i ⟶
        (alternatingFaceMapComplex _).obj
          ((Γ.obj S.X₁ ⋙ functor R i) ⊗ (Γ.obj S.X₃ ⋙ functor R j)),
      ∃ h : doldPuppeFiltrationInclusion S.f (i + j) (Nat.le_succ i) ≫ π = 0,
        (ShortComplex.mk _ _ h).ShortExact := by
  let T := S.map (Idempotents.DoldKan.equivalence (C := ModuleCat.{u} R)).inverse
  have hT : T.ShortExact := hS.map_of_exact _
  have : ∀ a, Projective (T.X₃.obj a) :=
    fun a ↦ inferInstanceAs (Projective ((Γ.obj S.X₃).obj a))
  have h := (hT.shortExact_exteriorPowerFiltrationSequence i j).alternatingFaceMapComplex_shortExact
  exact ⟨_, _, h⟩

/-- **The graded pieces of the Dold–Puppe exterior filtration.** The actual cokernel of
`Fⁱ⁺¹ ⟶ Fⁱ` in total degree `i + j` is chain homotopy equivalent to the tensor product of the
two Dold–Puppe exterior powers. The inverse equivalence uses the signed shuffle map. -/
def doldPuppeExteriorFiltrationGradedEquiv (i j : ℕ) :
    _root_.HomotopyEquiv (cokernel (doldPuppeFiltrationInclusion S.f (i + j) (Nat.le_succ i)))
      ((functor R i).doldPuppeFunctor.obj S.X₁ ⊗ (functor R j).doldPuppeFunctor.obj S.X₃) := by
  let T := S.map (Idempotents.DoldKan.equivalence (C := ModuleCat.{u} R)).inverse
  have hT : T.ShortExact := hS.map_of_exact _
  have : ∀ a, Projective (T.X₃.obj a) :=
    fun a ↦ inferInstanceAs (Projective ((Γ.obj S.X₃).obj a))
  let U := (hT.exteriorPowerFiltrationSequence i j).map (alternatingFaceMapComplex _)
  have hU : U.ShortExact :=
    (hT.shortExact_exteriorPowerFiltrationSequence i j).alternatingFaceMapComplex_shortExact
  have := hU.epi_g
  have := hU.exact.isIso_cokernelDesc
  exact (_root_.HomotopyEquiv.ofIso (asIso (cokernel.desc U.f U.g U.zero))).trans
    (SimplicialObject.eilenbergZilberHomotopyEquiv
      (Γ.obj S.X₁ ⋙ functor R i) (Γ.obj S.X₃ ⋙ functor R j))

end CategoryTheory.ShortComplex.ShortExact
