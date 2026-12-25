/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.WittVector.PadicLift
public import TauCeti.AlgebraicGeometry.Sites.VTopology.PerfectAffine
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.PadicLift.Effective
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Tilde
import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.RingTheory.RingHom.VCover.Ideal

/-!
# Descent of finite projective modules over Witt vectors along v-covers

Let `p` be a prime and let `f k : A ⟶ B k` be a finite family of homomorphisms of perfect rings of
characteristic `p` such that `A → ∏ B k` is a v-cover. We prove that finite projective modules over
`W(A)`, and over the truncated Witt vectors `W_m(A)` for every `m`, satisfy effective descent
along this family: base change is an equivalence from finite projective `W(A)`-modules to finite
projective modules over the `W(B k)` with a descent datum. This is the affine case of a theorem of
Bhatt and Scholze. The theorem for the rings `A` themselves is the case of Witt vectors of length
one. It is deduced from descent of vector bundles on perfect schemes
(`AlgebraicGeometry.IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor`), and the general
case is reduced to it by lifting along the `p`-adic lifts `W(A) → A` and `W_m(A) → A`.

Descent data are the descent data of the pseudofunctor `Spec A ↦ {finite projective W(A)-modules}`
on perfect affine schemes: modules `M k` over `W(B k)`, and for all maps of perfect rings
`u : B k ⟶ C` and `v : B l ⟶ C` which agree on `A` an isomorphism `W(C) ⊗ M k ≅ W(C) ⊗ M l` over
`W(C)`, natural in `C` and satisfying the cocycle condition. As `B k ⊗[A] B l` is perfect, it is the
universal such `C`. It follows that the pseudofunctors are stacks for the v-topology on perfect
affine schemes.

## Main statements

* `TauCeti.PerfAlg.isEquivalence_toDescentData_wittPresheaf`: effective descent for finite
  projective `W(A)`-modules along finite v-covers.
* `TauCeti.PerfAlg.isEquivalence_toDescentData_truncatedWittPresheaf`: the same for `W_m(A)`.
* `TauCeti.PerfAlg.isEquivalence_toDescentData_structurePresheaf`: the same for `A`.
* `TauCeti.PerfAlg.isStackFor_singleton_wittPresheaf`,
  `TauCeti.PerfAlg.isStackFor_singleton_truncatedWittPresheaf`: the case of one v-cover `A ⟶ B`.
* Instances: the pseudofunctors of finite projective modules over `A`, `W(A)` and `W_m(A)` are
  stacks for the v-topology on perfect affine schemes.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii).
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent TauCeti.finiteProjectiveOver

universe u

namespace TauCeti.PerfAlg

variable {p : ℕ} [Fact p.Prime]

section Family

variable {κ : Type} [Finite κ] {A : PerfAlg.{u} p} {B : κ → PerfAlg.{u} p} {f : ∀ k, A ⟶ B k}

private theorem preservesLimitsOfShape_rightOp_comp_spec : PreservesLimitsOfShape WalkingCospan
    ((structurePresheaf.{u} p).rightOp ⋙ Scheme.Spec) := by
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ (isPerfectFpAlgebra.{u} p).ι :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm _
  have : PreservesLimitsOfShape WalkingCospan (isPerfectFpAlgebra.{u} p).ι.op :=
    preservesLimitsOfShape_op WalkingCospan (isPerfectFpAlgebra.{u} p).ι
  exact inferInstanceAs
    (PreservesLimitsOfShape WalkingCospan ((isPerfectFpAlgebra p).ι.op ⋙ Scheme.Spec))

/-- **Descent of finite projective modules over perfect rings along v-covers.** Let `f k : A ⟶ B k`
be a finite family of maps of perfect rings of characteristic `p` such that `A → ∏ B k` is a
v-cover. Base change is an equivalence from finite projective `A`-modules to descent data of finite
projective modules along `f`. -/
theorem isEquivalence_toDescentData_structurePresheaf
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    ((finiteProjectiveOver (structurePresheaf p)).toDescentData
      fun k ↦ (f k).op).IsEquivalence := by
  have := preservesLimitsOfShape_rightOp_comp_spec (p := p)
  -- Pass to finite locally free sheaves on the spectra.
  rw [Pseudofunctor.isEquivalence_toDescentData_iff_of_isEquivalence
    (tildeTransformation (structurePresheaf p)) (fun k ↦ (f k).op) fun _ ↦ inferInstance,
    ← Pseudofunctor.isStackFor_ofArrows_iff,
    Pseudofunctor.isStackFor_toPseudofunctor_comp_ofArrows_iff,
    Pseudofunctor.isStackFor_ofArrows_iff]
  let q := (structurePresheaf.{u} p).rightOp ⋙ Scheme.Spec
  have (A : PerfAlg.{u} p) : QuasiSeparatedSpace (q.obj (op A)) :=
    inferInstanceAs (QuasiSeparatedSpace (Spec A.obj))
  have (A : PerfAlg.{u} p) : CompactSpace (q.obj (op A)) :=
    inferInstanceAs (CompactSpace (Spec A.obj))
  have (A : PerfAlg.{u} p) : (q.obj (op A)).IsPerfect p :=
    (Scheme.isPerfect_Spec_iff _).mpr ⟨A.natCast_eq_zero, A.perfectRing⟩
  exact IsVSurjective.isEquivalence_toDescentData_vectPseudofunctor p
    ((isVSurjective_specMap_iff_isVCover_pi fun k ↦ (f k).hom).mpr hf)

/-- **Descent of finite projective modules over Witt vectors along v-covers** (Bhatt–Scholze 2017,
Theorem 4.1 (ii), the affine case). Let `f k : A ⟶ B k` be a finite family of maps of perfect rings
of characteristic `p` such that `A → ∏ B k` is a v-cover. Base change is an equivalence from finite
projective `W(A)`-modules to descent data of finite projective modules over Witt vectors along
`f`. -/
theorem isEquivalence_toDescentData_wittPresheaf
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    ((finiteProjectiveOver (wittPresheaf p)).toDescentData fun k ↦ (f k).op).IsEquivalence :=
  have := isEquivalence_toDescentData_structurePresheaf hf
  (isPadicLift_wittReduction p).isEquivalence_toDescentData (glues_wittPresheaf hf)
    (glues_structurePresheaf hf) fun _ hI ↦ hf.eq_top_of_forall_map_eq_top hI

/-- **Descent of finite projective modules over truncated Witt vectors along v-covers**
(Bhatt–Scholze 2017, Theorem 4.1 (ii), the affine case). Let `f k : A ⟶ B k` be a
finite family of maps of perfect rings of characteristic `p` such that `A → ∏ B k` is a v-cover.
Base change is an equivalence from finite projective `W_m(A)`-modules to descent data of finite
projective modules over Witt vectors of length `m` along `f`. -/
theorem isEquivalence_toDescentData_truncatedWittPresheaf (m : ℕ)
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) :
    ((finiteProjectiveOver (truncatedWittPresheaf p m)).toDescentData
      fun k ↦ (f k).op).IsEquivalence := by
  obtain rfl | _ := eq_zero_or_neZero m
  · -- Witt vectors of length zero form the zero ring.
    have (Y : (PerfAlg.{u} p)ᵒᵖ) : Subsingleton ((truncatedWittPresheaf p 0).obj (op Y)) :=
      ⟨fun x y ↦ TruncatedWittVector.ext (p := p) (n := 0) fun i ↦ i.elim0⟩
    exact isEquivalence_toDescentData_of_subsingleton
  have := isEquivalence_toDescentData_structurePresheaf hf
  exact (isPadicLift_truncatedWittReduction p m).isEquivalence_toDescentData
    (glues_truncatedWittPresheaf m hf) (glues_structurePresheaf hf)
    fun _ hI ↦ hf.eq_top_of_forall_map_eq_top hI

end Family

section Stack

/-- Finite projective modules over perfect rings of characteristic `p` form a stack for the
v-topology on perfect affine schemes. -/
instance isStack_structurePresheaf :
    (finiteProjectiveOver (structurePresheaf.{u} p)).IsStack (vTopology p) :=
  (isStack_vTopology_iff _).mpr fun _ _ _ _ hf ↦ isEquivalence_toDescentData_structurePresheaf hf

/-- Finite projective modules over the Witt vectors of perfect rings of characteristic `p` form a
stack for the v-topology on perfect affine schemes. -/
instance isStack_wittPresheaf :
    (finiteProjectiveOver (wittPresheaf.{u} p)).IsStack (vTopology p) :=
  (isStack_vTopology_iff _).mpr fun _ _ _ _ hf ↦ isEquivalence_toDescentData_wittPresheaf hf

/-- Finite projective modules over the Witt vectors of length `m` of perfect rings of
characteristic `p` form a stack for the v-topology on perfect affine schemes. -/
instance isStack_truncatedWittPresheaf (m : ℕ) :
    (finiteProjectiveOver (truncatedWittPresheaf.{u} p m)).IsStack (vTopology p) :=
  (isStack_vTopology_iff _).mpr fun _ _ _ _ hf ↦
    isEquivalence_toDescentData_truncatedWittPresheaf m hf

end Stack

section Singleton

variable {A B : PerfAlg.{u} p} {f : A ⟶ B}

/-- Finite projective modules over Witt vectors satisfy effective descent along a v-cover `A ⟶ B` of
perfect rings of characteristic `p`. -/
theorem isStackFor_singleton_wittPresheaf (hf : f.hom.hom.IsVCover) :
    (finiteProjectiveOver (wittPresheaf p)).IsStackFor (.singleton f.op) :=
  Pseudofunctor.isStackFor _ _
    (generate_mem_vTopology (singleton_mem_vPrecoverage_iff.mpr hf))

/-- Finite projective modules over Witt vectors of length `m` satisfy effective descent along a
v-cover `A ⟶ B` of perfect rings of characteristic `p`. -/
theorem isStackFor_singleton_truncatedWittPresheaf (m : ℕ) (hf : f.hom.hom.IsVCover) :
    (finiteProjectiveOver (truncatedWittPresheaf p m)).IsStackFor (.singleton f.op) :=
  Pseudofunctor.isStackFor _ _
    (generate_mem_vTopology (singleton_mem_vPrecoverage_iff.mpr hf))

end Singleton

end TauCeti.PerfAlg
