/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic

import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.IsoInvariance
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# Stacks for the v-topology: reduction to affine v-covers

Let `C_p` be the category of quasi-compact quasi-separated schemes in which `p` vanishes
(`AlgebraicGeometry.QCQSCharPScheme`), with its Zariski topology and its v-topology. This file
shows that a pseudofunctor `F` on `C_p` is a prestack, respectively a stack, for the v-topology
if and only if it is a prestack, respectively a stack, for the Zariski topology and satisfies
`F.IsPrestackFor`, respectively `F.IsStackFor`, for every single morphism `Spec B ⟶ Spec A`
induced by a v-cover `A ⟶ B` of rings in which `p` vanishes.

## Main results

* `AlgebraicGeometry.QCQSCharPScheme.isPrestack_vTopology_iff`: the characterization of
  prestacks for the v-topology of `C_p`.
* `AlgebraicGeometry.QCQSCharPScheme.isStack_vTopology_iff`: the characterization of stacks for
  the v-topology of `C_p`.

## Implementation notes

Both proofs reduce a v-covering to a single morphism of affine schemes in five steps. Let
`fᵢ : Xᵢ ⟶ Y` be a finite v-surjective family of `C_p`.

1. A v-surjective morphism between affine objects of `C_p` is, up to the isomorphisms
   `AlgebraicGeometry.QCQSCharPScheme.isoSpec` of its source and of its base, the morphism of
   spectra of a v-cover of rings. Descent is invariant under isomorphisms of arrows
   (`CategoryTheory.Pseudofunctor.IsPrestackFor.singleton_of_isIso`,
   `CategoryTheory.Pseudofunctor.IsStackFor.singleton_of_isIso`).
2. If `Y` and all the `Xᵢ` are affine, the family is the composite of the single morphism
   `∐ Xᵢ ⟶ Y` of affine schemes with the Zariski covering of `∐ Xᵢ` by the `Xᵢ`.
3. If `Y` is affine, the finite affine coverings of the `Xᵢ` refine the family to a family as
   in step 2.
4. In general, the family is pulled back to the members of a finite affine covering of `Y`.
5. A v-covering presieve contains such a family.

The prestack half only ever uses that `F` is a prestack for the Zariski topology: the auxiliary
coverings of steps 2 to 4 are Zariski coverings, and in step 4 the overlaps are handled by the
Zariski `1`-hypercover `AlgebraicGeometry.QCQSCharPScheme.affineOneHypercover`. In particular the
prestack half does not presuppose any descent property for the v-topology, which is what allows
the stack half to use the transitivity and locality lemmas for effective descent with respect to
the v-topology afterwards.

No step assumes an index type or a scheme to be nonempty. The empty family, which is a
v-covering of the empty scheme, is covered by steps 4 and 2: it is the composite of the identity
of the empty affine scheme with its empty Zariski covering.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 11.
* The Stacks Project, Section 34.9, *The fpqc topology*, Tag 022H.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Bicategory

namespace AlgebraicGeometry.QCQSCharPScheme

open CategoryTheory.Pseudofunctor

variable {p : ℕ} {F : LocallyDiscrete (QCQSCharPScheme.{u} p)ᵒᵖ ⥤ᵖ Cat.{v, w}}

/-- A morphism `f` between affine objects of `C_p` and the morphism of spectra induced by `f` on
global sections are isomorphic arrows, through the identifications of the source and of the base
of `f` with the spectra of their rings of global sections. -/
private theorem inv_isoSpec_comp {X Y : QCQSCharPScheme.{u} p} [IsAffine X.obj] [IsAffine Y.obj]
    (f : X ⟶ Y) :
    X.isoSpec.inv ≫ f =
      specMap f.hom.appTop Y.natCast_eq_zero X.natCast_eq_zero ≫ Y.isoSpec.inv :=
  (Iso.inv_comp_eq _).2 (by rw [← Category.assoc, Iso.eq_comp_inv, isoSpec_hom_naturality])

/-! ### Descent of morphisms -/

section Prestack

variable (hF : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) (hA : (p : A) = 0) (hB : (p : B) = 0),
  φ.hom.IsVCover → F.IsPrestackFor (.singleton (specMap φ hA hB)))
include hF

/-- Step 1: descent of morphisms for a v-surjective morphism between affine objects. -/
private theorem isPrestackFor_singleton_of_isAffine {X Y : QCQSCharPScheme.{u} p}
    [IsAffine X.obj] [IsAffine Y.obj] (f : X ⟶ Y) (hf : Presieve.singleton f ∈ vPrecoverage p Y) :
    F.IsPrestackFor (.singleton f) :=
  IsPrestackFor.singleton_of_isIso Y.isoSpec.inv X.isoSpec.inv (inv_isoSpec_comp f)
    (hF _ _ _ ((singleton_mem_vPrecoverage_iff_isVCover_appTop f).1 hf))

variable [F.IsPrestack (zariskiTopology p)]

/-- Step 2: descent of morphisms for a finite v-covering family of affine objects over an affine
object. -/
private theorem isPrestackFor_ofArrows_of_isAffine {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} [IsAffine Y.obj] {X : ι → QCQSCharPScheme.{u} p}
    [∀ i, IsAffine (X i).obj] (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y) :
    F.IsPrestackFor (.ofArrows X f) := by
  have hp : F.IsPrestackFor (.ofArrows (fun _ : PUnit.{1} => sigma X) fun _ => sigmaDesc f) := by
    rw [Presieve.ofArrows_pUnit]
    exact isPrestackFor_singleton_of_isAffine hF _ (singleton_sigmaDesc_mem_vPrecoverage_iff.2 hf)
  have hcomp := hp.comp (J := zariskiTopology p) (fun _ i => sigmaι X i) fun _ =>
    Precoverage.generate_mem_toGrothendieck (ofArrows_sigmaι_mem_zariskiPrecoverage X)
  simp only [sigmaι_sigmaDesc] at hcomp
  rw [← Presieve.ofArrows_comp_eq_of_surjective (a := @Sigma.snd PUnit.{1} fun _ => ι) f
    fun i => ⟨⟨⟨⟩, i⟩, rfl⟩]
  exact hcomp

/-- Step 3: descent of morphisms for a finite v-covering family over an affine object. -/
private theorem isPrestackFor_ofArrows_of_isAffine_base {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} [IsAffine Y.obj] {X : ι → QCQSCharPScheme.{u} p}
    (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y) :
    F.IsPrestackFor (.ofArrows X f) := by
  have h₁ := isPrestackFor_ofArrows_of_isAffine hF _
    (Precoverage.comp_mem_coverings f hf (fun i b => (X i).affineCover.f b)
      fun i => zariskiPrecoverage_le_vPrecoverage _ (X i).affineCover.mem₀)
  rw [← IsPrestackFor_generate_iff] at h₁ ⊢
  refine IsPrestackFor.of_le' (R₂ := Sieve.ofArrows X f) h₁ (Sieve.ofArrows_le_iff.2 fun q =>
    Sieve.downward_closed _ (Sieve.ofArrows_mk X f q.1) _) fun T g hg M N φ ψ h => ?_
  -- `g` factors through some `X i`, and the affine covering of `X i` pulls back to a Zariski
  -- covering of `T` all of whose members lie in the pullback of the refined family.
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
  refine (F.isPrestackFor _ (Precoverage.generate_mem_toGrothendieck
    ((X i).affineCover.pullback₁ a).mem₀)).hom_ext fun Z r hr => ?_
  obtain ⟨b⟩ := hr
  refine h _ ⟨_, pullback.snd a ((X i).affineCover.f b), _,
    .mk (⟨i, b⟩ : Σ i, (X i).affineCover.I₀), ?_⟩
  exact (pullback.condition_assoc _).symm

/-- Descent of morphisms for the pullback of a finite v-covering family to an affine object. -/
private theorem isPrestackFor_pullback_of_isAffine {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} {X : ι → QCQSCharPScheme.{u} p}
    (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y)
    {T : QCQSCharPScheme.{u} p} [IsAffine T.obj] (g : T ⟶ Y) :
    F.IsPrestackFor ((Sieve.generate (Presieve.ofArrows X f)).pullback g).arrows := by
  rw [← Sieve.pullbackArrows_comm, IsPrestackFor_generate_iff, ← Presieve.ofArrows_pullback]
  refine isPrestackFor_ofArrows_of_isAffine_base hF _ ?_
  rw [Presieve.ofArrows_pullback]
  exact Precoverage.pullbackArrows_mem g hf

/-- Step 4: descent of morphisms for a finite v-covering family. -/
private theorem isPrestackFor_ofArrows {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} {X : ι → QCQSCharPScheme.{u} p}
    (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y) :
    F.IsPrestackFor (.ofArrows X f) :=
  IsPrestackFor.of_pullback (J := zariskiTopology p) Y.affineOneHypercover
    (fun _ => isPrestackFor_pullback_of_isAffine hF f hf _) fun i _ k _ _ _ _ h =>
      (isPrestackFor_pullback_of_isAffine hF f hf
        (Y.affineOneHypercover.p₁ k ≫ Y.affineOneHypercover.f i)).hom_ext h

/-- Step 5: descent of morphisms for a v-covering presieve. -/
private theorem isPrestackFor_of_mem_vPrecoverage {S : QCQSCharPScheme.{u} p} {R : Presieve S}
    (hR : R ∈ vPrecoverage p S) : F.IsPrestackFor R := by
  obtain ⟨n, X, f, hfR, hf⟩ := mem_vPrecoverage_iff.1 hR
  have hmem : Presieve.ofArrows X f ∈ vPrecoverage p S := ofArrows_mem_vPrecoverage_iff.2 hf
  refine (isPrestackFor_ofArrows hF f hmem).of_le (by rintro _ _ ⟨i⟩; exact hfR i)
    fun T g _ M N φ ψ h => ?_
  -- Morphisms over `T` are determined by their restrictions to the base change of the family.
  have hmem' : Presieve.ofArrows _ (fun i => pullback.snd (f i) g) ∈ vPrecoverage p T := by
    rw [Presieve.ofArrows_pullback]
    exact Precoverage.pullbackArrows_mem g hmem
  refine (isPrestackFor_ofArrows hF _ hmem').hom_ext fun Z r hr => ?_
  obtain ⟨i⟩ := hr
  exact h _ ⟨_, pullback.fst (f i) g, f i, .mk i, pullback.condition⟩

end Prestack

/-- **Prestacks for the v-topology.** A pseudofunctor on the category `C_p` of quasi-compact
quasi-separated schemes in which `p` vanishes is a prestack for the v-topology if and only if it
is a prestack for the Zariski topology and satisfies descent of morphisms for every morphism
`Spec B ⟶ Spec A` induced by a v-cover `A ⟶ B` of rings in which `p` vanishes. -/
theorem isPrestack_vTopology_iff (F : LocallyDiscrete (QCQSCharPScheme.{u} p)ᵒᵖ ⥤ᵖ Cat.{v, w}) :
    F.IsPrestack (vTopology p) ↔ F.IsPrestack (zariskiTopology p) ∧
      ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) (hA : (p : A) = 0) (hB : (p : B) = 0),
        φ.hom.IsVCover → F.IsPrestackFor (.singleton (specMap φ hA hB)) := by
  refine ⟨fun _ => ⟨IsPrestack.of_le zariskiTopology_le_vTopology, fun φ hA hB hφ =>
    F.isPrestackFor _ (Precoverage.generate_mem_toGrothendieck
      ((singleton_specMap_mem_vPrecoverage_iff φ hA hB).2 hφ))⟩, fun ⟨_, hF⟩ => ?_⟩
  exact IsPrestack.of_precoverage fun S R hR => isPrestackFor_of_mem_vPrecoverage hF hR

/-! ### Effective descent -/

section Stack

variable (hF : ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) (hA : (p : A) = 0) (hB : (p : B) = 0),
  φ.hom.IsVCover → F.IsStackFor (.singleton (specMap φ hA hB)))
include hF

/-- Step 1: effective descent for a v-surjective morphism between affine objects. -/
private theorem isStackFor_singleton_of_isAffine {X Y : QCQSCharPScheme.{u} p}
    [IsAffine X.obj] [IsAffine Y.obj] (f : X ⟶ Y) (hf : Presieve.singleton f ∈ vPrecoverage p Y) :
    F.IsStackFor (.singleton f) :=
  IsStackFor.singleton_of_isIso Y.isoSpec.inv X.isoSpec.inv (inv_isoSpec_comp f)
    (hF _ _ _ ((singleton_mem_vPrecoverage_iff_isVCover_appTop f).1 hf))

variable [F.IsStack (zariskiTopology p)]

/-- Step 2: effective descent for a finite v-covering family of affine objects over an affine
object. -/
private theorem isStackFor_ofArrows_of_isAffine {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} [IsAffine Y.obj] {X : ι → QCQSCharPScheme.{u} p}
    [∀ i, IsAffine (X i).obj] (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y) :
    F.IsStackFor (.ofArrows X f) := by
  have hp : F.IsStackFor (.ofArrows (fun _ : PUnit.{1} => sigma X) fun _ => sigmaDesc f) := by
    rw [Presieve.ofArrows_pUnit]
    exact isStackFor_singleton_of_isAffine hF _ (singleton_sigmaDesc_mem_vPrecoverage_iff.2 hf)
  have hmem := Precoverage.generate_mem_toGrothendieck (ofArrows_sigmaι_mem_zariskiPrecoverage X)
  have hcomp := hp.comp (J := zariskiTopology p) (fun _ i => sigmaι X i) (fun _ => hmem)
    fun _ => F.isStackFor _ hmem
  simp only [sigmaι_sigmaDesc] at hcomp
  rw [← Presieve.ofArrows_comp_eq_of_surjective (a := @Sigma.snd PUnit.{1} fun _ => ι) f
    fun i => ⟨⟨⟨⟩, i⟩, rfl⟩]
  exact hcomp

variable [F.IsPrestack (vTopology p)]

/-- Step 3: effective descent for a finite v-covering family over an affine object. -/
private theorem isStackFor_ofArrows_of_isAffine_base {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} [IsAffine Y.obj] {X : ι → QCQSCharPScheme.{u} p}
    (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y) :
    F.IsStackFor (.ofArrows X f) := by
  have hmem := Precoverage.comp_mem_coverings f hf (fun i b => (X i).affineCover.f b)
    fun i => zariskiPrecoverage_le_vPrecoverage _ (X i).affineCover.mem₀
  have h₁ := isStackFor_ofArrows_of_isAffine hF _ hmem
  rw [← IsStackFor_generate_iff] at h₁ ⊢
  exact h₁.of_le' F (R' := Sieve.ofArrows X f) (Precoverage.generate_mem_toGrothendieck hmem)
    (Sieve.ofArrows_le_iff.2 fun q => Sieve.downward_closed _ (Sieve.ofArrows_mk X f q.1) _)

/-- Step 4: effective descent for a finite v-covering family. -/
private theorem isStackFor_ofArrows {ι : Type*} [Finite ι]
    {Y : QCQSCharPScheme.{u} p} {X : ι → QCQSCharPScheme.{u} p}
    (f : ∀ i, X i ⟶ Y) (hf : Presieve.ofArrows X f ∈ vPrecoverage p Y) :
    F.IsStackFor (.ofArrows X f) := by
  have hY := Precoverage.generate_mem_toGrothendieck Y.affineCover.mem₀
  refine IsStackFor.of_pullback (J := vTopology p) (Precoverage.generate_mem_toGrothendieck hf)
    (zariskiTopology_le_vTopology _ hY) (F.isStackFor _ hY) fun a => ?_
  refine isStackFor_ofArrows_of_isAffine_base hF _ ?_
  rw [Presieve.ofArrows_pullback]
  exact Precoverage.pullbackArrows_mem _ hf

/-- Step 5: effective descent for a v-covering presieve. -/
private theorem isStackFor_of_mem_vPrecoverage {S : QCQSCharPScheme.{u} p} {R : Presieve S}
    (hR : R ∈ vPrecoverage p S) : F.IsStackFor R := by
  obtain ⟨n, X, f, hfR, hf⟩ := mem_vPrecoverage_iff.1 hR
  have hmem : Presieve.ofArrows X f ∈ vPrecoverage p S := ofArrows_mem_vPrecoverage_iff.2 hf
  exact (isStackFor_ofArrows hF f hmem).of_le (J := vTopology p) F
    (Precoverage.generate_mem_toGrothendieck hmem) (by rintro _ _ ⟨i⟩; exact hfR i)

end Stack

/-- **Stacks for the v-topology.** A pseudofunctor on the category `C_p` of quasi-compact
quasi-separated schemes in which `p` vanishes is a stack for the v-topology if and only if it is
a stack for the Zariski topology and has effective descent for every morphism `Spec B ⟶ Spec A`
induced by a v-cover `A ⟶ B` of rings in which `p` vanishes. -/
theorem isStack_vTopology_iff (F : LocallyDiscrete (QCQSCharPScheme.{u} p)ᵒᵖ ⥤ᵖ Cat.{v, w}) :
    F.IsStack (vTopology p) ↔ F.IsStack (zariskiTopology p) ∧
      ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B) (hA : (p : A) = 0) (hB : (p : B) = 0),
        φ.hom.IsVCover → F.IsStackFor (.singleton (specMap φ hA hB)) := by
  refine ⟨fun _ => ⟨IsStack.of_le zariskiTopology_le_vTopology, fun φ hA hB hφ =>
    F.isStackFor _ (Precoverage.generate_mem_toGrothendieck
      ((singleton_specMap_mem_vPrecoverage_iff φ hA hB).2 hφ))⟩, fun ⟨_, hF⟩ => ?_⟩
  have : F.IsPrestack (vTopology p) := (isPrestack_vTopology_iff F).2
    ⟨inferInstance, fun φ hA hB hφ => (hF φ hA hB hφ).isPrestackFor⟩
  exact IsStack.of_precoverage fun S R hR => isStackFor_of_mem_vPrecoverage hF hR

end AlgebraicGeometry.QCQSCharPScheme
