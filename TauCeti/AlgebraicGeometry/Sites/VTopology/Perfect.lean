/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic

/-!
# The v-topology on perfect quasi-compact quasi-separated schemes

Let `p` be a prime. This file defines the category of perfect quasi-compact quasi-separated schemes
over `𝔽_p` (`AlgebraicGeometry.PerfectQCQSScheme`), the test category of Bhatt–Scholze, as a full
subcategory of schemes, and equips it with the topology induced by the v-topology of the category
`C_p` of all quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme.vTopology`).

A fibre product of perfect schemes over a perfect scheme is perfect, so the category has pullbacks,
computed in schemes. The perfection of an object of `C_p` is perfect and is a v-covering of it.
Hence the perfect schemes are a dense subsite of `C_p`, and a sieve on a perfect scheme is covering
if and only if it contains a finite v-surjective family of perfect schemes. On perfect schemes the
perfection functor is isomorphic to the identity.

## Main definitions

* `AlgebraicGeometry.Scheme.isPerfectQCQS`: the property of being perfect, quasi-compact and
  quasi-separated.
* `AlgebraicGeometry.PerfectQCQSScheme`: the category of these schemes.
* `AlgebraicGeometry.PerfectQCQSScheme.toQCQSCharPScheme`: its inclusion into `C_p`.
* `AlgebraicGeometry.PerfectQCQSScheme.perfectionIso`: perfection is isomorphic to the identity on
  perfect schemes.
* `AlgebraicGeometry.PerfectQCQSScheme.vTopology`: the v-topology on perfect schemes.

## Main results

* The inclusion into `C_p` preserves pullbacks and is cover-dense for the v-topology (instances).
* `AlgebraicGeometry.PerfectQCQSScheme.mem_vTopology_iff`: the covering sieves of the v-topology on
  perfect schemes.
* `AlgebraicGeometry.PerfectQCQSScheme.ofArrows_mem_vTopology`: a finite v-surjective family of
  perfect schemes generates a covering sieve.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1, Definition 3.1 and Section 4.
-/

public section

universe w u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme

variable (p : ℕ) [Fact p.Prime]

/-- The property of a scheme of being perfect over `𝔽_p`, quasi-compact and quasi-separated. -/
def isPerfectQCQS : ObjectProperty Scheme.{u} := fun X ↦
  CompactSpace X ∧ QuasiSeparatedSpace X ∧ X.IsPerfect p

variable {p} {X : Scheme.{u}}

theorem isPerfectQCQS_iff :
    isPerfectQCQS p X ↔ CompactSpace X ∧ QuasiSeparatedSpace X ∧ X.IsPerfect p :=
  Iff.rfl

/-- A perfect quasi-compact quasi-separated scheme is an object of `C_p`: the prime `p` vanishes on
it. -/
theorem isPerfectQCQS_le_isQCQSCharP : isPerfectQCQS.{u} p ≤ isQCQSCharP p :=
  fun _ h ↦ isQCQSCharP_iff.2 ⟨h.1, h.2.1, h.2.2.natCast_eq_zero⟩

/-- The perfection of a quasi-compact quasi-separated scheme over `𝔽_p` is perfect, quasi-compact
and quasi-separated. -/
theorem isPerfectQCQS_perfection [CompactSpace X] [QuasiSeparatedSpace X]
    (hX : (p : Γ(X, ⊤)) = 0) : isPerfectQCQS p (X.perfection p hX) :=
  have h := isQCQSCharP_iff.1 <|
    (isQCQSCharP_iff.2 ⟨‹_›, ‹_›, hX⟩).of_hom (X.fromPerfection p hX)
  ⟨h.1, h.2.1, inferInstance⟩

instance : (isPerfectQCQS.{u} p).IsClosedUnderIsomorphisms :=
  ⟨fun e hX ↦
    have := hX.2.2
    have h := isQCQSCharP_iff.1 <| (isPerfectQCQS_le_isQCQSCharP _ hX).of_hom e.inv
    ⟨h.1, h.2.1, .of_etale e.inv⟩⟩

instance : (isPerfectQCQS.{u} p).IsClosedUnderLimitsOfShape WalkingCospan :=
  .mk' <| by
    rintro _ ⟨F, hF⟩
    have h := isQCQSCharP_iff.1 <| isQCQSCharP_pullback (F.map WalkingCospan.Hom.inl)
      (F.map WalkingCospan.Hom.inr) (isPerfectQCQS_le_isQCQSCharP _ (hF .left))
      (isPerfectQCQS_le_isQCQSCharP _ (hF .right)) (isPerfectQCQS_le_isQCQSCharP _ (hF .one))
    have := (hF .left).2.2
    have := (hF .right).2.2
    have := (hF .one).2.2
    exact (isPerfectQCQS p).prop_of_iso (HasLimit.isoOfNatIso (diagramIsoCospan F)).symm
      ⟨h.1, h.2.1, inferInstance⟩

end Scheme

/-- The category of perfect quasi-compact quasi-separated schemes over `𝔽_p`, as a full subcategory
of the category of schemes. The underlying scheme of an object `X` is `X.obj` and the underlying
morphism of schemes of a morphism `f` is `f.hom`. The category has pullbacks, and they are computed
in schemes. -/
abbrev PerfectQCQSScheme (p : ℕ) [Fact p.Prime] := (Scheme.isPerfectQCQS.{u} p).FullSubcategory

namespace PerfectQCQSScheme

variable {p : ℕ} [Fact p.Prime]

instance (X : PerfectQCQSScheme.{u} p) : CompactSpace X.obj := X.property.1

instance (X : PerfectQCQSScheme.{u} p) : QuasiSeparatedSpace X.obj := X.property.2.1

instance (X : PerfectQCQSScheme.{u} p) : X.obj.IsPerfect p := X.property.2.2

variable (p) in
/-- The inclusion of the perfect schemes into the category `C_p` of quasi-compact quasi-separated
schemes over `𝔽_p`. -/
abbrev toQCQSCharPScheme : PerfectQCQSScheme.{u} p ⥤ QCQSCharPScheme.{u} p :=
  ObjectProperty.ιOfLE Scheme.isPerfectQCQS_le_isQCQSCharP

instance : PreservesLimitsOfShape WalkingCospan (toQCQSCharPScheme.{u} p) :=
  have : PreservesLimitsOfShape WalkingCospan
      (toQCQSCharPScheme.{u} p ⋙ (Scheme.isQCQSCharP p).ι) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Scheme.isPerfectQCQS p).ι)
  preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.isQCQSCharP p).ι

variable (p) in
/-- On perfect schemes the perfection functor is isomorphic to the identity: the structure morphism
`X^perf ⟶ X` of the perfection of a perfect scheme `X` is an isomorphism. -/
noncomputable def perfectionIso :
    toQCQSCharPScheme.{u} p ⋙ QCQSCharPScheme.perfection p ≅ (Scheme.isPerfectQCQS p).ι :=
  NatIso.ofComponents
    (fun X ↦ (asIso (X.obj.fromPerfection p Scheme.IsPerfect.natCast_eq_zero) :))
    fun f ↦ f.hom.perfection_fromPerfection p _ _

/-- The components of `perfectionIso` are the structure morphisms of the perfections. -/
@[simp]
theorem perfectionIso_hom_app (X : PerfectQCQSScheme.{u} p) :
    (perfectionIso p).hom.app X =
      X.obj.fromPerfection p ((toQCQSCharPScheme p).obj X).natCast_eq_zero :=
  (rfl)

/-- Every object of `C_p` has a v-covering by a perfect scheme, its perfection. -/
instance : (toQCQSCharPScheme.{u} p).IsCoverDense (QCQSCharPScheme.vTopology p) :=
  Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _ fun X ↦ by
    let f : (toQCQSCharPScheme p).obj ⟨_, Scheme.isPerfectQCQS_perfection X.natCast_eq_zero⟩ ⟶ X :=
      ObjectProperty.homMk (X.obj.fromPerfection p X.natCast_eq_zero)
    have : UniversallyClosed f.hom :=
      inferInstanceAs (UniversallyClosed (X.obj.fromPerfection p X.natCast_eq_zero))
    exact ⟨_, f, Precoverage.generate_mem_toGrothendieck <|
      QCQSCharPScheme.singleton_mem_vPrecoverage_iff.2 <| .of_universallyClosed fun x ↦
        ⟨⟨⟩, (X.obj.fromPerfection p X.natCast_eq_zero).surjective x⟩⟩

variable (p) in
/-- The v-topology on perfect quasi-compact quasi-separated schemes over `𝔽_p`: the topology induced
by the v-topology of `C_p`. Its covering sieves are described by
`AlgebraicGeometry.PerfectQCQSScheme.mem_vTopology_iff`. -/
abbrev vTopology : GrothendieckTopology (PerfectQCQSScheme.{u} p) :=
  (toQCQSCharPScheme.{u} p).inducedTopology (QCQSCharPScheme.vTopology p)

/-- A sieve on a perfect scheme is covering for the v-topology if and only if it contains a finite
v-surjective family of perfect schemes. -/
theorem mem_vTopology_iff {S : PerfectQCQSScheme.{u} p} {R : Sieve S} :
    R ∈ vTopology p S ↔ ∃ (n : ℕ) (X : Fin n → PerfectQCQSScheme.{u} p) (f : ∀ i, X i ⟶ S),
      (∀ i, R (f i)) ∧ IsVSurjective fun i ↦ (f i).hom := by
  refine (Functor.mem_inducedTopology_iff_of_isCoverDense _ _ R).trans
    (QCQSCharPScheme.mem_vTopology_iff.trans ?_)
  refine ⟨fun ⟨n, X, f, hR, hf⟩ ↦ ?_, fun ⟨n, X, f, hR, hf⟩ ↦
    ⟨n, _, fun i ↦ (toQCQSCharPScheme p).map (f i), fun i ↦ Sieve.image_mem_functorPushforward _ _
      (hR i), hf⟩⟩
  choose Z g h hg hfg using hR
  exact ⟨n, Z, g, hg, hf.of_refinement fun i ↦ ⟨i, (h i).hom,
    congrArg InducedCategory.Hom.hom (hfg i).symm⟩⟩

/-- The sieve generated by a v-surjective family of perfect schemes indexed by a finite type is
covering for the v-topology. -/
theorem ofArrows_mem_vTopology {κ : Type w} [Finite κ] {S : PerfectQCQSScheme.{u} p}
    {X : κ → PerfectQCQSScheme.{u} p} (f : ∀ k, X k ⟶ S)
    (hf : IsVSurjective fun k ↦ (f k).hom) : Sieve.ofArrows X f ∈ vTopology p S := by
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
  exact QCQSCharPScheme.mem_vTopology_of_isVSurjective
    (fun k ↦ (toQCQSCharPScheme p).map (f k))
    (fun k ↦ Sieve.image_mem_functorPushforward _ _ (Sieve.ofArrows_mk X f k)) hf

end PerfectQCQSScheme

end AlgebraicGeometry
