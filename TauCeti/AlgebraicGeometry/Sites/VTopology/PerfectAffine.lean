/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.Algebra.Category.Ring.PerfAlg
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.RingTheory.RingHom.VCover
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# The v-topology on perfect affine schemes

Let `p` be a prime. The opposite of the category `TauCeti.PerfAlg p` of perfect rings in which
`p = 0` is the category of perfect affine schemes of characteristic `p`. We give it the v-topology,
whose covering families are the families which contain a finite family `A ⟶ B i` with `A → ∏ B i` a
v-cover. Equivalently, they are the families which are v-coverings of schemes after applying `Spec`.

A pseudofunctor is a stack for this topology if and only if it has effective descent for these
finite families. The fpqc topology on the same category is `TauCeti.perfectFpqcTopology`.

## Main definitions

* `TauCeti.PerfAlg.spec`: the functor from perfect affine schemes to quasi-compact quasi-separated
  schemes in which `p` vanishes. It preserves pullbacks.
* `TauCeti.PerfAlg.vPrecoverage`, `TauCeti.PerfAlg.vTopology`: the covering families and the
  topology they generate.

## Main statements

* `TauCeti.PerfAlg.ofArrows_mem_vPrecoverage_iff`: a finite family is a covering if and only if
  `A → ∏ B i` is a v-cover.
* `TauCeti.PerfAlg.mem_vTopology_iff`: the covering sieves.
* `TauCeti.PerfAlg.isStack_vTopology_iff`: the characterization of stacks.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 2.1 and Section 4.
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry Bicategory

universe u v w

namespace TauCeti.PerfAlg

variable {p : ℕ}

/-- The spectrum of a perfect ring in which `p = 0` is a quasi-compact quasi-separated scheme in
which `p` vanishes. -/
theorem isQCQSCharP_Spec (A : PerfAlg.{u} p) : Scheme.isQCQSCharP p (Spec A.obj) := by
  refine Scheme.isQCQSCharP_iff.mpr ⟨inferInstance, inferInstance, ?_⟩
  rw [← map_natCast (Scheme.ΓSpecIso A.obj).inv.hom, A.natCast_eq_zero, map_zero]

variable (p) in
/-- The functor `Spec` from perfect affine schemes of characteristic `p` to quasi-compact
quasi-separated schemes in which `p` vanishes. -/
-- The body is exposed so that its values are seen to be spectra.
@[expose]
noncomputable def spec : (PerfAlg.{u} p)ᵒᵖ ⥤ QCQSCharPScheme.{u} p :=
  (Scheme.isQCQSCharP p).lift ((isPerfectFpAlgebra p).ι.op ⋙ Scheme.Spec) fun A ↦
    A.unop.isQCQSCharP_Spec

instance [Fact p.Prime] : PreservesLimitsOfShape WalkingCospan (spec.{u} p) := by
  have : PreservesColimitsOfShape WalkingCospanᵒᵖ (isPerfectFpAlgebra.{u} p).ι :=
    preservesColimitsOfShape_of_equiv walkingCospanOpEquiv.symm _
  have := preservesLimitsOfShape_op WalkingCospan (isPerfectFpAlgebra.{u} p).ι
  have : PreservesLimitsOfShape WalkingCospan (spec p ⋙ (Scheme.isQCQSCharP p).ι) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan
      ((isPerfectFpAlgebra.{u} p).ι.op ⋙ Scheme.Spec))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.isQCQSCharP p).ι

variable (p) in
/-- The v-covering families of perfect affine schemes of characteristic `p`: the families which
become v-coverings of schemes after applying `Spec`. -/
noncomputable def vPrecoverage : Precoverage (PerfAlg.{u} p)ᵒᵖ :=
  (QCQSCharPScheme.vPrecoverage p).comap (spec p)

instance : (vPrecoverage.{u} p).HasIsos := by
  unfold vPrecoverage
  infer_instance

instance : (vPrecoverage.{u} p).IsStableUnderComposition := by
  unfold vPrecoverage
  infer_instance

instance [Fact p.Prime] : (vPrecoverage.{u} p).IsStableUnderBaseChange := by
  unfold vPrecoverage
  infer_instance

/-- A finite family `f k : A ⟶ B k` of maps of perfect rings is a v-covering of perfect affine
schemes if and only if `A → ∏ B k` is a v-cover. -/
theorem ofArrows_mem_vPrecoverage_iff {κ : Type} [Finite κ] {A : PerfAlg.{u} p}
    {B : κ → PerfAlg.{u} p} (f : ∀ k, A ⟶ B k) :
    Presieve.ofArrows (fun k ↦ op (B k)) (fun k ↦ (f k).op) ∈ vPrecoverage p (op A) ↔
      (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover := by
  rw [vPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
    QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff]
  exact isVSurjective_specMap_iff_isVCover_pi fun k ↦ (f k).hom

/-- A single map `f : A ⟶ B` of perfect rings is a v-covering of perfect affine schemes if and only
if it is a v-cover. -/
@[simp]
theorem singleton_mem_vPrecoverage_iff {A B : PerfAlg.{u} p} {f : A ⟶ B} :
    Presieve.singleton f.op ∈ vPrecoverage p (op A) ↔ f.hom.hom.IsVCover := by
  rw [vPrecoverage, Precoverage.mem_comap_iff, Presieve.map_singleton,
    QCQSCharPScheme.singleton_mem_vPrecoverage_iff]
  exact isVSurjective_specMap_iff f.hom

/-- A presieve on a perfect affine scheme is a v-covering if and only if it contains a finite family
`f i : A ⟶ B i` with `A → ∏ B i` a v-cover. -/
theorem mem_vPrecoverage_iff {A : (PerfAlg.{u} p)ᵒᵖ} {R : Presieve A} :
    R ∈ vPrecoverage p A ↔ ∃ (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A.unop ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover ∧ ∀ i, R (f i).op := by
  refine ⟨fun h ↦ ?_, fun ⟨n, B, f, hf, hR⟩ ↦ ?_⟩
  · obtain ⟨ι, Y, g, rfl⟩ := R.exists_eq_ofArrows
    rw [vPrecoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      QCQSCharPScheme.ofArrows_mem_vPrecoverage_iff_exists] at h
    obtain ⟨n, i, hi⟩ := h
    exact ⟨n, _, fun k ↦ (g (i k)).unop,
      (isVSurjective_specMap_iff_isVCover_pi fun k ↦ (g (i k)).unop.hom).mp hi, fun k ↦ ⟨i k⟩⟩
  · have hle : Presieve.ofArrows (fun i ↦ op (B i)) (fun i ↦ (f i).op) ≤ R := by
      rintro _ _ ⟨i⟩
      exact hR i
    exact QCQSCharPScheme.mem_vPrecoverage_of_le (Presieve.map_monotone hle)
      ((ofArrows_mem_vPrecoverage_iff f).mpr hf)

variable (p) in
/-- The v-topology on perfect affine schemes of characteristic `p`, generated by the covering
families of `TauCeti.PerfAlg.vPrecoverage`. -/
noncomputable def vTopology : GrothendieckTopology (PerfAlg.{u} p)ᵒᵖ :=
  (vPrecoverage p).toGrothendieck

/-- A covering family generates a covering sieve of the v-topology on perfect affine schemes. -/
theorem generate_mem_vTopology {A : (PerfAlg.{u} p)ᵒᵖ} {R : Presieve A}
    (hR : R ∈ vPrecoverage p A) : Sieve.generate R ∈ vTopology p A :=
  Precoverage.generate_mem_toGrothendieck hR

/-- **Covering sieves of the v-topology on perfect affine schemes.** A sieve covers if and only if
it contains a finite family `f i : A ⟶ B i` with `A → ∏ B i` a v-cover. -/
theorem mem_vTopology_iff [Fact p.Prime] {A : (PerfAlg.{u} p)ᵒᵖ} {S : Sieve A} :
    S ∈ vTopology p A ↔ ∃ (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A.unop ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover ∧ ∀ i, S (f i).op := by
  rw [vTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  refine ⟨fun ⟨R, hR, hle⟩ ↦ ?_, fun h ↦ ⟨S.arrows, mem_vPrecoverage_iff.mpr h, le_rfl⟩⟩
  obtain ⟨n, B, f, hf, h⟩ := mem_vPrecoverage_iff.mp hR
  exact ⟨n, B, f, hf, fun i ↦ hle _ _ (h i)⟩

section Stack

variable [Fact p.Prime] (F : LocallyDiscrete (PerfAlg.{u} p)ᵒᵖᵒᵖ ⥤ᵖ Cat.{v, w})

/-- Effective descent for finite v-covers implies descent of morphisms for all v-covering families.
-/
private theorem isPrestack_vTopology_of_forall
    (hF : ∀ (A : PerfAlg.{u} p) (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover →
        F.IsStackFor (.ofArrows _ fun i ↦ (f i).op)) : F.IsPrestack (vTopology p) :=
  .of_precoverage fun S R hR ↦ by
    obtain ⟨n, B, f, hf, hfR⟩ := mem_vPrecoverage_iff.mp hR
    refine (hF _ n B f hf).isPrestackFor.of_le (by rintro _ _ ⟨i⟩; exact hfR i)
      fun T g _ M N φ ψ h ↦ ?_
    -- Morphisms over `T` are determined by their restrictions to the base change of the family.
    have hmem : Presieve.ofArrows _ (fun i ↦ pullback.snd (f i).op g) ∈ vPrecoverage p T := by
      rw [Presieve.ofArrows_pullback]
      exact Precoverage.pullbackArrows_mem g ((ofArrows_mem_vPrecoverage_iff f).mpr hf)
    have hg := (ofArrows_mem_vPrecoverage_iff fun i ↦ (pullback.snd (f i).op g).unop).mp hmem
    refine (hF T.unop n _ _ hg).isPrestackFor.hom_ext fun Z r hr ↦ ?_
    obtain ⟨i⟩ := hr
    exact h _ ⟨_, pullback.fst (f i).op g, (f i).op, .mk i, pullback.condition⟩

/-- **Stacks for the v-topology on perfect affine schemes.** A pseudofunctor is a stack if and only
if for every finite family `f i : A ⟶ B i` of maps of perfect rings with `A → ∏ B i` a v-cover, the
functor from its value at `A` to descent data along `f` is an equivalence. -/
theorem isStack_vTopology_iff : F.IsStack (vTopology p) ↔
    ∀ (A : PerfAlg.{u} p) (n : ℕ) (B : Fin n → PerfAlg.{u} p) (f : ∀ i, A ⟶ B i),
      (RingHom.pi fun i ↦ (f i).hom.hom).IsVCover →
        (F.toDescentData fun i ↦ (f i).op).IsEquivalence := by
  simp_rw [← Pseudofunctor.isStackFor_ofArrows_iff]
  refine ⟨fun _ A n B f hf ↦ F.isStackFor _ (generate_mem_vTopology
    ((ofArrows_mem_vPrecoverage_iff f).mpr hf)), fun hF ↦ ?_⟩
  have := isPrestack_vTopology_of_forall F hF
  refine .of_precoverage fun S R hR ↦ ?_
  obtain ⟨n, B, f, hf, hfR⟩ := mem_vPrecoverage_iff.mp hR
  exact (hF _ n B f hf).of_le (J := vTopology p) F
    (generate_mem_vTopology ((ofArrows_mem_vPrecoverage_iff f).mpr hf))
    (by rintro _ _ ⟨i⟩; exact hfR i)

end Stack

end TauCeti.PerfAlg
