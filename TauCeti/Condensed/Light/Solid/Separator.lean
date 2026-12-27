/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Projective

import Mathlib.CategoryTheory.Generator.Preadditive
import Mathlib.Data.Nat.Pairing
import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.NullSequence.Descent
import TauCeti.Condensed.Light.NullSequence.Projective
import TauCeti.Condensed.Light.NullSequence.Sections
import TauCeti.Topology.Category.LightProfinite.Approximation

/-!
# The solidified null sequence is a separator of light solid modules

A light solid module `M` admitting no nonzero map from the null-sequence module is zero
(`TauCeti.IsLightSolid.isZero_of_forall_nullSeq_hom_eq_zero`). Since the solidification of the
null-sequence module is projective and corepresents maps out of the null-sequence module, it is a
separator of the category of light solid modules (`TauCeti.isSeparator_leftAdjoint_obj_nullSeq`).
For a quotient `R` of `ℤ` this solidification is the countable product `∏_ℕ R` of discrete copies
of `R`, so `∏_ℕ R` is a separator of light solid modules (`TauCeti.isSeparator_lightSolidPi`),
besides being projective and finitely presentable. This is the generator property of the countable
product of discrete integers in Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).

The vanishing is proved section by section. Suppose that every null section of `M` over the
convergent sequence `ℕ∪{∞}` vanishes.

* A section `m` over the point is the value at `0` of the section over `ℕ∪{∞}` that is `m` at `0`
  and `0` elsewhere, which is null, so `m = 0`; hence sections over finite sets vanish.
* Let `x` be a section over a light profinite set `S`, and let `rₙ : S ⟶ S` be maps through the
  finite quotients of `S` that converge to the identity (`LightProfinite.sequenceApprox`). The
  family `y n = rₙ* x - x` is a null family over `S`, and at each finite index `n` its difference
  `y n - y (n + 1) = rₙ* x - rₙ₊₁* x` factors through a finite quotient of `S`. So the
  differences descend to a null section over `ℕ∪{∞}`, and vanish. Since `M` is solid, the null
  family `y` is determined by its differences, so `y = 0`. At `n = 0` this says that
  `x = r₀* x`, which factors through a finite set, so `x = 0`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory LightCondensed Opposite
  LightProfinite

namespace TauCeti

variable {R : Type u} [CommRing R] {M : LightCondMod R}

section Vanishing

/-- If every map out of the null-sequence module vanishes, so does every section over the
convergent sequence that vanishes at infinity. -/
private lemma eq_zero_of_map_inftyPoint_eq_zero (h : ∀ f : nullSeq R ⟶ M, f = 0)
    {v : M.obj.obj (op liftedSequence.{u})} (hv : M.obj.map inftyPoint.op v = 0) : v = 0 := by
  let e := reducedLightFreeHomEquiv R (Under.mk inftyPoint.{u}) M
  have hv' : v ∈ (M.obj.map (Under.mk inftyPoint.{u}).hom.op).hom.toAddMonoidHom.ker :=
    AddMonoidHom.mem_ker.mpr hv
  have := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv'⟩)
  rwa [h (e.symm ⟨v, hv'⟩), map_zero, eq_comm] at this

/-- If every null section over the convergent sequence vanishes, so does every section over the
point: it is the value at `0` of the section that vanishes at every other point. -/
private lemma eq_zero_of_point
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    (m : M.obj.obj (op (LightProfinite.of PUnit.{u + 1}))) : m = 0 := by
  -- Glue `m` at `0` with `0` on the image of the shift, which does not meet `0`.
  have hcov (c : liftedSequence.{u}) :
      c ∈ Set.range (CompHausLike.const (LightProfinite.of PUnit.{u + 1}) (sequencePoint 0)) ∨
        c ∈ Set.range natShift := by
    induction c using liftedSequence_cases with
    | hpoint n =>
      cases n with
      | zero => exact Or.inl ⟨PUnit.unit, rfl⟩
      | succ n => exact Or.inr ⟨sequencePoint n, natShift_apply_sequencePoint n⟩
    | hinfty => exact Or.inr ⟨sequenceInfty, natShift_apply_infty⟩
  obtain ⟨v, hv, rfl, -⟩ := exists_map_eq_of_glue (z := m) _ natShift inftyPoint_comp_natShift hcov
    (fun W f g _ ↦ by
      obtain rfl : f = g := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      rfl) fun W f g hfg ↦ LightCondMod.ext_of_isEmpty M ⟨fun w ↦ by
        have hw : sequencePoint 0 = natShift (g w) := ConcreteCategory.congr_hom hfg w
        generalize g w = c at hw
        induction c using liftedSequence_cases <;> simp at hw⟩
  rw [h v hv, map_zero]

end Vanishing

/-- If every null section over the convergent sequence vanishes, then the differences
`rₙ₊₁* x - rₙ* x` of the approximations of a section `x` through the finite quotients vanish. -/
private lemma map_sequenceApprox_eq
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    {S : LightProfinite.{u}} (x : M.obj.obj (op S)) :
    M.obj.map S.sequenceApprox.op x = M.obj.map (natShift ▷ S ≫ S.sequenceApprox).op x := by
  obtain ⟨v, hv, hvx⟩ := exists_map_levelMap_eq_sub x
  rw [h v hv, map_zero] at hvx
  exact (sub_eq_zero.mp hvx.symm).symm

/-- In a light solid module, if every null section over the convergent sequence vanishes, then
every section vanishes. -/
private lemma eq_zero_of_isLightSolid (hM : IsLightSolid M)
    (h : ∀ v : M.obj.obj (op liftedSequence.{u}), M.obj.map inftyPoint.op v = 0 → v = 0)
    {S : LightProfinite.{u}} (x : M.obj.obj (op S)) : x = 0 := by
  let A := S.sequenceApprox
  -- The null family `rₙ* x - x` of approximations of `x` has vanishing differences.
  let y := M.obj.map A.op x - M.obj.map (snd liftedSequence.{u} S).op x
  have hy : M.obj.map (inftyPoint ▷ S).op y = 0 := by
    have : inftyPoint ▷ S ≫ A = inftyPoint ▷ S ≫ snd liftedSequence.{u} S :=
      ConcreteCategory.hom_ext _ _ fun p ↦ by
        induction p using prodMk_induction with | h a s
        simp [A]
    rw [map_sub, LightCondMod.map_map, LightCondMod.map_map, this, sub_self]
  have hy0 : y = 0 := by
    refine hM.eq_of_sub_map_natShift_eq hy (map_zero _) ?_
    rw [map_zero, sub_zero, ← sub_eq_zero.mpr (map_sequenceApprox_eq h x)]
    simp only [y, A, map_sub, LightCondMod.map_map, whiskerRight_snd]
    abel
  -- At the first index, `x` agrees with its approximation through a finite quotient.
  have hx : x = M.obj.map (S.approx 0).op x := by
    have := congrArg (M.obj.map (sequenceHead S).op) hy0
    rw [map_zero, map_sub, LightCondMod.map_map, LightCondMod.map_map, sub_eq_zero] at this
    rw [show sequenceHead S ≫ snd liftedSequence.{u} S = 𝟙 S from
        ConcreteCategory.hom_ext _ _ fun s ↦ by simp [sequenceHead_apply],
      show sequenceHead S ≫ A = S.approx 0 from
        ConcreteCategory.hom_ext _ _ fun s ↦ by simp [A, sequenceHead_apply]] at this
    simpa using this.symm
  obtain ⟨g, hg⟩ := S.exists_approx_eq_proj_comp 0
  rw [hx, hg, op_comp, Functor.map_comp, ModuleCat.comp_apply,
    LightCondMod.ext_of_finite M (x := M.obj.map g.op x) (y := 0) fun _ ↦
      (eq_zero_of_point h _).trans (eq_zero_of_point h _).symm, map_zero]

/-- A light solid module admitting no nonzero map from the null-sequence module is zero. -/
theorem IsLightSolid.isZero_of_forall_nullSeq_hom_eq_zero (hM : IsLightSolid M)
    (h : ∀ f : nullSeq R ⟶ M, f = 0) : IsZero M := by
  have hx (S : LightProfinite.{u}) (x : M.obj.obj (op S)) : x = 0 :=
    eq_zero_of_isLightSolid hM (fun _ ↦ eq_zero_of_map_inftyPoint_eq_zero h) x
  refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) M
    (Functor.isZero _ fun S ↦ ?_)
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ⟨fun x y ↦ (hx S.unop x).trans (hx S.unop y).symm⟩

/-- The light solidification of the null-sequence module is a separator of light solid modules,
for every commutative ring `R`. -/
theorem isSeparator_leftAdjoint_obj_nullSeq :
    IsSeparator ((IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R)) := by
  let adj := Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι
  let e := adj.corepresentableBy (nullSeq R)
  have : Projective ((IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R)) :=
    adj.map_projective _ inferInstance
  refine (Preadditive.isSeparator_iff _).mpr fun X Y f hf ↦ ?_
  -- Every map from the solidification to the image of `f` lifts to `X`, so it vanishes after the
  -- inclusion of the image. Hence every map from the null-sequence module to the image vanishes.
  have hI : IsZero (Abelian.image f) := by
    refine IsZero.of_full_of_faithful_of_isZero (IsLightSolid (R := R)).ι _
      ((Abelian.image f).property.isZero_of_forall_nullSeq_hom_eq_zero fun g ↦ ?_)
    have hg : e.homEquiv.symm g = 0 := by
      rw [← cancel_mono (Abelian.image.ι f), zero_comp,
        ← Projective.factorThru_comp (e.homEquiv.symm g) (Abelian.factorThruImage f),
        Category.assoc, Abelian.image.fac, hf]
    rw [← e.homEquiv.apply_symm_apply g, hg, ← comp_zero (f := 𝟙 _) (Z := Abelian.image f),
      e.homEquiv_comp]
    simp
  rw [← Abelian.image.fac f, hI.eq_of_src (Abelian.image.ι f) 0, comp_zero]

/-- For a quotient `R` of `ℤ`, the countable product `∏_ℕ R` of discrete copies of `R` is a
separator of light solid modules. -/
theorem isSeparator_lightSolidPi (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsSeparator (lightSolidPi R) :=
  isSeparator_leftAdjoint_obj_nullSeq.of_iso (lightSolidificationNullSeqIso hR)

end TauCeti
