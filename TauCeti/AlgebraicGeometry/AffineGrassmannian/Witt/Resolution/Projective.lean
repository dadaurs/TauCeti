/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Truncation
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.ExteriorPower
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.AffineHom
import TauCeti.AlgebraicGeometry.Grassmannian.Perfect.Projective
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import TauCeti.RingTheory.Perfect.PointModule.PullbackExteriorPower

/-!
# The Demazure resolution is the perfection of a smooth projective scheme

Let `p` be a prime and `μ : Fin n → ℕ`. The Demazure resolution of the Schubert bound `Gr_{≤μ}` of
the Witt vector affine Grassmannian of `GL_n` is a functor on perfect rings with `p = 0`, whose
points are chains `c 0 ⊇ c 1 ⊇ ⋯ ⊇ c h`, `h = sup μ`, of lattices with graded pieces
`c i ⧸ c (i + 1)` of rank `#{j | i < μ j}` (`TauCeti.AffineGrassmannian.demazureResolution`). This
file proves that it is represented by the perfection of a smooth projective scheme over `𝔽_p`, and
that a product of positive powers of the line bundles `det(c i ⧸ c (i + 1))`, `i < h`, is ample.

The proof is by induction on `h`. If `h = 0`, there is one chain over every ring, and the resolution
is represented by `Spec 𝔽_p`. The resolution of type `μ` with `sup μ ≤ h + 1` is a Grassmannian
bundle over the resolution whose type has the parts `min (μ j) h`, with universal quotient
`c h ⧸ c (h + 1)` (`TauCeti.AffineGrassmannian.exists_isUniversalQuotient_demazureGraded`). By
`TauCeti.PointModule.IsUniversalQuotient.exists_isProjectiveOver_iso_perfectPoints` it is again
represented by the perfection of a smooth projective scheme, and the determinant of the universal
quotient is ample after a twist by a power of the pullback of an ample line bundle.

## Main result

* `TauCeti.AffineGrassmannian.exists_isProjectiveOver_iso_demazureResolution`: the Demazure
  resolution is the perfection of a smooth projective scheme, and a product of positive powers of
  the determinants of the graded pieces is ample.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4, Proposition 8.6 and Lemma 8.9 (i).
-/

public section

open CategoryTheory Finset AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Let `P` be a line bundle on `Y` and `g : Y' ⟶ Y`. If maps of functors `η'` to the points of `Y'`
and `π`, `η` to those of `Y` form a commutative square, then the module of points of `g^* P` pulled
back along `η'` is the pullback along `π` of that of `P` pulled back along `η`. -/
private theorem nonempty_pullback_invertibleSheaf_pullback_iso {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
    {F F' : PerfAlg.{u} p ⥤ Type u} {π : F' ⟶ F} {η : F ⟶ perfectPoints p Y}
    {η' : F' ⟶ perfectPoints p Y'} (h : π ≫ η = η' ≫ perfectPointsMap p g) (P : InvertibleSheaf Y) :
    Nonempty ((PointModule.pullback η').obj ((pointModuleFunctor p Y').obj
      ((InvertibleSheaf.pullback g).obj P).obj) ≅
        (PointModule.pullback π).obj ((PointModule.pullback η).obj
          ((pointModuleFunctor p Y).obj P.obj))) := by
  let i : (pointModuleFunctor p Y').obj ((InvertibleSheaf.pullback g).obj P).obj ≅
      (PointModule.pullback (perfectPointsMap p g)).obj ((pointModuleFunctor p Y).obj P.obj) :=
    (pointModuleFunctor p Y').mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj g P)) ≪≫
      ((pointModuleFunctorPullbackIso p g).app P.obj).symm
  let N := (pointModuleFunctor p Y).obj P.obj
  let i₁ : (PointModule.pullback (η' ≫ perfectPointsMap p g)).obj N ≅ (PointModule.pullback η').obj
      ((PointModule.pullback (perfectPointsMap p g)).obj N) := (PointModule.pullbackComp _ _).app N
  let i₂ : (PointModule.pullback (π ≫ η)).obj N ≅
      (PointModule.pullback (η' ≫ perfectPointsMap p g)).obj N := eqToIso (by rw [h])
  exact ⟨(PointModule.pullback η').mapIso i ≪≫ i₁.symm ≪≫ i₂.symm ≪≫
    (PointModule.pullbackComp π η).app N⟩

/-- If `F` is represented by a perfect scheme `Y`, then the determinant of a vector bundle on `F`
corresponds to a line bundle on `Y`. -/
private theorem exists_invertibleSheaf_iso_exteriorPower {Y : Scheme.{u}} [Y.IsPerfect p]
    {F : PerfAlg.{u} p ⥤ Type u} (e : F ≅ perfectPoints p Y) {M : PointModule F} {r : ℕ}
    (hM : M.IsVectorBundle r) :
    ∃ P : InvertibleSheaf Y, Nonempty ((PointModule.pullback e.hom).obj
      ((pointModuleFunctor p Y).obj P.obj) ≅
        (PresheafOfModulesOfCommRing.exteriorPower r).obj M) := by
  obtain ⟨E, hE, ⟨α⟩⟩ := exists_pointModuleFunctor_iso _ (hM.pullback e.inv)
  let d : E.det.obj ≅ (Modules.exteriorPower r).obj E.obj :=
    eqToIso (FiniteLocallyFreeSheaf.det_obj E) ≪≫ (locallyConstantExteriorPowerIso E.rank hE).app _
  -- The pullback of `M` along `e.inv` and then `e.hom` is its pullback along the identity, which
  -- has the same values and transition maps as `M`.
  let β : (PointModule.pullback e.hom).obj ((PointModule.pullback e.inv).obj M) ≅ M :=
    ((PointModule.pullbackComp e.hom e.inv).app M).symm ≪≫
      eqToIso (congrArg (fun η ↦ (PointModule.pullback η).obj M) e.hom_inv_id) ≪≫ Iso.refl _
  exact ⟨E.det, ⟨(PointModule.pullback e.hom).mapIso ((pointModuleFunctor p Y).mapIso d ≪≫
    pointModuleExteriorPowerIso p E.obj r) ≪≫ PointModule.pullbackExteriorPowerIso _ _ r ≪≫
      (PresheafOfModulesOfCommRing.exteriorPower r).mapIso
        ((PointModule.pullback e.hom).mapIso α ≪≫ β)⟩⟩

namespace AffineGrassmannian

variable {n : ℕ} {μ : Fin n → ℕ}

/-- The resolution of type `μ` is represented by the perfection of a smooth projective scheme over
`𝔽_p`, on which a product of positive powers of the determinants of the first `k` graded pieces is
ample. -/
private def HasProjectiveModel (p : ℕ) [Fact p.Prime] (μ : Fin n → ℕ) (k : ℕ) : Prop :=
  ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
    (_ : Smooth (X ↘ Spec (.of (Fp.{u} p))))
    (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
    (P : ℕ → InvertibleSheaf (X.perfection p hX)) (a : ℕ → ℕ),
    (∀ i, 0 < a i) ∧
    (∀ i < k, Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj (P i).obj) ≅
      demazureGradedDet p μ i)) ∧
    (∏ i ∈ range k, LineBundleClass.mk (P i) ^ a i).IsAmple

/-- The perfection of `Spec 𝔽_p` has exactly one point over every perfect ring. -/
private theorem nonempty_unique_perfectPoints {hX : (p : Γ(Spec (.of (Fp.{u} p)), ⊤)) = 0}
    (A : PerfAlg.{u} p) :
    Nonempty (Unique ((perfectPoints p ((Spec (.of (Fp p))).perfection p hX)).obj A)) := by
  let f := (Spec A.obj).toSpecZMod (PerfAlg.isPerfect_Spec A).natCast_eq_zero
  let : Unique (Spec A.obj ⟶ Spec (.of (Fp.{u} p))) := ⟨⟨f⟩, fun g ↦ Subsingleton.elim g f⟩
  exact ⟨(Equiv.ofBijective _ (Scheme.bijective_comp_fromPerfection (T := Spec A.obj))).unique⟩

/-- If `sup μ = 0`, then there is exactly one chain of type `μ` over every perfect ring, the
constant chain. -/
private theorem nonempty_unique_demazureResolution (hμ : univ.sup μ ≤ 0) (A : PerfAlg.{u} p) :
    Nonempty (Unique ((demazureResolution p n μ).obj A)) := by
  have hμ' (j) : μ j = 0 := Nat.le_zero.mp ((le_sup (mem_univ j)).trans hμ)
  refine ⟨⟨⟨fun _ ↦ ProjectiveLattice.standard _ _ _, rfl, fun i ↦ by simp [hμ']⟩⟩, fun c ↦ ?_⟩
  refine Subtype.ext (funext fun i ↦ ?_)
  exact (c.property.2.eq_of_sup_le (hμ.trans i.zero_le)).trans
    ((c.property.2.eq_of_sup_le hμ).symm.trans c.property.1)

/-- If `sup μ = 0`, then the resolution is represented by `Spec 𝔽_p`. -/
private theorem hasProjectiveModel_zero (hμ : univ.sup μ ≤ 0) :
    HasProjectiveModel.{u} p μ 0 := by
  let X : Scheme.{u} := Spec (.of (Fp.{u} p))
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.natCast_spec_eq_zero (.of (Fp.{u} p))
  let : X.Over (Spec (.of (Fp.{u} p))) := ⟨𝟙 _⟩
  have : IsProper (X ↘ Spec (.of (Fp.{u} p))) := inferInstanceAs (IsProper (𝟙 X))
  have : IsAffine (X.perfection p hX) := (Scheme.isAffine_perfection_iff X p hX).mpr inferInstance
  let h₁ (A : PerfAlg.{u} p) := (nonempty_unique_demazureResolution hμ A).some
  let h₂ (A : PerfAlg.{u} p) := (nonempty_unique_perfectPoints (hX := hX) A).some
  let e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX) :=
    NatIso.ofComponents (fun A ↦ (@Equiv.ofUnique _ _ (h₁ A) (h₂ A)).toIso) fun {A B} f ↦ by
      ext c
      exact (h₂ B).instSubsingleton.elim _ _
  exact ⟨X, _, .of_isAmple _ (LineBundleClass.isAmple_of_isAffine 1),
    inferInstanceAs (Smooth (𝟙 X)), hX, e,
    fun _ ↦ InvertibleSheaf.trivial _, fun _ ↦ 1, fun _ ↦ Nat.one_pos,
    fun i hi ↦ (Nat.not_lt_zero i hi).elim, LineBundleClass.isAmple_of_isAffine _⟩

/-- **The induction step.** The resolution of type `μ`, `sup μ ≤ k + 1`, is a Grassmannian bundle
over the resolution of the type with parts `min (μ j) k`. -/
private theorem HasProjectiveModel.succ {k : ℕ} (hμ : univ.sup μ ≤ k + 1)
    (h : HasProjectiveModel.{u} p (fun j ↦ min (μ j) k) k) :
    HasProjectiveModel.{u} p μ (k + 1) := by
  obtain ⟨X, _, _, hs, hX, e, P, a, ha, hP, hample⟩ := h
  obtain ⟨q, hq⟩ := exists_isUniversalQuotient_demazureGraded.{u} (p := p) μ k hμ
  obtain ⟨X', _, _, hX', e', g, Q, hs', he', hQ, hj⟩ :=
    hq.exists_isProjectiveOver_iso_perfectPoints (Fp.{u} p)
      (isVectorBundle_latticeReduction.pullback _) e
  obtain ⟨j, hj, hQj⟩ := hj _ hample
  refine ⟨X', _, ‹_›, hs' hs, hX', e',
    fun i ↦ if i < k then (InvertibleSheaf.pullback g).obj (P i) else Q,
    fun i ↦ if i < k then j * a i else 1, fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Nat.mul_pos hj (ha i), Nat.one_pos]
  · obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
    · obtain ⟨α⟩ := hP i hi
      obtain ⟨β⟩ := nonempty_pullback_demazureGradedDet_iso (p := p) μ hi
      obtain ⟨γ⟩ := nonempty_pullback_invertibleSheaf_pullback_iso g he' (P i)
      simpa [hi] using ⟨γ ≪≫ (PointModule.pullback _).mapIso α ≪≫ β⟩
    · simpa using hQ
  · convert hQj using 1
    simp only [prod_range_succ, lt_irrefl, ← LineBundleClass.pullbackHom_apply, map_prod, map_pow,
      ← prod_pow, ← pow_mul, ite_false, pow_one]
    refine congrArg (· * _) (prod_congr rfl fun i hi ↦ ?_)
    simp [mem_range.mp hi, mul_comm]

/-- **The Demazure resolution is the perfection of a smooth projective scheme.** The functor of
Demazure chains `c 0 ⊇ c 1 ⊇ ⋯` of type `μ` which start at the standard lattice is represented by
the perfection of a smooth projective scheme `X` over `𝔽_p`. Let `P i` be the line bundle on
`X^perf` which corresponds to the determinant of the `i`-th graded piece `c i ⧸ c (i + 1)`. Then a
product of positive powers of the `P i`, `i < sup μ`, is ample. For `i ≥ sup μ` the graded piece is
zero. -/
theorem exists_isProjectiveOver_iso_demazureResolution (p : ℕ) [Fact p.Prime] (μ : Fin n → ℕ) :
    ∃ (X : Scheme.{u}) (_ : X.Over (Spec (.of (Fp.{u} p)))) (_ : X.IsProjectiveOver (Fp.{u} p))
      (hX : (p : Γ(X, ⊤)) = 0) (e : demazureResolution p n μ ≅ perfectPoints p (X.perfection p hX))
      (P : ℕ → InvertibleSheaf (X.perfection p hX)) (a : ℕ → ℕ),
      (Smooth (X ↘ Spec (.of (Fp.{u} p))) ∧ ∀ i, 0 < a i) ∧
      (∀ i, Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p _).obj (P i).obj) ≅
        demazureGradedDet p μ i)) ∧
      (∏ i ∈ range (univ.sup μ), LineBundleClass.mk (P i) ^ a i).IsAmple := by
  have key (k : ℕ) : ∀ μ : Fin n → ℕ, univ.sup μ ≤ k → HasProjectiveModel.{u} p μ k := by
    induction k with
    | zero => exact fun _ ↦ hasProjectiveModel_zero
    | succ k ih => exact fun μ hμ ↦ .succ hμ (ih _ (Finset.sup_le fun _ _ ↦ min_le_right _ _))
  obtain ⟨X, _, _, hs, hX, e, P, a, ha, hP, hample⟩ := key _ μ le_rfl
  choose Q hQ using fun i ↦
    exists_invertibleSheaf_iso_exteriorPower e (isVectorBundle_demazureGraded (p := p) μ i)
  refine ⟨X, _, ‹_›, hX, e, fun i ↦ if i < univ.sup μ then P i else Q i, a, ⟨hs, ha⟩,
    fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hP i hi, hQ i]
  · convert hample using 1
    exact prod_congr rfl fun i hi ↦ by simp [mem_range.mp hi]

end AffineGrassmannian

end TauCeti
