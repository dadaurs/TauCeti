/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
public import TauCeti.RingTheory.Perfect.PointModule.UniversalQuotient
import TauCeti.Algebra.Module.LinearMap.Semilinear.Surjective
import TauCeti.Algebra.Module.ProjectiveLattice.DemazureChain.Snoc
import TauCeti.RingTheory.Perfect.PointModule.Hom
import TauCeti.RingTheory.Perfect.PointModule.PullbackExteriorPower

/-!
# The Demazure resolution as an iterated Grassmannian bundle

Let `p` be a prime and `μ : Fin n → ℕ`. The points of the Demazure resolution of type `μ` are chains
`c 0 ⊇ c 1 ⊇ ⋯` of lattices (`TauCeti.AffineGrassmannian.demazureResolution`). Omitting the steps
after `c k` gives a map to the Demazure resolution whose type has the parts `min (μ j) k`
(`TauCeti.AffineGrassmannian.demazureResolutionTruncation`). It does not change the first `k` graded
pieces `c i ⧸ c (i + 1)`.

If `sup μ ≤ k + 1`, then only one step is omitted, the modification `c (k + 1)` of `c k` of rank
`#{j | k < μ j}`. Such modifications are the quotients of this rank of `c k ⧸ p (c k)`. So the
resolution of type `μ` is the functor of quotients of the vector bundle `c ↦ c k ⧸ p (c k)` on the
truncated resolution, and the last graded piece `c k ⧸ c (k + 1)` is the universal quotient. This is
the inductive construction of the resolution by Bhatt and Scholze.

## Main definitions

* `TauCeti.AffineGrassmannian.demazureResolutionTruncation μ k`: the map which omits the steps
  of a chain after the `k`-th lattice.

## Main results

* `TauCeti.AffineGrassmannian.nonempty_pullback_demazureGraded_iso`,
  `TauCeti.AffineGrassmannian.nonempty_pullback_demazureGradedDet_iso`: the first `k` graded pieces
  and their determinants are the pullbacks of those on the truncated resolution.
* `TauCeti.AffineGrassmannian.exists_isUniversalQuotient_demazureGraded`: the last graded piece is a
  universal quotient.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.4 and the proof of Proposition 8.6.
-/

public section

open CategoryTheory Finset

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ ν : Fin n → ℕ} {k : ℕ} {A : PerfAlg.{u} p}

local notation "𝕎" => WittVector p

/-! ### The truncation -/

/-- **The truncation of Demazure chains.** The map from the Demazure resolution of type `μ` to that
of the type with parts `min (μ j) k` which sends `c 0 ⊇ c 1 ⊇ ⋯` to `c 0 ⊇ ⋯ ⊇ c k`, continued
constantly. -/
noncomputable def demazureResolutionTruncation (μ : Fin n → ℕ) (k : ℕ) :
    demazureResolution.{u} p n μ ⟶ demazureResolution p n fun j ↦ min (μ j) k where
  app A := ↾fun c ↦ ⟨fun i ↦ c.val (min i k), by simpa using c.property.1, c.property.2.truncate k⟩

/-- The `i`-th lattice of the truncation at `k` of a chain is its `min i k`-th lattice. -/
@[simp]
theorem demazureResolutionTruncation_app_apply_coe (μ : Fin n → ℕ) (k : ℕ)
    (c : (demazureResolution p n μ).obj A) (i : ℕ) :
    dsimp% ((demazureResolutionTruncation μ k).app A c).val i = c.val (min i k) :=
  (rfl)

/-- If `sup μ ≤ k + 1`, a chain of type `μ` is determined by its truncation at `k` and its
`k + 1`-st lattice. -/
private theorem ext_of_truncation_eq (hμ : univ.sup μ ≤ k + 1)
    {c c' : (demazureResolution p n μ).obj A}
    (h : (demazureResolutionTruncation μ k).app A c = (demazureResolutionTruncation μ k).app A c')
    (h' : c.val (k + 1) = c'.val (k + 1)) : c = c' := by
  refine Subtype.ext (funext fun i ↦ ?_)
  obtain hi | hi := le_or_gt i k
  · simpa [hi] using congr($(h).val i)
  · rw [c.property.2.eq_of_sup_le (hμ.trans hi), c'.property.2.eq_of_sup_le (hμ.trans hi),
      ← c.property.2.eq_of_sup_le hμ, ← c'.property.2.eq_of_sup_le hμ, h']

/-- If `sup μ ≤ k + 1`, a chain of the truncated type and a modification of its `k`-th lattice give
a chain of type `μ`. -/
private theorem exists_truncation_eq (hμ : univ.sup μ ≤ k + 1)
    (c : (demazureResolution p n fun j ↦ min (μ j) k).obj A) {Λ : WittLattice n A}
    (hΛ : IsModification (p : 𝕎 A.obj) #{j | k < μ j} (c.val k) Λ) :
    ∃ c' : (demazureResolution p n μ).obj A,
      (demazureResolutionTruncation μ k).app A c' = c ∧ c'.val (k + 1) = Λ := by
  refine ⟨⟨fun i ↦ if i ≤ k then c.val i else Λ, by simpa using c.property.1,
    c.property.2.snoc hμ hΛ⟩, Subtype.ext (funext fun i ↦ ?_), by simp⟩
  -- The truncated chain is constant from its `k`-th lattice on.
  have hk : univ.sup (fun j ↦ min (μ j) k) ≤ k := Finset.sup_le fun _ _ ↦ min_le_right _ _
  obtain hi | hi := le_total i k
  · simp [hi]
  · simp [hi, c.property.2.eq_of_sup_le (hk.trans hi), c.property.2.eq_of_sup_le hk]

/-! ### The first graded pieces -/

/-- If two chains have the same `i`-th and `i + 1`-st lattices, their `i`-th graded pieces are
isomorphic. -/
private theorem exists_linearEquiv_value_demazureGraded {i : ℕ}
    (c : (demazureResolution p n μ).obj A) (d : (demazureResolution p n ν).obj A)
    (h : d.val i = c.val i) (h' : d.val (i + 1) = c.val (i + 1)) :
    ∃ e : (demazureGraded p ν i).value d ≃ₗ[A.obj] (demazureGraded p μ i).value c,
      ∀ (x : Fin n → _) (hx : x ∈ d.val i) (hx' : x ∈ c.val i),
        e (demazureGradedLatticeMk i d ⟨x, hx⟩) = demazureGradedLatticeMk i c ⟨x, hx'⟩ := by
  have : RingHomSurjective (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj) :=
    ⟨WittVector.constantCoeff_surjective p⟩
  let j := Submodule.inclusion (toSubmodule_le_toSubmodule.2 h.le)
  have hj : Function.Surjective j := fun x ↦ ⟨⟨x, h.ge x.property⟩, rfl⟩
  obtain ⟨e, he⟩ := LinearMap.exists_linearEquiv_apply_eq_of_ker_eq
    (demazureGradedLatticeMk_surjective i d) (g := demazureGradedLatticeMk i c ∘ₛₗ j)
    ((demazureGradedLatticeMk_surjective i c).comp hj) (by
      ext x
      simp [j, h'])
  exact ⟨e, fun x hx _ ↦ he ⟨x, hx⟩⟩

/-- **Truncation at `k` does not change the first `k` graded pieces**: the graded piece
`c i ⧸ c (i + 1)` on the resolution of type `μ`, `i < k`, is the pullback of the one on the
resolution of the truncated type with parts `min (μ j) k`. -/
theorem nonempty_pullback_demazureGraded_iso (μ : Fin n → ℕ) {i : ℕ} (hi : i < k) :
    Nonempty ((PointModule.pullback (demazureResolutionTruncation μ k)).obj (demazureGraded p _ i) ≅
      demazureGraded.{u} p μ i) := by
  choose e he using fun (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A) ↦
    exists_linearEquiv_value_demazureGraded (i := i) c ((demazureResolutionTruncation μ k).app A c)
      (by simp [hi.le]) (by simp [Nat.succ_le_of_lt hi])
  refine ⟨PointModule.isoMk e fun A B f c c' h a ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := demazureGradedLatticeMk_surjective i
    ((demazureResolutionTruncation μ k).app A c) a
  have hx' : x ∈ c.val i := by simpa [hi.le] using hx
  have hT : (demazureResolution p n _).map f ((demazureResolutionTruncation μ k).app A c) =
      (demazureResolutionTruncation μ k).app B c' := by rw [← h, NatTrans.naturality_apply]
  -- The transition maps on both sides are the coordinatewise maps.
  have h₁ := (PointModule.restrict_pullback (demazureResolutionTruncation μ k)
    (demazureGraded p _ i) f h _).trans (restrict_demazureGradedLatticeMk i f hT ⟨x, hx⟩)
  have h₂ := (congrArg ((demazureGraded p μ i).restrict f h) (he A c x hx hx')).trans
    (restrict_demazureGradedLatticeMk i f h ⟨x, hx'⟩)
  exact (congrArg (e B c') h₁).trans ((he B c' _ _ _).trans h₂.symm)

/-- **Truncation at `k` does not change the determinants of the first `k` graded pieces**: the
determinant of the `i`-th graded piece on the resolution of type `μ`, `i < k`, is the pullback of
the one on the resolution of the truncated type. -/
theorem nonempty_pullback_demazureGradedDet_iso (μ : Fin n → ℕ) {i : ℕ} (hi : i < k) :
    Nonempty ((PointModule.pullback (demazureResolutionTruncation μ k)).obj
      (demazureGradedDet p _ i) ≅ demazureGradedDet.{u} p μ i) := by
  obtain ⟨e⟩ := nonempty_pullback_demazureGraded_iso (p := p) μ hi
  have hr : #{j | i < min (μ j) k} = #{j | i < μ j} := by simp [hi]
  rw [demazureGradedDet, demazureGradedDet, hr]
  exact ⟨PointModule.pullbackExteriorPowerIso _ _ _ ≪≫
    (PresheafOfModulesOfCommRing.exteriorPower _).mapIso e⟩

/-! ### The last graded piece -/

variable (p μ k) in
/-- The reduction `d ↦ d k ⧸ p (d k)` of the `k`-th lattice, on the resolution of the type with
parts `min (μ j) k`. -/
private noncomputable abbrev truncatedReduction :
    PointModule (demazureResolution.{u} p n fun j ↦ min (μ j) k) :=
  (PointModule.pullback (demazureResolutionStep _ k)).obj (latticeReduction p n)

/-- For a chain `c` with truncation `d`, the projection `c k → c k ⧸ c (k + 1)` factors through the
reduction of the `k`-th lattice of `d`. -/
private theorem exists_linearMap_value_demazureGraded (c : (demazureResolution p n μ).obj A) :
    ∃ l : (truncatedReduction p μ k).value ((demazureResolutionTruncation μ k).app A c) →ₗ[A.obj]
        (demazureGraded p μ k).value c,
      ∀ (x : Fin n → _) (hx : x ∈ (show WittLattice n A from (demazureResolutionStep _ k).app A
        ((demazureResolutionTruncation μ k).app A c))) (hx' : x ∈ c.val k),
        l (latticeReductionMk _ ⟨x, hx⟩) = demazureGradedLatticeMk k c ⟨x, hx'⟩ := by
  have : RingHomSurjective (WittVector.constantCoeff : 𝕎 A.obj →+* A.obj) :=
    ⟨WittVector.constantCoeff_surjective p⟩
  have h : (show WittLattice n A from (demazureResolutionStep _ k).app A
      ((demazureResolutionTruncation μ k).app A c)) = c.val k := by simp
  obtain ⟨l, hl⟩ := LinearMap.exists_apply_apply_eq_of_ker_le (τ := .id A.obj)
    (latticeReductionMk_surjective _) (g := demazureGradedLatticeMk k c ∘ₛₗ
      Submodule.inclusion (toSubmodule_le_toSubmodule.2 h.le)) fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := (latticeReductionMk_eq_zero_iff _ x).mp hx
    simpa [hxy] using (c.property.2 k).smul_mem y (h.le hy)
  exact ⟨l, fun x hx _ ↦ hl ⟨x, hx⟩⟩

/-- The components of `q` are induced by the projections `c k → c k ⧸ c (k + 1)`. -/
private def IsInducedByProjection (q : (PointModule.pullback (demazureResolutionTruncation μ k)).obj
    (truncatedReduction.{u} p μ k) ⟶ demazureGraded p μ k) : Prop :=
  ∀ (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A) (x : Fin n → _)
    (hx : x ∈ (show WittLattice n A from (demazureResolutionStep _ k).app A
      ((demazureResolutionTruncation μ k).app A c))) (hx' : x ∈ c.val k),
    PointModule.appAt q c (latticeReductionMk _ ⟨x, hx⟩) = demazureGradedLatticeMk k c ⟨x, hx'⟩

variable (p μ k) in
/-- The projections `c k → c k ⧸ c (k + 1)` induce a morphism from the reduction of the `k`-th
lattice of the truncated chain to the `k`-th graded piece. -/
private theorem exists_isInducedByProjection :
    ∃ q : (PointModule.pullback (demazureResolutionTruncation μ k)).obj
      (truncatedReduction.{u} p μ k) ⟶ demazureGraded p μ k, IsInducedByProjection q := by
  choose l hl using fun (A : PerfAlg.{u} p) (c : (demazureResolution p n μ).obj A) ↦
    exists_linearMap_value_demazureGraded (k := k) c
  let M : PointModule (demazureResolution p n μ) :=
    (PointModule.pullback (demazureResolutionTruncation μ k)).obj (truncatedReduction p μ k)
  suffices hl' : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (c : (demazureResolution p n μ).obj A)
      (c' : (demazureResolution p n μ).obj B) (h : (demazureResolution p n μ).map f c = c') (a),
      l B c' (M.restrict f h a) = (demazureGraded p μ k).restrict f h (l A c a) by
    refine ⟨PointModule.homMk (M := M) l hl', fun A c x hx hx' ↦ ?_⟩
    exact (PointModule.appAt_homMk (M := M) l hl' c _).trans (hl A c x hx hx')
  intro A B f c c' h a
  let σ := demazureResolutionTruncation.{u} (p := p) μ k ≫ demazureResolutionStep _ k
  obtain ⟨⟨x, hx⟩, rfl⟩ := latticeReductionMk_surjective (show WittLattice n A from σ.app A c) a
  have hx' : x ∈ c.val k := by simpa [σ] using hx
  -- The transition maps on both sides are the coordinatewise maps.
  have h₁ := (PointModule.restrict_pullback σ (latticeReduction p n) f h _).trans
    (restrict_latticeReductionMk f (by rw [← h, NatTrans.naturality_apply]) ⟨x, hx⟩)
  have h₂ := (congrArg ((demazureGraded p μ k).restrict f h) (hl A c x hx hx')).trans
    (restrict_demazureGradedLatticeMk k f h ⟨x, hx'⟩)
  exact (congrArg (l B c') h₁).trans ((hl B c' _ _ _).trans h₂.symm)

/-- Let `P` be a submodule of the reduction of the `k`-th lattice of `d`, where `d` is the
truncation of `c`. Then `P` is the kernel of the projection to `c k ⧸ c (k + 1)` exactly when
`c (k + 1)` is the modification given by `P`. -/
private theorem IsInducedByProjection.forall_mem_iff
    {q : (PointModule.pullback (demazureResolutionTruncation μ k)).obj
      (truncatedReduction.{u} p μ k) ⟶ demazureGraded p μ k} (hq : IsInducedByProjection q)
    (c : (demazureResolution p n μ).obj A) (d : (demazureResolution p n fun j ↦ min (μ j) k).obj A)
    (h : (demazureResolution p n _).map (𝟙 A) d = (demazureResolutionTruncation μ k).app A c)
    (P : Module.Grassmannian A.obj ((truncatedReduction p μ k).value d) #{j | k < μ j}) :
    (∀ m, m ∈ P.toSubmodule ↔
      PointModule.appAt q c ((truncatedReduction p μ k).restrict (𝟙 A) h m) = 0) ↔
        c.val (k + 1) = ((modificationEquiv #{j | k < μ j}
          (show WittLattice n A from (demazureResolutionStep _ k).app A d)).symm P).val := by
  obtain rfl : d = (demazureResolutionTruncation μ k).app A c := by simpa using h
  let Λ := (modificationEquiv #{j | k < μ j} (show WittLattice n A from
    (demazureResolutionStep _ k).app A ((demazureResolutionTruncation μ k).app A c))).symm P
  have hΛ := coe_mem_modificationEquiv_symm_apply_iff P
  have hstep : (show WittLattice n A from (demazureResolutionStep _ k).app A
      ((demazureResolutionTruncation μ k).app A c)) = c.val k := by simp
  -- The value of `q` at the class of `x` vanishes exactly when `x` lies in `c (k + 1)`.
  have key (x) (hx) : PointModule.appAt q c ((truncatedReduction p μ k).restrict (𝟙 A) h
      (latticeReductionMk _ ⟨x, hx⟩)) = 0 ↔ x ∈ c.val (k + 1) := by
    have e := (congrArg (PointModule.appAt q c) ((truncatedReduction p μ k).restrict_id _ h
      (latticeReductionMk _ ⟨x, hx⟩))).trans (hq A c x hx (hstep.le hx))
    exact (iff_of_eq (congrArg (· = 0) e)).trans (demazureGradedLatticeMk_eq_zero_iff k c _)
  refine ⟨fun H ↦ ProjectiveLattice.ext fun x ↦ ?_, fun H m ↦ ?_⟩
  · by_cases hx : x ∈ c.val k
    · exact (key x (hstep.ge hx)).symm.trans ((H _).symm.trans (hΛ ⟨x, hstep.ge hx⟩).symm)
    · exact iff_of_false (fun h ↦ hx ((c.property.2 k).le h))
        fun h ↦ hx (hstep.le (Λ.property.le h))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := latticeReductionMk_surjective _ m
    exact (hΛ ⟨x, hx⟩).symm.trans ((SetLike.ext_iff.mp H x).symm.trans (key x hx).symm)

variable (μ k) in
/-- **The last graded piece is a universal quotient.** Let `sup μ ≤ k + 1`. Then the resolution of
type `μ` is the functor of quotients of rank `#{j | k < μ j}` of the reduction `c k ⧸ p (c k)` of
the `k`-th lattice, on the resolution of the truncated type with parts `min (μ j) k`. The universal
quotient is the `k`-th graded piece `c k ⧸ c (k + 1)`. -/
theorem exists_isUniversalQuotient_demazureGraded (hμ : univ.sup μ ≤ k + 1) :
    ∃ q : (PointModule.pullback (demazureResolutionTruncation μ k)).obj
        ((PointModule.pullback (demazureResolutionStep _ k)).obj (latticeReduction.{u} p n)) ⟶
          demazureGraded p μ k, PointModule.IsUniversalQuotient q #{j | k < μ j} := by
  obtain ⟨q, hq⟩ := exists_isInducedByProjection p μ k
  refine ⟨q, isVectorBundle_demazureGraded μ k, fun {A} c z ↦ ?_, fun {A} d P ↦ ?_⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := demazureGradedLatticeMk_surjective k c z
    exact ⟨_, hq A c x (by simpa using hx) hx⟩
  · let Λ := (modificationEquiv #{j | k < μ j}
      (show WittLattice n A from (demazureResolutionStep _ k).app A d)).symm P
    obtain ⟨c, hcd, hc⟩ := exists_truncation_eq hμ d (Λ := Λ.val) (by simpa using Λ.property)
    refine ⟨c, ⟨by simp [hcd], (hq.forall_mem_iff c d _ P).mpr hc⟩,
      fun c' ⟨h, H⟩ ↦ ext_of_truncation_eq hμ ?_ ?_⟩
    · rw [hcd, ← h, Functor.map_id_apply]
    · rw [hc, (hq.forall_mem_iff c' d h P).mp H]

end TauCeti.AffineGrassmannian
