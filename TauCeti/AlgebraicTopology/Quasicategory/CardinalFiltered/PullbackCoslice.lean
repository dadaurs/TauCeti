/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coproduct
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Telescope
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Colimits
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Filteredness of pullbacks of coslices

Let `q : E ⟶ D` be a map to a quasicategory. For a diagram `d : Y ⟶ D`, the pullback
`E ×_D D_{d/}` classifies the vertices `e` of `E` together with a cocone under `d` with cone point
`q e`; for a vertex of `D` it is the comma simplicial set `SSet.comma`. Suppose that `E` is a left
fibration over a `κ`-filtered simplicial set `K`, for instance `K` itself, and that `Y` is
`κ`-small. We show that `E ×_D D_{d/}` is `μ`-filtered, for a regular cardinal `μ ≤ κ`, as soon as
`E` and all the comma simplicial sets `E ×_D D_{d y/}` are `μ`-filtered
(`SSet.isCardinalFiltered_pullback_coslice`).

When `E = K` and `μ = κ`, this is the statement that `κ`-filtered colimits commute with `κ`-small
limits, applied to the functor of cocones under `d`; it is the main step in the proof that
`κ`-small colimits of `κ`-compact objects are `κ`-compact. When `E = D` is a left fibration over `K`
and `μ = ℵ₀`, it shows that an `ℵ₀`-filtered left fibration over a `κ`-filtered simplicial set is
`κ`-filtered (`SSet.LeftFibration.isCardinalFiltered_of_aleph0`).

The proof builds `Y` from its skeleta. Cocones under a coproduct of points form a fibre product over
`E`, cocones under a simplex are equivalent to cocones under its last vertex, attaching simplices
gives a fibre product of cocones and the skeletal filtration gives a sequential limit; the
corresponding limits of filtered left fibrations are filtered by
`SSet.IsCardinalFiltered.of_leftFibration_family` and
`SSet.IsCardinalFiltered.of_leftFibration_tower`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.3.3 and 5.3.4.15.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe w u

namespace SSet

variable {K E D : SSet.{u}} {κ μ : Cardinal.{w}}

/-- The cocones under `d : Y ⟶ D` with cone point in the image of `q`. -/
private noncomputable abbrev cocones (q : E ⟶ D) {Y : SSet.{u}} (d : Y ⟶ D) : SSet.{u} :=
  pullback q (coslice.π d)

namespace cocones

variable {q : E ⟶ D} {X Y Z : SSet.{u}} {d : Y ⟶ D}

/-- Restriction of cocones along a map of shapes. -/
private noncomputable def res (q : E ⟶ D) (j : Z ⟶ Y) {d' : Z ⟶ D} (h : j ≫ d ≫ 𝟙 D = d') :
    cocones q d ⟶ cocones q d' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ coslice.map j (𝟙 D) h) (by
    rw [Category.assoc, coslice.map_π, Category.comp_id, pullback.condition])

private lemma res_fst (j : Z ⟶ Y) {d' : Z ⟶ D} (h : j ≫ d ≫ 𝟙 D = d') :
    res q j h ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

private lemma res_snd (j : Z ⟶ Y) {d' : Z ⟶ D} (h : j ≫ d ≫ 𝟙 D = d') :
    res q j h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ coslice.map j (𝟙 D) h :=
  pullback.lift_snd _ _ _

private lemma isPullback_res (j : Z ⟶ Y) {d' : Z ⟶ D} (h : j ≫ d ≫ 𝟙 D = d') :
    IsPullback (pullback.snd _ _) (res q j h) (coslice.map j (𝟙 D) h) (pullback.snd _ _) := by
  refine .of_bot ?_ (res_snd j h).symm (IsPullback.of_hasPullback q (coslice.π d')).flip
  rw [res_fst, coslice.map_π, Category.comp_id]
  exact (IsPullback.of_hasPullback q (coslice.π d)).flip

variable [Quasicategory D]

private instance leftFibration_res (j : Z ⟶ Y) [Mono j] {d' : Z ⟶ D} (h : j ≫ d ≫ 𝟙 D = d') :
    LeftFibration (res q j h) := by
  obtain rfl : j ≫ d = d' := by simpa using h
  exact .of_isPullback (isPullback_res j h)

private lemma rlp_res (j : Z ⟶ Y) (hj : rightAnodyneExtensions j) {d' : Z ⟶ D}
    (h : j ≫ d ≫ 𝟙 D = d') : (monomorphisms SSet.{u}).rlp (res q j h) := by
  obtain rfl : j ≫ d = d' := by simpa using h
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_res j h)
    (coslice.rlp_map_of_rightAnodyneExtensions d hj)

private instance leftFibration_fst : LeftFibration (pullback.fst q (coslice.π d)) :=
  .of_isPullback (IsPullback.of_hasPullback q (coslice.π d)).flip

omit [Quasicategory D] in
/-- Cocones under a constant diagram form the comma simplicial set. -/
private lemma isCardinalFiltered_const (y : D _⦋0⦌) [(comma q y).IsCardinalFiltered μ] :
    (cocones q (const y : Δ[0] ⟶ D)).IsCardinalFiltered μ :=
  .of_iso (comma.isPullback q y).isoPullback

omit [Quasicategory D] in
/-- Isomorphic shapes have the same cocones. -/
private lemma _root_.SSet.IsCardinalFiltered.of_isIso (j : Z ⟶ Y) [IsIso j] {d' : Z ⟶ D}
    (h : j ≫ d ≫ 𝟙 D = d') [(cocones q d').IsCardinalFiltered μ] :
    (cocones q d).IsCardinalFiltered μ :=
  .of_rlp_monomorphisms ((monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_res (q := q) j h)
    (rlp_of_isIso _ _))

omit [Quasicategory D] in
private lemma sigmaRestrict_eq {I : Type u} {L : I → SSet.{u}} (d : ∐ L ⟶ D) (i : I) :
    coslice.sigmaRestrict d i = coslice.map (Sigma.ι L i) (𝟙 D) (by rw [Category.comp_id]) :=
  coslice.hom_ext (by
    rw [← Category.id_comp (coslice.sigmaRestrict d i), ← Category.id_comp (coslice.map _ _ _),
      coslice.homEquiv_comp_sigmaRestrict_coe, coslice.homEquiv_comp_map_coe, Category.comp_id])

variable [Fact κ.IsRegular] [Fact μ.IsRegular] [K.IsCardinalFiltered κ] (v : E ⟶ K)
  [LeftFibration v] [E.IsCardinalFiltered μ]

include v in
/-- Cocones under fewer than `κ` vertices. -/
private lemma isCardinalFiltered_sigma_zero (hμ : μ ≤ κ) {I : Type u} (hI : HasCardinalLT I κ)
    (d : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ D)
    (h : ∀ y, (comma q (d.app _ y)).IsCardinalFiltered μ) :
    (cocones q d).IsCardinalFiltered μ := by
  have h' (i : I) : (cocones q (Sigma.ι _ i ≫ d)).IsCardinalFiltered μ := by
    have hi : Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i ≫ d =
        const (d.app _ (yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i))) := by
      rw [← yonedaEquiv_comp, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have := h (yonedaEquiv (Sigma.ι (fun _ : I ↦ (Δ[0] : SSet.{u})) i))
    rw [hi]
    exact isCardinalFiltered_const _
  refine .of_leftFibration_family v hμ hI (fun _ ↦ v) (fun _ ↦ 𝟙 E) (fun _ ↦ Category.id_comp _)
    (fun i ↦ pullback.fst q (coslice.π (Sigma.ι _ i ≫ d))) (pullback.fst q (coslice.π d))
    (fun i ↦ res q (Sigma.ι _ i) (by rw [Category.comp_id])) (fun i ↦ ?_) ?_ ?_
  · rw [res_fst, Category.comp_id]
  · intro X f g h₁ h₂
    refine pullback.hom_ext h₁ (coslice.sigma_hom_ext ?_ fun i ↦ ?_)
    · rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% h₁]
    · have := congrArg (· ≫ pullback.snd _ _) (h₂ i)
      simpa only [Category.assoc, res_snd, sigmaRestrict_eq] using this
  · intro X x y hxy
    obtain ⟨c, hc, hc'⟩ := coslice.exists_sigma_hom (p := d) (x ≫ q)
      (fun i ↦ y i ≫ pullback.snd _ _) fun i ↦ by
        rw [Category.assoc, ← pullback.condition, reassoc_of% (hxy i)]
    refine ⟨pullback.lift x c hc.symm, pullback.lift_fst _ _ _, fun i ↦ pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, res_fst, pullback.lift_fst, hxy, Category.comp_id]
    · rw [Category.assoc, res_snd, pullback.lift_snd_assoc]
      rw [← hc' i, sigmaRestrict_eq]

include v in
/-- Cocones under fewer than `κ` simplices of the same dimension. -/
private lemma isCardinalFiltered_sigma (hμ : μ ≤ κ) {I : Type u} (hI : HasCardinalLT I κ) (n : ℕ)
    (d : (∐ fun _ : I ↦ (Δ[n] : SSet.{u})) ⟶ D)
    (h : ∀ y, (comma q (d.app _ y)).IsCardinalFiltered μ) :
    (cocones q d).IsCardinalFiltered μ := by
  cases n with
  | zero => exact isCardinalFiltered_sigma_zero v hμ hI d h
  | succ n =>
    -- Restrict to the last vertices.
    let j : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ ∐ fun _ : I ↦ (Δ[n + 1] : SSet.{u}) :=
      Limits.Sigma.map fun _ ↦ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _))
    have hj : rightAnodyneExtensions j :=
      MorphismProperty.colimMap _ fun _ ↦ rightAnodyneExtensions_last n
    have := isCardinalFiltered_sigma_zero (q := q) v hμ hI (j ≫ d) fun y ↦ h _
    exact .of_rlp_monomorphisms (rlp_res j hj (by rw [Category.comp_id]))

omit [E.IsCardinalFiltered μ] in
include v in
/-- Cocones under a pushout of diagrams. -/
private lemma isCardinalFiltered_of_isPushout (hμ : μ ≤ κ) {A B C Y : SSet.{u}} {t : A ⟶ B}
    {l : A ⟶ C} [Mono l] {r : B ⟶ Y} {b : C ⟶ Y} (sq : IsPushout t l r b) (d : Y ⟶ D)
    [(cocones q (r ≫ d)).IsCardinalFiltered μ] [(cocones q (b ≫ d)).IsCardinalFiltered μ]
    [(cocones q (l ≫ b ≫ d)).IsCardinalFiltered μ] : (cocones q d).IsCardinalFiltered μ := by
  have hr : r ≫ d ≫ 𝟙 D = r ≫ d := by rw [Category.comp_id]
  have hb : b ≫ d ≫ 𝟙 D = b ≫ d := by rw [Category.comp_id]
  have hl : l ≫ (b ≫ d) ≫ 𝟙 D = l ≫ b ≫ d := by rw [Category.comp_id]
  have ht : t ≫ (r ≫ d) ≫ 𝟙 D = l ≫ b ≫ d := by rw [Category.comp_id, sq.w_assoc]
  have hP := coslice.isPullback_map_of_isPushout sq hr hb ht hl
  refine .of_leftFibration_family (I := PUnit) (pullback.fst q (coslice.π (r ≫ d)) ≫ v) hμ
    (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le)
    (fun _ ↦ pullback.fst q (coslice.π (l ≫ b ≫ d)) ≫ v) (fun _ ↦ res q t ht)
    (fun _ ↦ by rw [← Category.assoc, res_fst])
    (fun _ ↦ res q l hl) (res q r hr) (fun _ ↦ res q b hb) (fun _ ↦ ?_) ?_ ?_
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, res_fst]
    · simp only [Category.assoc, res_snd, reassoc_of% (res_snd (q := q) r hr),
        reassoc_of% (res_snd (q := q) b hb), hP.w]
  · intro X f g h₁ h₂
    have h₁' := congrArg (· ≫ pullback.snd _ _) h₁
    have h₂' := congrArg (· ≫ pullback.snd _ _) (h₂ ⟨⟩)
    have h₁'' := congrArg (· ≫ pullback.fst _ _) h₁
    simp only [Category.assoc, res_fst, res_snd] at h₁' h₂' h₁''
    exact pullback.hom_ext h₁'' (hP.hom_ext (by simpa using h₁') (by simpa using h₂'))
  · intro X x y hxy
    have h₁ := congrArg (· ≫ pullback.fst _ _) (hxy ⟨⟩)
    have h₂ := congrArg (· ≫ pullback.snd _ _) (hxy ⟨⟩)
    simp only [Category.assoc, res_fst, res_snd] at h₁ h₂
    let c := hP.lift (x ≫ pullback.snd _ _) (y ⟨⟩ ≫ pullback.snd _ _) (by
      simpa only [Category.assoc] using h₂.symm)
    have hc₁ : c ≫ _ = _ := hP.lift_fst _ _ _
    have hc₂ : c ≫ _ = _ := hP.lift_snd _ _ _
    have hc : (x ≫ pullback.fst _ _) ≫ q = c ≫ coslice.π d := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, ← hc₁, Category.assoc,
        coslice.map_π, Category.comp_id]
    refine ⟨pullback.lift _ c hc, pullback.hom_ext ?_ ?_, fun _ ↦ pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, res_fst, pullback.lift_fst]
    · rw [Category.assoc, res_snd, pullback.lift_snd_assoc, hc₁]
    · rw [Category.assoc, res_fst, pullback.lift_fst, h₁]
    · rw [Category.assoc, res_snd, pullback.lift_snd_assoc, hc₂]

open relativeCellComplexOfMono in
include v in
/-- Cocones under a finite-dimensional diagram. -/
private lemma isCardinalFiltered_skeleton (hμ : μ ≤ κ) (n : ℕ) : ∀ {Y : SSet.{u}}
    (_ : HasCardinalLT Y.N κ) (d : Y ⟶ D) (_ : ∀ y, (comma q (d.app _ y)).IsCardinalFiltered μ),
    (cocones q ((skeletonOfMono ((⊥ : Y.Subcomplex).ι) n).ι ≫ d)).IsCardinalFiltered μ := by
  have hκ : Cardinal.aleph0 ≤ κ := (Fact.out : κ.IsRegular).aleph0_le
  induction n with
  | zero =>
    intro Y _ d _
    have he : ¬ (skeletonOfMono ((⊥ : Y.Subcomplex).ι) 0 : SSet.{u}).Nonempty := by
      rw [skeletonOfMono_bot_eq_skeleton, skeleton_zero]
      exact Subcomplex.not_nonempty_bot
    have := coslice.isIso_π (p := (skeletonOfMono ((⊥ : Y.Subcomplex).ι) 0).ι ≫ d) he
    exact .of_iso (asIso (pullback.fst q (coslice.π _))).symm
  | succ n ih =>
    intro Y hY d hd
    let i := (⊥ : Y.Subcomplex).ι
    let e := (skeletonOfMono i (n + 1)).ι ≫ d
    have hI : HasCardinalLT (Cell i n) κ :=
      hY.of_injective (fun c ↦ N.mk c.simplex c.nonDegenerate) fun c c' h ↦
        Cell.ext ((S.ext_iff _ _).1 ((N.ext_iff _ _).1 h))
    have : (cocones q (r i n ≫ e)).IsCardinalFiltered μ := by
      have he : r i n ≫ e = (skeletonOfMono i n).ι ≫ d := by
        simp only [e, r, Subcomplex.homOfLE_ι_assoc]
      rw [he]
      exact ih hY d hd
    have : (cocones q (b i n ≫ e)).IsCardinalFiltered μ :=
      isCardinalFiltered_sigma v hμ hI n _ fun y ↦ hd _
    have : (cocones q (l i n ≫ b i n ≫ e)).IsCardinalFiltered μ := by
      have h := ih (Y := sigmaBoundary i n) (hasCardinalLT_N_of_jointly_surjective hI
        (fun _ ↦ hasCardinalLT_of_finite (∂Δ[n] : SSet.{u}).N κ hκ)
        (fun c ↦ Sigma.ι (fun _ : Cell i n ↦ (∂Δ[n] : SSet.{u})) c) fun m a ↦
          Cofan.inj_jointly_surjective_of_isColimit
            (isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj _) _ _
              (coproductIsCoproduct _)) a)
        (l i n ≫ b i n ≫ e) fun y ↦ hd _
      rw [skeletonOfMono_bot_eq_skeleton, skeleton_eq_top_of_hasDimensionLT] at h
      exact .of_isIso (d' := (⊤ : (sigmaBoundary i n).Subcomplex).ι ≫ l i n ≫ b i n ≫ e)
        (Subcomplex.topIso (sigmaBoundary i n)).hom
        (by simp only [Subcomplex.topIso_hom, Category.comp_id])
    have : Mono (l i n) := inferInstanceAs (Mono (Limits.Sigma.map
      (fun (_ : Cell i n) ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)))
    exact isCardinalFiltered_of_isPushout v hμ (isPushout i n) e

end cocones

/-- Let `E` be a left fibration over a `κ`-filtered simplicial set `K` and let `q : E ⟶ D` be a map
to a quasicategory. Let `μ ≤ κ` be regular cardinals such that `E` is `μ`-filtered. If
`d : Y ⟶ D` is a `κ`-small diagram such that `E ×_D D_{d y/}` is `μ`-filtered for every vertex `y`
of `Y`, then `E ×_D D_{d/}` is `μ`-filtered. -/
theorem isCardinalFiltered_pullback_coslice [Quasicategory D] [Fact κ.IsRegular]
    [Fact μ.IsRegular] (hμ : μ ≤ κ) [K.IsCardinalFiltered κ] (v : E ⟶ K) [LeftFibration v]
    [E.IsCardinalFiltered μ] (q : E ⟶ D) {Y : SSet.{u}} (hY : HasCardinalLT Y.N κ) (d : Y ⟶ D)
    (h : ∀ y, (comma q (d.app _ y)).IsCardinalFiltered μ) :
    (pullback q (coslice.π d)).IsCardinalFiltered μ := by
  let F := skeletonOfMono (⊥ : Y.Subcomplex).ι
  have hF (n : ℕ) : (cocones q ((F n).ι ≫ d)).IsCardinalFiltered μ :=
    cocones.isCardinalFiltered_skeleton v hμ n hY d h
  obtain hκ | hκ := (Fact.out : κ.IsRegular).aleph0_le.eq_or_lt
  · -- A finite diagram has finite dimension.
    have : Finite Y.N := (hasCardinalLT_aleph0_iff _).1 (hκ ▸ hY)
    have : Y.Finite := ⟨this⟩
    obtain ⟨n, _⟩ := Y.hasDimensionLT_of_finite
    have h := hF n
    simp only [F] at h
    rw [skeletonOfMono_bot_eq_skeleton, skeleton_eq_top_of_hasDimensionLT] at h
    exact .of_isIso (d' := (⊤ : Y.Subcomplex).ι ≫ d) (Subcomplex.topIso Y).hom
      (by simp only [Subcomplex.topIso_hom, Category.comp_id])
  · -- In general, use the skeletal filtration.
    have hF' : ⨆ n, F n = ⊤ := iSup_skeletonOfMono _
    have hs (n : ℕ) : Subcomplex.homOfLE (F.monotone n.le_succ) ≫ ((F (n + 1)).ι ≫ d) ≫ 𝟙 D =
        (F n).ι ≫ d := by rw [Category.comp_id, Subcomplex.homOfLE_ι_assoc]
    have hd (n : ℕ) : (F n).ι ≫ d ≫ 𝟙 D = (F n).ι ≫ d := by rw [Category.comp_id]
    have h₁ (n : ℕ) : coslice.restrictSucc F d n = coslice.map _ _ (hs n) := by
      apply coslice.hom_ext
      rw [← Category.id_comp (coslice.restrictSucc F d n), ← Category.id_comp (coslice.map _ _ _),
        coslice.homEquiv_comp_restrictSucc_coe, coslice.homEquiv_comp_map_coe, Category.comp_id]
    have h₂ (n : ℕ) : coslice.restrictStage F d n = coslice.map _ _ (hd n) := by
      apply coslice.hom_ext
      rw [← Category.id_comp (coslice.restrictStage F d n), ← Category.id_comp (coslice.map _ _ _),
        coslice.homEquiv_comp_restrictStage_coe, coslice.homEquiv_comp_map_coe, Category.comp_id]
    refine .of_leftFibration_tower (pullback.fst q (coslice.π ((F 0).ι ≫ d)) ≫ v)
      (fun n ↦ cocones.res q _ (hs n)) hμ hκ (fun n ↦ cocones.res q _ (hd n)) (fun n ↦ ?_) ?_ ?_
    · refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, cocones.res_fst]
      · simp only [Category.assoc, cocones.res_snd, reassoc_of% (cocones.res_snd (q := q) _ (hd _)),
          ← h₁, ← h₂, coslice.restrictStage_restrictSucc]
    · intro X f g hfg
      refine pullback.hom_ext ?_ (coslice.hom_ext_of_iSup_eq_top hF' fun n ↦ ?_)
      · simpa only [Category.assoc, cocones.res_fst] using congrArg (· ≫ pullback.fst _ _) (hfg 0)
      · simpa only [Category.assoc, cocones.res_snd, ← h₂] using
          congrArg (· ≫ pullback.snd _ _) (hfg n)
    · intro X x hx
      have hx₁ (n : ℕ) : x n ≫ pullback.fst _ _ = x 0 ≫ pullback.fst _ _ := by
        induction n with
        | zero => rfl
        | succ n ih => rw [← ih, ← hx n, Category.assoc, cocones.res_fst]
      obtain ⟨c, hc⟩ := coslice.exists_hom_of_iSup_eq_top hF' (fun n ↦ x n ≫ pullback.snd _ _)
        fun n ↦ by rw [h₁, Category.assoc, ← cocones.res_snd, ← Category.assoc, hx n]
      have hc₀ : (x 0 ≫ pullback.fst _ _) ≫ q = c ≫ coslice.π d := by
        rw [Category.assoc, pullback.condition, ← Category.assoc, ← hc 0, Category.assoc,
          coslice.restrictStage_π]
      refine ⟨pullback.lift _ c hc₀, fun n ↦ pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, cocones.res_fst, pullback.lift_fst]
        exact (hx₁ n).symm
      · rw [Category.assoc, cocones.res_snd, pullback.lift_snd_assoc, ← h₂, hc]

/-- **Filteredness of left fibrations over a filtered base.** If `V ⟶ K` is a left fibration of
quasicategories, `K` is `κ`-filtered and `V` is `ℵ₀`-filtered, then `V` is `κ`-filtered. -/
theorem LeftFibration.isCardinalFiltered_of_aleph0 {V : SSet.{u}} [Quasicategory V]
    [Fact κ.IsRegular] [K.IsCardinalFiltered κ] (v : V ⟶ K) [LeftFibration v]
    [V.IsCardinalFiltered Cardinal.aleph0.{w}] : V.IsCardinalFiltered κ := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  refine isCardinalFiltered_iff_forall_nonempty_coslice.2 fun T hT t ↦ ?_
  have := isCardinalFiltered_pullback_coslice (Fact.out : κ.IsRegular).aleph0_le v (𝟙 V) hT t
    fun y ↦ by
      have := IsCardinalFiltered.coslice (κ := Cardinal.aleph0.{w})
        (hasCardinalLT_of_finite _ _ le_rfl) (const (t.app _ y) : Δ[0] ⟶ V)
      have := (comma.isPullback (𝟙 V) (t.app _ y)).isIso_snd_of_isIso
      exact .of_iso (asIso (comma.toCoslice (𝟙 V) (t.app _ y))).symm
  obtain ⟨c⟩ := IsCardinalFiltered.nonempty (K := pullback (𝟙 V) (coslice.π t))
    (κ := Cardinal.aleph0.{w}) Cardinal.aleph0_ne_zero
  exact ⟨(pullback.snd (𝟙 V) (coslice.π t)).app _ c⟩

end SSet
