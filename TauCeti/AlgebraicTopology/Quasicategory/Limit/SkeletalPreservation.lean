/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Coproduct
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ShapePushout
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SkeletalColimits
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Telescope
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.InfiniteSpine
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Skeleton
import TauCeti.AlgebraicTopology.SimplicialSet.SkeletonCardinality
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Functors preserving pushouts and coproducts

Let `κ` be an uncountable regular cardinal, and let `X` be a quasicategory with pushouts and
coproducts indexed by types with fewer than `κ` elements. A functor `G : X ⟶ Y` of quasicategories
that preserves pushouts and these coproducts preserves the colimit of every diagram whose shape has
fewer than `κ` nondegenerate simplices (`SSet.isColimit_map_of_pushouts_and_coproducts`). In other
words, it preserves `κ`-small colimits
(`SSet.preservesCardinalSmallColimits_of_pushouts_and_coproducts`). For the cardinality of the
universe `w`, this gives the preservation of colimits of size `w`
(`SSet.preservesColimitsOfSize_of_pushouts_and_coproducts`).

The proof is the skeletal induction which constructs the colimits in
`TauCeti.AlgebraicTopology.Quasicategory.Limit.SkeletalColimits`: the comparisons of colimits
across a pushout of shapes, across coproducts of shapes and along a telescope are natural in the
target quasicategory.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.4.2.6 and 4.4.2.7.
-/

public section

universe w u

open CategoryTheory Limits Simplicial

namespace SSet

/-- The functor `G` preserves the colimit cocones under `p`. -/
private def PreservesColimitsUnder {K X Y : SSet.{u}} (p : K ⟶ X) (G : X ⟶ Y) : Prop :=
  ∀ c, coslice.IsColimit p c →
    coslice.IsColimit (p ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ c)

variable {X Y K L : SSet.{u}} {G : X ⟶ Y} {κ : Cardinal.{w}} [Fact κ.IsRegular]

omit [Fact κ.IsRegular] in
private lemma PreservesColimitsUnder.of_isIso {p : K ⟶ X} (e : L ⟶ K) [IsIso e]
    (h : PreservesColimitsUnder (e ≫ p) G) : PreservesColimitsUnder p G := fun c hc ↦ by
  have := h _ ((coslice.isColimit_map_iff_of_isIso e (𝟙 X) (by rw [Category.comp_id]) c).2 hc)
  refine (coslice.isColimit_map_iff_of_isIso (p := p ≫ G) (q := (e ≫ p) ≫ G) e (𝟙 Y)
    (by rw [Category.comp_id, Category.assoc]) _).1 (this.of_val_eq ?_)
  rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
    coslice.objEquiv_map_app_coe, Category.comp_id, Category.comp_id, join.map_id, join.map_id,
    Category.id_comp, Category.id_comp, Category.assoc]

variable
  (hpush : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ X), ∃ c, coslice.IsColimit q c)
  (hsum : ∀ (I : Type u), HasCardinalLT I κ → ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X),
    ∃ c, coslice.IsColimit q c)

omit [Fact κ.IsRegular] in
private lemma preservesColimitsUnder_of_not_nonempty (p : K ⟶ X) (hK : ¬ K.Nonempty)
    (h₀ : ∀ (q : (∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})) ⟶ X),
      PreservesColimitsUnder q G) :
    PreservesColimitsUnder p G := by
  let A := ∐ fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u})
  let hA : IsInitial A := IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ Sigma.hom_ext _ _ fun i ↦ PEmpty.elim i)
  let e : A ≅ K := hA.uniqueUpToIso (isInitialOfNotNonempty hK)
  exact .of_isIso e.hom (h₀ (e.hom ≫ p))

variable [Quasicategory X] [Quasicategory Y]

omit [Fact κ.IsRegular] in
private lemma preservesColimitsUnder_sigmaStdSimplex (I : Type u)
    (h : ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X), PreservesColimitsUnder q G) (n : ℕ)
    (p : (∐ fun _ : I ↦ (Δ[n] : SSet.{u})) ⟶ X) : PreservesColimitsUnder p G := by
  cases n with
  | zero => exact h p
  | succ n =>
    let e := Sigma.mapIso fun _ : I ↦ join.stdSimplexIso.{u} n 0
    exact .of_isIso e.hom
      ((coslice.forall_isColimit_map_sigma_join_iff (K := fun _ : I ↦ Δ[n]) G (e.hom ≫ p)).2
        fun c hc ↦ (h _ c hc).of_val_eq (by rw [coslice.objEquiv_map_app_coe]))

open relativeCellComplexOfMono in
include hpush hsum in
private lemma preservesColimitsUnder_skeleton
    (hpush' : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ X), PreservesColimitsUnder q G)
    (hsum' : ∀ (I : Type u), HasCardinalLT I κ → ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X),
      PreservesColimitsUnder q G)
    (hK : HasCardinalLT K.N κ) (n : ℕ) (p : K ⟶ X) :
    PreservesColimitsUnder ((K.skeleton n).ι ≫ p) G := by
  suffices h : ∀ (n : ℕ) (K : SSet.{u}) (_ : HasCardinalLT K.N κ) (p : K ⟶ X),
      PreservesColimitsUnder ((skeletonOfMono ((⊥ : K.Subcomplex).ι) n).ι ≫ p) G by
    rw [← skeletonOfMono_bot_eq_skeleton]
    exact h n K hK p
  intro n
  induction n with
  | zero =>
    intro K _ p
    rw [skeletonOfMono_bot_eq_skeleton, skeleton_zero]
    exact preservesColimitsUnder_of_not_nonempty _ Subcomplex.not_nonempty_bot (hsum' PEmpty
      (hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le))
  | succ n ih =>
    intro K hK p
    have hC := relativeCellComplexOfMono.hasCardinalLT_cell ((⊥ : K.Subcomplex).ι) n hK
    let i := (⊥ : K.Subcomplex).ι
    let q := (skeletonOfMono i (n + 1)).ι ≫ p
    have hL : (∃ c, coslice.IsColimit (r i n ≫ q) c) ∧ PreservesColimitsUnder (r i n ≫ q) G := by
      have he : r i n ≫ q = (skeletonOfMono i n).ι ≫ p := by
        simp only [q, r, Subcomplex.homOfLE_ι_assoc]
      rw [he]
      refine ⟨?_, ih K hK p⟩
      rw [skeletonOfMono_bot_eq_skeleton]
      exact exists_isColimit_skeleton hpush hsum hK n p
    have hB₀ : HasCardinalLT (sigmaBoundary i n).N κ := hasCardinalLT_N_sigma hC fun _ ↦
      hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le
    have hB : (∃ c, coslice.IsColimit (l i n ≫ b i n ≫ q) c) ∧
        PreservesColimitsUnder (l i n ≫ b i n ≫ q) G := by
      refine ⟨exists_isColimit_of_hasDimensionLT hpush hsum hB₀ n _, ?_⟩
      have h := ih (sigmaBoundary i n) hB₀ (l i n ≫ b i n ≫ q)
      rw [skeletonOfMono_bot_eq_skeleton, skeleton_eq_top_of_hasDimensionLT] at h
      exact .of_isIso (Subcomplex.topIso _).hom h
    have hR : (∃ c, coslice.IsColimit (b i n ≫ q) c) ∧ PreservesColimitsUnder (b i n ≫ q) G :=
      ⟨have : (sigmaStdSimplex i n).HasDimensionLT (n + 1) :=
        hasDimensionLT_of_isColimit (coproductIsCoproduct _) fun _ ↦
          inferInstanceAs (Δ[n].HasDimensionLT (n + 1))
      exists_isColimit_of_hasDimensionLT hpush hsum (hasCardinalLT_N_sigma hC fun _ ↦
        hasCardinalLT_of_finite _ κ (Fact.out : κ.IsRegular).aleph0_le) (n + 1) _,
        preservesColimitsUnder_sigmaStdSimplex (Cell i n) (hsum' _ hC) n (b i n ≫ q)⟩
    obtain ⟨⟨cL, hcL⟩, hL'⟩ := hL
    obtain ⟨⟨cR, hcR⟩, hR'⟩ := hR
    obtain ⟨⟨cB, hcB⟩, hB'⟩ := hB
    obtain ⟨F, rfl, rfl, rfl⟩ :=
      coslice.ComparisonSpan.exists_of_isColimit (isPushout i n) q cL cR hcB
    have : Mono (l i n) := inferInstanceAs (Mono (Limits.Sigma.map
      (fun (_ : Cell i n) ↦ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)))
    refine (F.forall_isColimit_map_iff G hcL hcR hcB ((hL' _ hcL).of_val_eq ?_)
      ((hR' _ hcR).of_val_eq ?_) ((hB' _ hcB).of_val_eq ?_)).2 (hpush' F.pointSpan)
    · rw [coslice.ComparisonSpan.map_coconeLeft, coslice.objEquiv_map_app_coe]
    · rw [coslice.ComparisonSpan.map_coconeRight, coslice.objEquiv_map_app_coe]
    · have e := yonedaEquiv_comp (stdSimplex.δ 1 ≫ horn₂₀.ι₀₁ ≫ F.span)
        (coslice.map (𝟙 _) G (q := l i n ≫ b i n ≫ q ≫ G)
          (by simp only [Category.id_comp, Category.assoc]))
      replace e := (congrArg yonedaEquiv ((Category.assoc _ _ _).trans
        (congrArg (stdSimplex.δ 1 ≫ ·) (Category.assoc _ _ _)))).symm.trans e
      rw [coslice.ComparisonSpan.map_span, e, coslice.objEquiv_map_app_coe]

include hpush hsum in
private lemma preservesColimitsUnder
    (hpush' : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ X), PreservesColimitsUnder q G)
    (hsum' : ∀ (I : Type u), HasCardinalLT I κ → ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X),
      PreservesColimitsUnder q G)
    (hκ : Cardinal.aleph0 < κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ X) :
    PreservesColimitsUnder p G := fun c hc ↦
  coslice.isColimit_map_of_iSup_eq_top G K.iSup_skeleton
    (fun n ↦ exists_isColimit_skeleton hpush hsum hK n p)
    (fun n c hc ↦ (preservesColimitsUnder_skeleton hpush hsum hpush' hsum' hK n p c hc).of_val_eq
      (by rw [coslice.objEquiv_map_app_coe]))
    (fun s ↦ by
      have h := preservesColimitsUnder_skeleton hpush hsum hpush' hsum'
        (infiniteSpine.hasCardinalLT_N hκ) 2 s
      rw [skeleton_eq_top_of_hasDimensionLT] at h
      exact fun d hd ↦ PreservesColimitsUnder.of_isIso (Subcomplex.topIso _).hom h d hd) hc

variable (G)

include hpush hsum in
/-- **Preservation of colimits from pushouts and coproducts** (HTT, Proposition 4.4.2.7). Let `X` be
a quasicategory with pushouts and `κ`-small coproducts. A functor that preserves pushouts and
`κ`-small coproducts preserves the colimits of all diagrams on `κ`-small simplicial sets. -/
theorem isColimit_map_of_pushouts_and_coproducts
    (hpush' : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ X) (c : (coslice q) _⦋0⦌), coslice.IsColimit q c →
      coslice.IsColimit (q ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ c))
    (hsum' : ∀ (I : Type u), HasCardinalLT I κ → ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ X)
      (c : (coslice q) _⦋0⦌), coslice.IsColimit q c →
        coslice.IsColimit (q ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ c))
    (hκ : Cardinal.aleph0 < κ) (hK : HasCardinalLT K.N κ) {p : K ⟶ X} {c : (coslice p) _⦋0⦌}
    (hc : coslice.IsColimit p c) :
    coslice.IsColimit (p ≫ G) ((coslice.map (𝟙 K) G (Category.id_comp _)).app _ c) :=
  preservesColimitsUnder hpush hsum hpush' hsum' hκ hK p c hc

end SSet

namespace SSet

/-- Let `κ` be an uncountable regular cardinal. A functor from a quasicategory with `κ`-small
colimits that preserves pushouts and `κ`-small coproducts preserves `κ`-small colimits. -/
theorem preservesCardinalSmallColimits_of_pushouts_and_coproducts {κ : Cardinal.{w}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] [C.HasCardinalSmallColimits κ] (G : C ⟶ D)
    (hpush : ∀ (q : (Λ[2, 0] : SSet.{u}) ⟶ C) (c : (coslice q) _⦋0⦌),
      coslice.IsColimit q c →
        coslice.IsColimit (q ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ c))
    (hsum : ∀ (I : Type u), HasCardinalLT I κ →
      ∀ (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{u})) ⟶ C) (c : (coslice q) _⦋0⦌),
      coslice.IsColimit q c →
        coslice.IsColimit (q ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ c)) :
    PreservesCardinalSmallColimits G κ where
  isColimit_map K hK p q h c hc := by
    obtain rfl : p ≫ G = q := by rw [← h, Category.id_comp]
    have hf (X : SSet.{u}) [X.Finite] : HasCardinalLT X.N κ :=
      hasCardinalLT_of_finite _ κ hκ.le
    exact isColimit_map_of_pushouts_and_coproducts G
      (fun q ↦ HasCardinalSmallColimits.exists_isColimit κ (hf _) q)
      (fun I hI q ↦ HasCardinalSmallColimits.exists_isColimit κ
        (hasCardinalLT_N_sigma hI fun _ ↦ hf _) q) hpush hsum hκ hK hc

/-- A functor from a quasicategory with small colimits that preserves pushouts and small coproducts
preserves small colimits (HTT, Proposition 4.4.2.7). -/
theorem preservesColimitsOfSize_of_pushouts_and_coproducts {C D : SSet.{max w u}} [Quasicategory C]
    [Quasicategory D] [HasColimitsOfSize.{w, u} C] (G : C ⟶ D)
    (hpush : ∀ (q : (Λ[2, 0] : SSet.{max w u}) ⟶ C) (c : (coslice q) _⦋0⦌),
      coslice.IsColimit q c →
        coslice.IsColimit (q ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ c))
    (hsum : ∀ (I : Type (max w u)) [Small.{w} I]
      (q : (∐ fun _ : I ↦ (Δ[0] : SSet.{max w u})) ⟶ C) (c : (coslice q) _⦋0⦌),
      coslice.IsColimit q c →
        coslice.IsColimit (q ≫ G) ((coslice.map (𝟙 _) G (Category.id_comp _)).app _ c)) :
    PreservesColimitsOfSize.{w, u} G where
  isColimit_map K p q h c hc := by
    obtain rfl : p ≫ G = q := by rw [← h, Category.id_comp]
    have := small_sigma_uliftFunctor.{w, w, u} K
    exact isColimit_map_of_pushouts_and_coproducts (κ := Cardinal.univ.{w, w + 1}) G
      (fun q ↦ HasColimitsOfSize.exists_isColimit_of_small.{w, u} q)
      (fun I hI q ↦
        have := hasCardinalLT_univ_iff.1 hI
        have := small_sigma_stdSimplex.{w, max w u} 0
        have := small_sigma_coproduct.{w} (fun _ : I ↦ (Δ[0] : SSet.{max w u}))
        HasColimitsOfSize.exists_isColimit_of_small.{w, u} q) hpush
      (fun I hI ↦ have := hasCardinalLT_univ_iff.1 hI; hsum I) Cardinal.aleph0_lt_univ
        (hasCardinalLT_univ_N _) hc

end SSet
