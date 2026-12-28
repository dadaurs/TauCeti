/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.UnfurlingLift
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.InnerHorn
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# The unfurling is a coCartesian fibration

Let `p : X ⟶ S` be an inner fibration over a quasicategory and `g : Tw(T) ⟶ S` a map such that
`SSet.IsUnfurlable p g` holds: the images of the edges which decrease the upper endpoint of an
interval have `p`-Cartesian lifts, the images of the edges which increase the lower endpoint have
`p`-coCartesian lifts, and pushforward along the latter preserves Cartesian edges over the former.
We show that the projection of the unfurling of `p` along `g` to `T` is a coCartesian fibration
(`SSet.IsUnfurlable.coCartesianFibration_proj`). An edge of the unfurling is a span `x ⟵ w ⟶ y` in
`X` whose first leg is Cartesian, and it is coCartesian if its second leg is coCartesian
(`SSet.IsUnfurlable.isCoCartesian_proj`).

If `g` is the canonical map from the twisted arrows of the correspondences in `S` to `S`, this is
Barwick's theorem that a fibration whose pullback functors have left adjoints satisfying base change
defines a functor on correspondences.

## References

* C. Barwick, *Spectral Mackey functors and equivariant algebraic K-theory (I)*, Section 11.
* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 3.3.3.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet

open corr unfurling

variable {X S T : SSet.{u}} {p : X ⟶ S} {g : twistedArrow.obj T ⟶ S}

namespace corr

variable {N : ℕ} {k : Fin (N + 3)}

lemma hornSupport_sup_range_eq_innerHorn (h : total.{u} N ≤ lowerPart k) :
    Subcomplex.range (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} k) ⊔
      Subcomplex.range (yonedaEquiv.symm (nerve.edgeLE h)) = innerHorn k := by
  have hr : Subcomplex.range (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} k) =
    properIntervals.hornSupport k := range_hornInclusion k
  rw [hr]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro ⟨⟨n⟩⟩ s ⟨r, hr, hs⟩ hm
      obtain ⟨_, ⟨i, rfl⟩, hi | hi⟩ := hm.1 r.val (by omega) (fun e ↦ hr (Fin.ext e))
      · exact (hs i).1 (Fin.ext hi)
      · exact (hs i).2 (Fin.ext hi)
    · rintro ⟨⟨n⟩⟩ s hs hm
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hm.2
      exact ((nerve.mem_range_edgeLE h s).1 hs i).elim hi.1 hi.2
  · rintro ⟨⟨n⟩⟩ s hs
    by_cases h' : ∃ r : Fin (N + 3), r ≠ k ∧ ∀ i, properIntervals.supported {r}ᶜ (s.obj i)
    · exact .inl h'
    refine .inr ((nerve.mem_range_edgeLE h s).2 fun i ↦ ?_)
    by_contra! hi
    refine hs ⟨fun r hr hr' ↦ ?_, _, ⟨i, rfl⟩, hi⟩
    by_contra! hc
    exact h' ⟨⟨r, by omega⟩, fun e ↦ hr' (congrArg Fin.val e), fun j ↦
      ⟨fun e ↦ (hc _ ⟨j, rfl⟩).1 (congrArg Fin.val e),
        fun e ↦ (hc _ ⟨j, rfl⟩).2 (congrArg Fin.val e)⟩⟩

lemma hornInclusion_obj {n d : ℕ} {k : Fin (n + 1)}
    (a : (twistedArrow.obj (Λ[n, k] : SSet.{u})) _⦋d⦌) :
    ∃ r ≠ k, ∀ j, Index.lo (((hornInclusion k).app _ a).obj j) ≠ r ∧
      Index.hi (((hornInclusion k).app _ a).obj j) ≠ r := by
  obtain ⟨r, hr, h⟩ := (range_hornInclusion.{u} k).le _ ⟨a, rfl⟩
  exact ⟨r, hr, fun j ↦ ⟨fun e ↦ (h j).1 (Fin.ext e), fun e ↦ (h j).2 (Fin.ext e)⟩⟩

lemma exists_hornInclusion_eq_mk₀ {n : ℕ} {k i j r : Fin (n + 1)} (h : i ≤ j) (hr : r ≠ k)
    (hi : i ≠ r) (hj : j ≠ r) :
    ∃ v : (twistedArrow.obj (Λ[n, k] : SSet.{u})) _⦋0⦌,
      (hornInclusion k).app _ v = ComposableArrows.mk₀ (interval (n := ⦋n⦌) i j h) :=
  (range_hornInclusion.{u} k).ge _ ⟨r, hr, fun _ ↦ ⟨hi, hj⟩⟩

end corr

namespace IsUnfurlable

variable [Quasicategory S] [InnerFibration p] (H : IsUnfurlable p g)

section Diagram

variable {n : ℕ} {t : T _⦋n⦌} {s : shape.obj ⦋n⦌ ⟶ X} (hs : s ≫ p = diagram g t)
  {i j l c : Fin (n + 1)}

lemma isCartesian_verticalEdge_self (h : i ≤ j) :
    (Edge.mk' (s.app _ (corr.verticalEdge (n := ⦋n⦌) h (le_refl j)))).IsCartesian p := by
  let v : (shape.{u}.obj ⦋n⦌) _⦋0⦌ := ComposableArrows.mk₀ (interval (n := ⦋n⦌) i j h)
  refine ((Edge.isEquivalence_id (s.app _ v)).isCartesian p).of_edge_eq ?_
  rw [Edge.id_edge, ← σ_naturality_apply]
  exact congrArg (s.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))

include H hs

/-- If the edges from `[i, l]` and `[i, j]` to `[i, c]` are Cartesian, then so is the edge from
`[i, l]` to `[i, j]`. -/
lemma isCartesian_verticalEdge_of_comp (h : i ≤ c) (e : c ≤ j) (h' : j ≤ l)
    (h₁ : (Edge.mk' (s.app _ (corr.verticalEdge (n := ⦋n⦌) h e))).IsCartesian p)
    (h₂ : (Edge.mk' (s.app _ (corr.verticalEdge (n := ⦋n⦌) h (e.trans h')))).IsCartesian p) :
    (Edge.mk' (s.app _ (corr.verticalEdge (n := ⦋n⦌) (h.trans e) h'))).IsCartesian p := by
  have hpe (e₀ : (shape.obj ⦋n⦌) _⦋1⦌) : p.app _ (s.app _ e₀) = (diagram g t).app _ e₀ :=
    ConcreteCategory.congr_hom (congr_app hs _) e₀
  obtain ⟨f, hf, hf', hfc⟩ := H.exists_vertical_lift t (h.trans e) h'
    (X.δ 0 (s.app _ (corr.verticalEdge (n := ⦋n⦌) (h.trans e) h'))) (by
      rw [δ_naturality_apply, hpe])
  exact nerve.isCartesian_of_comp s (x := interval (n := ⦋n⦌) i l _)
    (y := interval (n := ⦋n⦌) i j _) (z := interval (n := ⦋n⦌) i c _)
    ⟨le_rfl, h'⟩ ⟨le_rfl, e⟩ h₁ h₂ ⟨f, hf, hf'.trans (hpe _).symm, hfc⟩

end Diagram

variable {N : ℕ}

include H

/-- The projection of the unfurling has the right lifting property for inner horns. -/
theorem exists_lift_innerHorn {k : Fin (N + 3)} (hk₀ : 0 < (k : ℕ)) (hk : (k : ℕ) < N + 2)
    (σ₀ : (Λ[N + 2, k] : SSet) ⟶ unfurling p g) (τ : Δ[N + 2] ⟶ T)
    (h : σ₀ ≫ unfurling.proj p g = Λ[N + 2, k].ι ≫ τ) :
    ∃ σ : Δ[N + 2] ⟶ unfurling p g, Λ[N + 2, k].ι ≫ σ = σ₀ ∧ σ ≫ unfurling.proj p g = τ := by
  have hmono : Mono (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} k) :=
    inferInstanceAs (Mono (hornInclusion.{u} k))
  have hα := unfurling.hornDiagram_comp h
  have hαp (d : ℕ) (z : (twistedArrow.obj (Λ[N + 2, k] : SSet.{u})) _⦋d⦌) :
      p.app _ ((unfurling.hornDiagram σ₀).app _ z) =
        (diagram g (yonedaEquiv τ)).app _ ((hornInclusion k).app _ z) :=
    ConcreteCategory.congr_hom (congr_app hα _) z
  have hl₀ : Fin.last (N + 2) ≠ 0 := by simp [Fin.ext_iff]
  have hlk : Fin.last (N + 2) ≠ k := fun e ↦ by rw [← e, Fin.val_last] at hk; omega
  have hk0 : 0 ≠ k := fun e ↦ by rw [← e] at hk₀; exact lt_irrefl _ hk₀
  have hkl : k < Fin.last (N + 2) := Fin.lt_last_iff_ne_last.2 hlk.symm
  have hle : total.{u} N ≤ lowerPart k := ⟨le_rfl, hkl.le⟩
  have hne : total.{u} N ≠ lowerPart k := fun e ↦ hlk (Fin.ext (congrArg Index.hi e))
  -- The edge from `[0, N + 2]` to `[0, k]`.
  obtain ⟨f, hfp, hfc, hf⟩ : ∃ f : X _⦋1⦌,
      p.app _ f = (diagram g (yonedaEquiv τ)).app _ (nerve.edgeLE hle) ∧
        (Edge.mk' f).IsCartesian p ∧ nerve.CompatibleEdge (P := Index.{u} ⦋N + 2⦌)
          (hornInclusion k) (unfurling.hornDiagram σ₀) hle f := by
    by_cases hr : ∃ r : Fin (N + 3), r ≠ k ∧ 0 ≠ r ∧ Fin.last (N + 2) ≠ r
    · obtain ⟨r, hr, hr₀, hr₁⟩ := hr
      obtain ⟨z, hz, hzc⟩ := unfurling.exists_verticalEdge σ₀ (Fin.zero_le k) hkl.le hr hr₀ hr.symm
        hr₁
      exact ⟨_, (hαp _ z).trans (congrArg _ hz), hzc, .inl ⟨z, hz, rfl⟩⟩
    · obtain ⟨v, hv⟩ := exists_hornInclusion_eq_mk₀.{u} (Fin.zero_le k) hlk hl₀.symm hlk.symm
      obtain ⟨f, hf, hf', hfc⟩ := H.exists_vertical_lift (yonedaEquiv τ) (Fin.zero_le k) hkl.le
        ((unfurling.hornDiagram σ₀).app _ v) (by
          rw [hαp, ← δ_naturality_apply]
          exact congrArg _ (hv.trans (ComposableArrows.ext₀ rfl)))
      refine ⟨f, hf', hfc, .inr (.inl ⟨v, hv, hf.symm, fun n a j e ↦ ?_⟩)⟩
      obtain ⟨r, hr', h'⟩ := hornInclusion_obj a
      refine hr ⟨r, hr', fun e' ↦ (h' j).1 ?_, fun e' ↦ (h' j).2 ?_⟩
      · exact (congrArg Index.lo e).trans (congrArg Fin.val e')
      · exact (congrArg Index.hi e).trans (congrArg Fin.val e')
  obtain ⟨a, ha, ha', hap⟩ := hf.exists_extension (P := Index.{u} ⦋N + 2⦌) hα hne
    (hornSupport_sup_range_eq_innerHorn hle) hfp
  obtain ⟨l, hl, hlp⟩ := corr.exists_lift_innerHorn p hk₀ hk a (diagram g (yonedaEquiv τ)) hap (by
    intro i j hi hj hm
    by_cases hc : i = 0 ∧ j = Fin.last (N + 2)
    · obtain ⟨rfl, rfl⟩ := hc
      exact hfc.of_edge_eq (ha' hm).symm
    · obtain ⟨r, hr, hri, hrj⟩ : ∃ r : Fin (N + 3), r ≠ k ∧ i ≠ r ∧ j ≠ r := by
        by_cases hi₀ : i = 0
        · exact ⟨Fin.last _, hlk, hi₀ ▸ hl₀.symm, fun e ↦ hc ⟨hi₀, e⟩⟩
        · exact ⟨0, hk0, hi₀, fun e ↦ absurd hj (by simp [e])⟩
      obtain ⟨z, hz, hzc⟩ := unfurling.exists_verticalEdge σ₀ hi hj.le hr hri hr.symm hrj
      refine hzc.of_edge_eq ?_
      refine (ConcreteCategory.congr_hom (congr_app ha _) z).symm.trans ?_
      exact congrArg (a.app _) (Subtype.ext hz))
  have hul : hornInclusion k ≫ l = unfurling.hornDiagram σ₀ := by
    rw [← ha, ← hl, ← Category.assoc]
    rfl
  have hlf : l.app _ (nerve.edgeLE hle) = f := by
    have hm : nerve.edgeLE hle ∈ (innerHorn k).obj _ :=
      (hornSupport_sup_range_eq_innerHorn hle).le _
        (.inr ((nerve.mem_range_edgeLE hle _).2 fun j ↦ by
          fin_cases j
          exacts [.inl rfl, .inr rfl]))
    rw [← ha' hm, ← hl]
    rfl
  -- The vertical edges given by the horn.
  have hv {i j m r : Fin (N + 3)} (h : i ≤ j) (e : j ≤ m) (hr : r ≠ k) (hi : i ≠ r) (hj : j ≠ r)
      (hm : m ≠ r) :
      (Edge.mk' (l.app _ (corr.verticalEdge (n := ⦋N + 2⦌) h e))).IsCartesian p := by
    obtain ⟨z, hz, hzc⟩ := unfurling.exists_verticalEdge σ₀ h e hr hi hj hm
    refine hzc.of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.mk'_edge, ← hz, ← hul]
    rfl
  refine unfurling.exists_lift_of_shapeMap h l hul hlp fun i j m h e ↦ ?_
  change Fin (N + 3) at i j m
  obtain rfl | hm := eq_or_ne j m
  · exact isCartesian_verticalEdge_self h
  have hjm : j < m := lt_of_le_of_ne e hm
  by_cases hi : i = 0
  swap
  · exact hv h e hk0 hi (fun e ↦ hi (Fin.le_zero_iff.1 (e ▸ h)))
      (fun e' ↦ hi (Fin.le_zero_iff.1 (e' ▸ h.trans e)))
  subst hi
  have hjl : j ≠ Fin.last _ := (hjm.trans_le (Fin.le_last m)).ne
  by_cases hm : m = Fin.last _
  swap
  · exact hv h e hlk hl₀.symm hjl hm
  subst hm
  rcases le_total j k with hjk | hjk
  · exact nerve.isCartesian_comp l (x := total N) (y := lowerPart k)
      (z := interval (n := ⦋N + 2⦌) 0 j h) hle ⟨le_rfl, hjk⟩ (hfc.of_edge_eq hlf.symm)
      (hv h hjk hlk hl₀.symm hjl hlk.symm)
  · exact H.isCartesian_verticalEdge_of_comp hlp (Fin.zero_le k) hjk e
      (hv _ _ hlk hl₀.symm hlk.symm hjl) (hfc.of_edge_eq hlf.symm)

/-- The projection of the unfurling is an inner fibration. -/
theorem innerFibration_proj : InnerFibration (unfurling.proj p g) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨k, hk₀, hk⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := H.exists_lift_innerHorn (Fin.lt_def.1 hk₀) (Fin.lt_def.1 hk) a b sq.w
  exact ⟨⟨σ, h₁, h₂⟩⟩

/-- In a horn of the unfurling whose edge from `0` to `1` has a coCartesian second leg, the edges
from `[0, l]` to `[1, l]` are coCartesian. -/
lemma exists_horizontalEdge (σ₀ : (Λ[N + 2, 0] : SSet) ⟶ unfurling p g)
    (hσ : (Edge.mk' ((shapeMap (σ₀.app _ (hornEdge N))).app _ (horizontalEdge (n := ⦋1⦌)
      (i := 0) (j := 1) (l := 1) (by decide) (by decide)))).IsCoCartesian p)
    {l r : Fin (N + 3)} (hl : 1 ≤ l) (hr : r ≠ 0) (h₁ : 1 ≠ r) (h₂ : l ≠ r) :
    ∃ z : (twistedArrow.obj (Λ[N + 2, 0] : SSet.{u})) _⦋1⦌,
      (hornInclusion 0).app _ z = horizontalEdge (n := ⦋N + 2⦌) (Fin.zero_le 1) hl ∧
        (Edge.mk' ((hornDiagram σ₀).app _ z)).IsCoCartesian p := by
  let y : (Λ[N + 2, 0] : SSet.{u}) _⦋2⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp 0 1 l (Fin.zero_le 1) hl),
      (mem_horn_iff_notMem_range (d := 2) _ 0).mpr ⟨r, hr, by
        rintro ⟨c, hc⟩
        fin_cases c
        exacts [hr hc.symm, h₁ hc, h₂ hc]⟩⟩
  obtain ⟨z, hz, hz'⟩ := exists_hornInclusion_app_eq y
    (horizontalEdge (n := ⦋2⦌) (i := 0) (j := 1) (l := 2) (by decide) (by decide))
  refine ⟨z, hz.trans (shape_map_horizontalEdge _ _ _), ?_⟩
  rw [hz' (hornDiagram σ₀), diagram_hornDiagram]
  refine H.isCoCartesian_horizontalEdge (n := 2) _ (shapeMap_comp (σ₀.app _ y))
    (hasCartesianVerticalEdges_shapeMap _) (i := 0) (j := 1) (m := 1) (l := 2) (by decide)
      (by decide) (by decide) (hσ.of_edge_eq ?_)
  have hy : hornEdge N = (Λ[N + 2, 0] : SSet.{u}).map
      (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide)).op y := by
    refine Subtype.ext (stdSimplex.ext _ _ fun c ↦ ?_)
    fin_cases c <;> rfl
  rw [Edge.mk'_edge, Edge.mk'_edge, hy, σ₀.naturality_apply, shapeMap_map]
  exact congrArg _ (shape_map_horizontalEdge.{u} (SimplexCategory.mkOfLe (n := 2) 0 1 (by decide))
    (i := 0) (j := 1) (l := 1) (by decide) (by decide))

/-- Horns `Λ[N + 2, 0]` in the unfurling whose edge from `0` to `1` has a coCartesian second leg can
be filled over any given filling in `T`. -/
theorem exists_lift_horn_zero (σ₀ : (Λ[N + 2, 0] : SSet) ⟶ unfurling p g) (τ : Δ[N + 2] ⟶ T)
    (h : σ₀ ≫ unfurling.proj p g = Λ[N + 2, 0].ι ≫ τ)
    (hσ : (Edge.mk' ((shapeMap (σ₀.app _ (hornEdge N))).app _ (horizontalEdge (n := ⦋1⦌)
      (i := 0) (j := 1) (l := 1) (by decide) (by decide)))).IsCoCartesian p) :
    ∃ σ : Δ[N + 2] ⟶ unfurling p g, Λ[N + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ unfurling.proj p g = τ := by
  have hmono : Mono (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} 0) :=
    inferInstanceAs (Mono (hornInclusion.{u} 0))
  have hα := unfurling.hornDiagram_comp h
  have hαp (d : ℕ) (z : (twistedArrow.obj (Λ[N + 2, 0] : SSet.{u})) _⦋d⦌) :
      p.app _ ((unfurling.hornDiagram σ₀).app _ z) =
        (diagram g (yonedaEquiv τ)).app _ ((hornInclusion 0).app _ z) :=
    ConcreteCategory.congr_hom (congr_app hα _) z
  have hl₀ : Fin.last (N + 2) ≠ 0 := by simp [Fin.ext_iff]
  have hl₁ : 1 ≠ Fin.last (N + 2) := by simp [Fin.ext_iff]
  have h₁₀ : (1 : Fin (N + 3)) ≠ 0 := by simp
  have hle := total_le_upperPart.{u} (N := N)
  have hne : total.{u} N ≠ upperPart N := fun e ↦ h₁₀ (Fin.ext (congrArg Index.lo e)).symm
  -- The edge from `[0, N + 2]` to `[1, N + 2]`.
  obtain ⟨f, hfp, hfc, hf⟩ : ∃ f : X _⦋1⦌,
      p.app _ f = (diagram g (yonedaEquiv τ)).app _ (nerve.edgeLE hle) ∧
        (Edge.mk' f).IsCoCartesian p ∧ nerve.CompatibleEdge (P := Index.{u} ⦋N + 2⦌)
          (hornInclusion 0) (unfurling.hornDiagram σ₀) hle f := by
    by_cases hr : ∃ r : Fin (N + 3), r ≠ 0 ∧ 1 ≠ r ∧ Fin.last (N + 2) ≠ r
    · obtain ⟨r, hr, hr₀, hr₁⟩ := hr
      obtain ⟨z, hz, hzc⟩ := H.exists_horizontalEdge σ₀ hσ (Fin.le_last 1) hr hr₀ hr₁
      exact ⟨_, (hαp _ z).trans (congrArg _ hz), hzc, .inl ⟨z, hz, rfl⟩⟩
    · obtain ⟨v, hv⟩ := exists_hornInclusion_eq_mk₀.{u} (Fin.zero_le (Fin.last (N + 2))) h₁₀
        h₁₀.symm hl₁.symm
      obtain ⟨f, hf, hf', hfc⟩ := H.exists_horizontal_lift (yonedaEquiv τ) (Fin.zero_le 1)
        (Fin.le_last 1) ((unfurling.hornDiagram σ₀).app _ v) (by
          rw [hαp, ← δ_naturality_apply]
          exact congrArg _ (hv.trans (ComposableArrows.ext₀ rfl)))
      refine ⟨f, hf', hfc, .inr (.inr ⟨v, hv, hf.symm, fun n a j e ↦ ?_⟩)⟩
      obtain ⟨r, hr', h'⟩ := hornInclusion_obj a
      refine hr ⟨r, hr', fun e' ↦ (h' j).1 ?_, fun e' ↦ (h' j).2 ?_⟩
      · exact (congrArg Index.lo e).trans (congrArg Fin.val e')
      · exact (congrArg Index.hi e).trans (congrArg Fin.val e')
  have hW : Subcomplex.range (Y := nerve (Index.{u} ⦋N + 2⦌)) (hornInclusion.{u} 0) ⊔
      Subcomplex.range (yonedaEquiv.symm (nerve.edgeLE hle)) = outerHorn N := by
    rw [← hornSupport_sup_eq, edgeLE_eq_firstStep, Equiv.symm_apply_apply]
    exact congrArg (· ⊔ _) (range_hornInclusion _)
  obtain ⟨a, ha, ha', hap⟩ := hf.exists_extension (P := Index.{u} ⦋N + 2⦌) hα hne hW hfp
  obtain ⟨l, hl, hlp⟩ := exists_lift_outerHorn p a (diagram g (yonedaEquiv τ)) hap
    (hfc.of_edge_eq (ha' firstEdge_mem).symm) (by
      obtain ⟨z, hz, hzc⟩ := unfurling.exists_verticalEdge σ₀ (le_refl 0) (Fin.zero_le 1) hl₀
        hl₀.symm hl₀.symm hl₁
      refine hzc.of_edge_eq ?_
      refine (ConcreteCategory.congr_hom (congr_app ha _) z).symm.trans ?_
      exact congrArg (a.app _) (Subtype.ext hz))
  have hul : hornInclusion 0 ≫ l = unfurling.hornDiagram σ₀ := by
    rw [← ha, ← hl, ← Category.assoc]
    rfl
  have hlf : l.app _ (nerve.edgeLE hle) = f := by
    rw [← ha' firstEdge_mem, ← hl]
    rfl
  -- The vertical edges given by the horn.
  have hv {i j m r : Fin (N + 3)} (h : i ≤ j) (e : j ≤ m) (hr : r ≠ 0) (hi : i ≠ r) (hj : j ≠ r)
      (hm : m ≠ r) :
      (Edge.mk' (l.app _ (corr.verticalEdge (n := ⦋N + 2⦌) h e))).IsCartesian p := by
    obtain ⟨z, hz, hzc⟩ := unfurling.exists_verticalEdge σ₀ h e hr hi hj hm
    refine hzc.of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.mk'_edge, ← hz, ← hul]
    rfl
  -- The vertical edges to `[0, 0]`, and then those from `[0, m]` to `[0, j]`.
  have hv₀ (m : Fin (N + 3)) : (Edge.mk' (l.app _ (corr.verticalEdge (n := ⦋N + 2⦌)
      (le_refl 0) (Fin.zero_le m)))).IsCartesian p := by
    by_cases hm : m = 1
    · exact hv _ _ hl₀ hl₀.symm hl₀.symm (hm ▸ hl₁)
    · exact hv _ _ h₁₀ h₁₀.symm h₁₀.symm hm
  have hv₁ {j m : Fin (N + 3)} (e : j ≤ m) : (Edge.mk' (l.app _ (corr.verticalEdge
      (n := ⦋N + 2⦌) (Fin.zero_le j) e))).IsCartesian p :=
    H.isCartesian_verticalEdge_of_comp hlp (le_refl 0) (Fin.zero_le j) e (hv₀ j) (hv₀ m)
  -- The edges from `[0, m]` to `[1, m]`.
  have hh {m : Fin (N + 3)} (hm : 1 ≤ m) : (Edge.mk' (l.app _ (horizontalEdge (n := ⦋N + 2⦌)
      (Fin.zero_le 1) hm))).IsCoCartesian p := by
    by_cases hm' : m = Fin.last _
    · subst hm'
      exact hfc.of_edge_eq hlf.symm
    · obtain ⟨z, hz, hzc⟩ := H.exists_horizontalEdge σ₀ hσ hm hl₀ hl₁ hm'
      refine hzc.of_edge_eq ?_
      rw [Edge.mk'_edge, Edge.mk'_edge, ← hz, ← hul]
      rfl
  refine unfurling.exists_lift_of_shapeMap h l hul hlp fun i j m h e ↦ ?_
  change Fin (N + 3) at i j m
  by_cases hi : i = 0
  · subst hi
    exact hv₁ e
  by_cases hi₁ : i = 1
  · subst hi₁
    exact H.isCartesian_verticalEdge _ hlp (Fin.zero_le 1) h e (hh _) (hh _) (hv₁ e)
  · have h1 : 1 < i := lt_of_le_of_ne (Fin.one_le_of_ne_zero hi) (Ne.symm hi₁)
    exact hv h e h₁₀ hi₁ (h1.trans_le h).ne' (h1.trans_le (h.trans e)).ne'

/-- An edge of the unfurling, that is a span in `X` whose first leg is `p`-Cartesian, is coCartesian
over `T` if its second leg is `p`-coCartesian. -/
theorem isCoCartesian_proj {x y : (unfurling p g) _⦋0⦌} (f : (unfurling p g).Edge x y)
    (hf : (Edge.mk' ((shapeMap f.edge).app _ (horizontalEdge (n := ⦋1⦌)
      (i := 0) (j := 1) (l := 1) (by decide) (by decide)))).IsCoCartesian p) :
    f.IsCoCartesian (unfurling.proj p g) := by
  refine Edge.isCoCartesian_of_hornFilling_zero f _ fun N σ₀ τ hσ hτ ↦ ?_
  exact H.exists_lift_horn_zero σ₀ τ hτ (by rwa [hσ])

/-- Spans in `X` with Cartesian first leg and coCartesian second leg lift the edges of `T`. -/
lemma exists_isCoCartesian_lift_proj {x : (unfurling p g) _⦋0⦌} {t : T _⦋0⦌}
    (e : T.Edge ((unfurling.proj p g).app _ x) t) :
    ∃ (y : (unfurling p g) _⦋0⦌) (f : (unfurling p g).Edge x y),
      (Edge.mk' ((shapeMap f.edge).app _ (horizontalEdge (n := ⦋1⦌)
        (i := 0) (j := 1) (l := 1) (by decide) (by decide)))).IsCoCartesian p ∧
        (f.map (unfurling.proj p g)).edge = e.edge := by
  let v₀ : (shape.{u}.obj ⦋0⦌) _⦋0⦌ := ComposableArrows.mk₀ (interval 0 0 le_rfl)
  -- The two legs.
  have hx : p.app _ ((shapeMap x).app _ v₀) = S.δ 0 ((diagram g e.edge).app _
      (corr.verticalEdge (n := ⦋1⦌) (i := 0) (j := 0) (l := 1) (by decide) (by decide))) := by
    have h₁ : p.app _ ((shapeMap x).app _ v₀) =
        (diagram g ((unfurling.proj p g).app _ x)).app _ v₀ :=
      ConcreteCategory.congr_hom (congr_app (shapeMap_comp x) _) v₀
    have h₂ : diagram g ((unfurling.proj p g).app _ x) =
        shape.map (SimplexCategory.δ 1) ≫ diagram g e.edge :=
      (congrArg (diagram g) e.src_eq).symm.trans (diagram_map g (SimplexCategory.δ 1) e.edge)
    rw [h₁, h₂, ← δ_naturality_apply]
    exact congrArg ((diagram g e.edge).app _) (ComposableArrows.ext₀ rfl)
  obtain ⟨f₁, hf₁, hf₁', hc₁⟩ := H.exists_vertical_lift e.edge (by decide) (by decide) _ hx
  obtain ⟨f₂, hf₂, hf₂', hc₂⟩ := H.exists_horizontal_lift e.edge (i := 0) (j := 1) (l := 1)
    (by decide) (by decide) (X.δ 1 f₁) (by
      rw [δ_naturality_apply, hf₁', ← δ_naturality_apply, ← δ_naturality_apply]
      exact congrArg ((diagram g e.edge).app _) (ComposableArrows.ext₀ rfl))
  obtain ⟨s, hl, hr⟩ := exists_diagram (l := yonedaEquiv.symm f₁) (r := yonedaEquiv.symm f₂) (by
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hf₂])
  have hleft : yonedaEquiv left = corr.verticalEdge.{u} (n := ⦋1⦌) (i := 0) (j := 0) (l := 1)
      (by decide) (by decide) := ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hright : yonedaEquiv right = horizontalEdge.{u} (n := ⦋1⦌) (i := 0) (j := 1) (l := 1)
      (by decide) (by decide) := ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)
  have hs₁ : s.app _ (corr.verticalEdge (n := ⦋1⦌) (i := 0) (j := 0) (l := 1)
      (by decide) (by decide)) = f₁ := by
    rw [← hleft, ← yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
  have hs₂ : s.app _ (horizontalEdge (n := ⦋1⦌) (i := 0) (j := 1) (l := 1)
      (by decide) (by decide)) = f₂ := by
    rw [← hright, ← yonedaEquiv_comp, hr, Equiv.apply_symm_apply]
  have hsp : s ≫ p = diagram g e.edge := by
    refine leg_ext (yonedaEquiv.injective ?_) (yonedaEquiv.injective ?_)
    · rw [← Category.assoc, hl, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, hf₁',
        hleft]
    · rw [← Category.assoc, hr, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, hf₂',
        hright]
  have hsc : HasCartesianVerticalEdges p s := fun i j l h h' ↦ by
    obtain rfl | hne := eq_or_ne j l
    · exact isCartesian_verticalEdge_self (n := 1) h
    · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ l = 1 :=
        (by decide : ∀ i j l : Fin 2, i ≤ j → j ≤ l → j ≠ l → i = 0 ∧ j = 0 ∧ l = 1) i j l h h' hne
      exact hc₁.of_edge_eq hs₁.symm
  refine ⟨_, .mk (unfurling.mk (n := 1) e.edge s hsp hsc) ?_ rfl, hc₂.of_edge_eq hs₂.symm, rfl⟩
  refine unfurling.ext e.src_eq ?_
  rw [shape_zero_hom_eq_const (shapeMap x), shape_zero_hom_eq_const (shapeMap _)]
  refine congrArg const (Eq.trans ?_ hf₁)
  rw [← hs₁, ← δ_naturality_apply]
  exact congrArg (s.app _) (ComposableArrows.ext₀ rfl)

/-- **The unfurling is a coCartesian fibration.** Let `p : X ⟶ S` be an inner fibration over a
quasicategory and `g : Tw(T) ⟶ S` such that `IsUnfurlable p g` holds. Then the unfurling of `p` along
`g` is a coCartesian fibration over `T`. -/
theorem coCartesianFibration_proj : CoCartesianFibration (unfurling.proj p g) :=
  { H.innerFibration_proj with
    exists_isCoCartesian_lift := fun e ↦ by
      obtain ⟨y, f, hf, he⟩ := H.exists_isCoCartesian_lift_proj e
      exact ⟨y, f, H.isCoCartesian_proj f hf, he⟩ }

end IsUnfurlable

end SSet
