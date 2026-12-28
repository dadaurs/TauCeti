/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.RightFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Local
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.TrivialFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.VerticalPaths
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Boundary
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Fibrewise equivalences as spans of trivial fibrations

Let `g : X ⟶ W` be a map between coCartesian fibrations over `S` which preserves coCartesian edges
and is a categorical equivalence on fibres. The simplicial set `P` of pairs of a point `x` of `X`
and a vertical path of `W` starting at `g x` maps to `X` and to `W`, by the point `x` and by the end
of the path. Both maps are trivial fibrations, and the constant paths give a section of `P ⟶ X`
whose composite with `P ⟶ W` is `g`.

## Main results

* `SSet.CoCartesianFibration.exists_trivialFibration_span`: the span.
* `SSet.Edge.IsCoCartesian.map_of_rlp_monomorphisms`: trivial fibrations preserve coCartesian edges.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.3.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial

namespace SSet

variable {P X W S : SSet.{u}}

/-- **Trivial fibrations preserve coCartesian edges.** -/
theorem Edge.IsCoCartesian.map_of_rlp_monomorphisms {r : P ⟶ X} {q : X ⟶ S}
    (hr : (monomorphisms SSet.{u}).rlp r) {x y : P _⦋0⦌} {e : Edge x y}
    (he : e.IsCoCartesian (r ≫ q)) : (e.map r).IsCoCartesian q := by
  refine Edge.isCoCartesian_of_hornFilling_zero _ q fun n σ₀ τ hσ₀ hτ ↦ ?_
  -- Lift the horn to `P`, with initial edge `e`.
  let a := horn.edge.{u} (n + 2) 0 0 1 (Fin.zero_le _) (by simp)
  let α : Δ[1] ⟶ (Λ[n + 2, 0] : SSet.{u}) := yonedaEquiv.symm a
  have : Mono α := by
    let ρ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.Hom.mk
      ⟨fun i ↦ if i = 0 then 0 else 1, fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (Fin.le_zero_iff.1 (hj ▸ hij)) hi
        · exact le_rfl⟩)
    have h : α ≫ Λ[n + 2, 0].ι ≫ ρ = 𝟙 _ := by
      refine yonedaEquiv.injective (stdSimplex.ext _ _ fun i ↦ ?_)
      fin_cases i <;> rfl
    exact mono_of_mono_fac h
  have sq : CommSq (yonedaEquiv.symm e.edge) α r σ₀ := ⟨by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg _ hσ₀.symm⟩
  have := hr _ (monomorphisms.infer_property α)
  obtain ⟨σ, hσ, hσ'⟩ := he.exists_lift_horn_zero sq.lift (by
    have h := congrArg yonedaEquiv sq.fac_left
    rwa [yonedaEquiv_symm_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h) τ
    (by rw [sq.fac_right_assoc, hτ])
  exact ⟨σ ≫ r, by rw [reassoc_of% hσ, sq.fac_right], by rw [Category.assoc, hσ']⟩

namespace CoCartesianFibration

/-- Trivial fibrations are coCartesian fibrations. -/
lemma of_rlp_monomorphisms {r : P ⟶ X} (hr : (monomorphisms SSet.{u}).rlp r) :
    CoCartesianFibration r :=
  have := (rlp_monomorphisms_iff.1 hr).1
  (leftFibration_iff_coCartesianFibration_and_forall_isCoCartesian r).1 inferInstance |>.1

/-- The end of the paths in the span of a map `g` is an inner fibration. -/
private lemma innerFibration_target {q : X ⟶ S} {p : W ⟶ S} [InnerFibration q]
    [CoCartesianFibration p] {g : X ⟶ W} (hg : g ≫ p = q) :
    InnerFibration (pullback.snd g (verticalPaths.source p) ≫ verticalPaths.target p) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  let K := Λ[_, i]
  let φ := t ≫ pullback.snd _ _
  have hφ := verticalPaths.isVerticalHomotopy_homotopy φ
  have hφ₀ : φ ≫ verticalPaths.source p = t ≫ pullback.fst _ _ ≫ g := by
    rw [Category.assoc, ← pullback.condition]
  have hφ₁ : φ ≫ verticalPaths.target p = K.ι ≫ b := by rw [← sq.w, Category.assoc]
  have hφp : t ≫ pullback.fst _ _ ≫ q = K.ι ≫ b ≫ p := by
    rw [← hg, ← reassoc_of% hφ₀, ← reassoc_of% hφ₁, verticalPaths.target_comp]
  -- Extend the point of `X`, and then the path.
  have sqX : CommSq (t ≫ pullback.fst _ _) K.ι q (b ≫ p) := ⟨by rw [Category.assoc, hφp]⟩
  have := mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions h0 hn)
  obtain ⟨H, hH, hH₀, hH₁, hHp⟩ := exists_lift_homotopy_of_innerAnodyneExtensions p K
    (innerAnodyneExtensions.horn_ι h0 hn) (sqX.lift ≫ g) b (fst _ _ ≫ b ≫ p)
    (verticalPaths.homotopy φ) (by rw [verticalPaths.ι₀_homotopy, hφ₀, sqX.fac_left_assoc,
      Category.assoc]) (by rw [verticalPaths.ι₁_homotopy, hφ₁])
    (by rw [hφ.comp, verticalPaths.ι₀_homotopy_assoc, reassoc_of% hφ₀, hg, hφp,
      whiskerRight_fst_assoc])
    (by rw [reassoc_of% ι₀_fst, Category.assoc, hg, sqX.fac_right]) (by rw [reassoc_of% ι₁_fst])
  have hHv : IsVerticalHomotopy p H := by
    refine ⟨by rw [hHp, reassoc_of% ι₀_fst], fun z ↦ ?_⟩
    have hz : z ∈ K.obj _ := by
      rw [horn_obj_eq_univ i 0]
      trivial
    refine (hφ.isCoCartesian ⟨z, hz⟩).of_edge_eq ?_
    rw [Edge.mk'_edge, Edge.mk'_edge, ← hH, lift_whiskerRight_assoc, const_comp]
    rfl
  refine ⟨⟨pullback.lift sqX.lift (verticalPaths.lift H hHv) ?_, pullback.hom_ext ?_ ?_, ?_⟩⟩
  · rw [← verticalPaths.ι₀_homotopy, verticalPaths.homotopy_lift, hH₀]
  · rw [Category.assoc, pullback.lift_fst, sqX.fac_left]
  · rw [Category.assoc, pullback.lift_snd]
    refine verticalPaths.homotopy_injective ?_
    rw [verticalPaths.homotopy_precomp, verticalPaths.homotopy_lift, hH]
  · rw [pullback.lift_snd_assoc, ← verticalPaths.ι₁_homotopy, verticalPaths.homotopy_lift, hH₁]

/-- A vertex of a fibre which is equivalent to a vertex of the image of `g` is the end of a vertical
path. -/
private lemma exists_verticalPath {p : W ⟶ S} [CoCartesianFibration p] {b : S _⦋0⦌}
    {w w' : (fiber p b : SSet) _⦋0⦌} (e : Edge w w') (he : e.IsEquivalence) :
    ∃ φ : Δ[0] ⟶ (verticalPaths p : SSet), φ ≫ verticalPaths.source p = const w.val ∧
      φ ≫ verticalPaths.target p = const w'.val := by
  let e' := e.map (fiber p b).ι
  let H : Δ[0] ⊗ Δ[1] ⟶ W := snd _ _ ≫ yonedaEquiv.symm e'.edge
  have h₀ : ι₀ ≫ H = const w.val := Edge.ι₀_snd_yonedaEquiv_symm_edge e'
  have h₁ : ι₁ ≫ H = const w'.val := Edge.ι₁_snd_yonedaEquiv_symm_edge e'
  have hH : IsVerticalHomotopy p H := by
    refine ⟨?_, fun z ↦ ?_⟩
    · have h : H ≫ p = const b := by
        rw [Category.assoc, Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc, fiber.ι_comp,
          comp_const, comp_const]
      rw [h, comp_const, comp_const]
    · refine ((Edge.isCoCartesian_map_fiber_ι_iff e).2 he).of_edge_eq ?_
      rw [Edge.mk'_edge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  exact ⟨verticalPaths.lift H hH,
    by rw [← verticalPaths.ι₀_homotopy, verticalPaths.homotopy_lift, h₀],
    by rw [← verticalPaths.ι₁_homotopy, verticalPaths.homotopy_lift, h₁]⟩

/-- **Fibrewise equivalences are spans of trivial fibrations.** Let `g : X ⟶ W` be a map between
coCartesian fibrations over `S` which preserves coCartesian edges and is a categorical equivalence
on fibres. Then there are trivial fibrations `r : P ⟶ X` and `t : P ⟶ W` over `S` and a section of
`r` whose composite with `t` is `g`. -/
theorem exists_trivialFibration_span {q : X ⟶ S} {p : W ⟶ S} [CoCartesianFibration q]
    [CoCartesianFibration p] {g : X ⟶ W} (hg : g ≫ p = q)
    (hgc : ∀ {x y : X _⦋0⦌} (e : Edge x y), e.IsCoCartesian q → (e.map g).IsCoCartesian p)
    (hgf : ∀ s, QCat.IsCategoricalEquivalence (X := ⟨fiber q s, inferInstance⟩)
      (Y := ⟨fiber p s, inferInstance⟩) (ObjectProperty.homMk (fiber.map g hg s))) :
    ∃ (P : SSet.{u}) (r : P ⟶ X) (t : P ⟶ W) (s : X ⟶ P), (monomorphisms SSet.{u}).rlp r ∧
      (monomorphisms SSet.{u}).rlp t ∧ s ≫ r = 𝟙 X ∧ s ≫ t = g ∧ r ≫ q = t ≫ p := by
  let P := pullback g (verticalPaths.source p)
  let r : P ⟶ X := pullback.fst _ _
  let t : P ⟶ W := pullback.snd _ _ ≫ verticalPaths.target p
  let c := verticalPaths.lift (fst _ _ ≫ g) (IsVerticalHomotopy.const (p := p) g)
  have hc₀ : c ≫ verticalPaths.source p = g := by
    rw [← verticalPaths.ι₀_homotopy, verticalPaths.homotopy_lift, reassoc_of% ι₀_fst]
  have hc₁ : c ≫ verticalPaths.target p = g := by
    rw [← verticalPaths.ι₁_homotopy, verticalPaths.homotopy_lift, reassoc_of% ι₁_fst]
  let s : X ⟶ P := pullback.lift (𝟙 X) c (by rw [hc₀, Category.id_comp])
  have hr : (monomorphisms SSet.{u}).rlp r :=
    (monomorphisms SSet.{u}).rlp.pullback_fst _ _ (verticalPaths.rlp_source p)
  have hsr : s ≫ r = 𝟙 X := pullback.lift_fst _ _ _
  have hst : s ≫ t = g := by rw [pullback.lift_snd_assoc, hc₁]
  have hrt : t ≫ p = r ≫ q := by
    rw [Category.assoc, verticalPaths.target_comp, ← pullback.condition_assoc, hg]
  have : InnerFibration t := innerFibration_target hg
  have := CoCartesianFibration.of_rlp_monomorphisms hr
  refine ⟨P, r, t, s, hr, rlp_monomorphisms_of_fiber t p hrt (fun e he ↦ ?_) fun b ↦ ?_, hsr, hst,
    hrt.symm⟩
  · -- The image of a coCartesian edge under `t` is the end of a vertical homotopy.
    have h₁ := hgc _ (he.map_of_rlp_monomorphisms hr)
    have h₂ := (verticalPaths.isVerticalHomotopy_homotopy (pullback.snd g _)).isCoCartesian_map e
      (h₁.of_edge_eq (by
        rw [verticalPaths.ι₀_homotopy, ← pullback.condition]
        rfl))
    exact h₂.of_edge_eq (by rw [verticalPaths.ι₁_homotopy])
  · -- On fibres, `t` is a categorical equivalence by two out of three.
    let FP : QCat.{u} := ⟨fiber (r ≫ q) b, inferInstance⟩
    let FX : QCat.{u} := ⟨fiber q b, inferInstance⟩
    let FW : QCat.{u} := ⟨fiber p b, inferInstance⟩
    let rb : FP ⟶ FX := ObjectProperty.homMk (fiber.map r rfl b)
    let tb : FP ⟶ FW := ObjectProperty.homMk (fiber.map t hrt b)
    let sb : FX ⟶ FP := ObjectProperty.homMk (fiber.map s (by rw [reassoc_of% hsr]) b)
    have hrb : QCat.IsCategoricalEquivalence rb := .of_rlp_monomorphisms
      ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map r rfl b) hr)
    have hsb : sb ≫ rb = 𝟙 FX := by
      ext1
      refine (fiber.map_comp s _ r rfl b).symm.trans ?_
      rw [← cancel_mono (fiber q b).ι, fiber.map_ι, hsr]
      rfl
    have hstb : sb ≫ tb = ObjectProperty.homMk (fiber.map g hg b) := by
      ext1
      refine (fiber.map_comp s _ t hrt b).symm.trans ?_
      rw [← cancel_mono (fiber p b).ι, fiber.map_ι, hst]
      exact (fiber.map_ι g hg b).symm
    have hsb' : QCat.IsCategoricalEquivalence sb :=
      hrb.of_comp_right (by rw [hsb]; exact .id _)
    have htb : QCat.IsCategoricalEquivalence tb :=
      hsb'.of_comp_left (by rw [hstb]; exact hgf b)
    have : InnerFibration (fiber.map t hrt b) := .of_isPullback (fiber.isPullback_map t hrt b)
    refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map _
      htb.isWeakHomotopyEquivalence_rightMappingSpace_map fun w ↦ ?_
    obtain ⟨x, e, he⟩ := ((QCat.isCategoricalEquivalence_iff _).1 (hgf b)).2 w
    obtain ⟨φ, hφ₀, hφ₁⟩ := exists_verticalPath (p := p) e he
    let z : Δ[0] ⟶ P := pullback.lift (yonedaEquiv.symm x.val) φ (by
      rw [hφ₀, yonedaEquiv_symm_zero, const_comp]
      exact congrArg const (ConcreteCategory.congr_hom (congr_app (fiber.map_ι g hg b) _) x).symm)
    have hz : z ≫ r ≫ q = const b := by
      rw [pullback.lift_fst_assoc, yonedaEquiv_symm_zero, const_comp, fiber.app_coe_obj₀]
    refine ⟨yonedaEquiv (fiber.lift z _ b hz), ?_⟩
    rw [← yonedaEquiv_comp]
    refine yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply, ← cancel_mono (fiber p b).ι, Category.assoc, fiber.map_ι,
      fiber.lift_ι_assoc, pullback.lift_snd_assoc, hφ₁, yonedaEquiv_symm_zero, const_comp]
    rfl

end CoCartesianFibration

end SSet
