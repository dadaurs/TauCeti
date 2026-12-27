/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Extending a left fibration over a subcomplex to the whole base

Let `K` be a subcomplex of `L` and let `q : E ⟶ K` be a left fibration. Factor `E ⟶ L` as a left
anodyne extension `i : E ⟶ F` followed by a left fibration `F ⟶ L`. If `i` is a weak homotopy
equivalence on the fibres over the vertices of `K`, then `q` is the restriction to `K` of a left
fibration `G ⟶ L`, and `E ⟶ G` is left anodyne
(`SSet.LeftFibration.exists_extension`).

The condition on the fibres is checked with right fibrations `ρ : R ⟶ L` for which a vertex `t` of
`R` is right anodyne, such as the slices of `L`. The base change of `i` along `ρ` is left anodyne,
and the fibre of `F` over `ρ t` is weakly equivalent to `F ×_L R`. So the condition at `ρ t` says
that the fibre of `E` is weakly equivalent to `E ×_L R`
(`SSet.LeftFibration.isWeakHomotopyEquivalence_fiber_map`). This holds as soon as `t` is right
anodyne in the part of `R` over `K`.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Sections 4.4 and 5.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {E F L R : SSet.{u}}

/-- The map from the fibre of `q : E ⟶ L` over `ρ t` to the base change of `E` along `ρ`, at the
vertex `t`. -/
noncomputable def fiber.toPullback (q : E ⟶ L) (ρ : R ⟶ L) (t : R _⦋0⦌) :
    (fiber q (ρ.app _ t) : SSet.{u}) ⟶ pullback q ρ :=
  pullback.lift (fiber q (ρ.app _ t)).ι (const t) (by simp [const_comp])

@[reassoc (attr := simp)]
lemma fiber.toPullback_fst (q : E ⟶ L) (ρ : R ⟶ L) (t : R _⦋0⦌) :
    fiber.toPullback q ρ t ≫ pullback.fst q ρ = (fiber q (ρ.app _ t)).ι :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiber.toPullback_snd (q : E ⟶ L) (ρ : R ⟶ L) (t : R _⦋0⦌) :
    fiber.toPullback q ρ t ≫ pullback.snd q ρ = const t :=
  pullback.lift_snd _ _ _

/-- The fibre of `q` over `ρ t` is the fibre over `t` of the base change of `q` along `ρ`. -/
lemma fiber.isPullback_toPullback (q : E ⟶ L) (ρ : R ⟶ L) (t : R _⦋0⦌) :
    IsPullback (stdSimplex.isTerminalObj₀.from _) (fiber.toPullback q ρ t) (const t : Δ[0] ⟶ R)
      (pullback.snd q ρ) := by
  have hc {Z : SSet.{u}} (f : Z ⟶ Δ[0]) : f ≫ const t = const t := by simp
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ fiber.lift (s.snd ≫ pullback.fst _ _) q _ ?_) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m _ hm ↦ ?_⟩⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ← s.condition, hc, const_comp]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · ext1
    · simp
    · simpa using (hc s.fst).symm.trans s.condition
  · rw [← cancel_mono (fiber q (ρ.app _ t)).ι, fiber.lift_ι, ← hm, Category.assoc,
      fiber.toPullback_fst]

/-- The fibres of a map to a subcomplex `K` are those of its composite with the inclusion. -/
lemma fiber_comp_subcomplexι {K : L.Subcomplex} (q : E ⟶ K) (s : (K : SSet.{u}) _⦋0⦌) :
    fiber (q ≫ K.ι) s.val = fiber q s := by
  ext n x
  rw [mem_fiber_iff, mem_fiber_iff]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

namespace LeftFibration

/-- If the vertex `t` of `R` is right anodyne, then the fibre over `ρ t` of a left fibration
`p : F ⟶ L` is weakly equivalent to `F ×_L R`. -/
theorem isWeakHomotopyEquivalence_toPullback (p : F ⟶ L) [LeftFibration p] (ρ : R ⟶ L) (t : R _⦋0⦌)
    (ht : rightAnodyneExtensions (const t : Δ[0] ⟶ R)) :
    IsWeakHomotopyEquivalence (fiber.toPullback p ρ t) := by
  have : LeftFibration (pullback.snd p ρ) := .of_isPullback (IsPullback.of_hasPullback p ρ)
  have := ht.of_isPullback (fiber.isPullback_toPullback p ρ t)
  exact (rightAnodyneExtensions_le_anodyneExtensions _ this).isWeakHomotopyEquivalence

/-- Let `i : E ⟶ F` be left anodyne over `L`, where `F` is a left fibration over `L`, and let `ρ` be
a right fibration to `L` such that the vertex `t` of its source is right anodyne. If the fibre of
`E` over `ρ t` is weakly equivalent to the base change of `E` along `ρ`, then it is weakly
equivalent to the fibre of `F`. -/
theorem isWeakHomotopyEquivalence_fiber_map {i : E ⟶ F} (hi : leftAnodyneExtensions i) {q : E ⟶ L}
    {p : F ⟶ L} [LeftFibration p] (hip : i ≫ p = q) (ρ : R ⟶ L) [RightFibration ρ] (t : R _⦋0⦌)
    (ht : rightAnodyneExtensions (const t : Δ[0] ⟶ R))
    [IsWeakHomotopyEquivalence (fiber.toPullback q ρ t)] :
    IsWeakHomotopyEquivalence (fiber.map i hip (ρ.app _ t)) := by
  subst hip
  have := isWeakHomotopyEquivalence_toPullback p ρ t ht
  let j : pullback (i ≫ p) ρ ⟶ pullback p ρ :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by simp [pullback.condition])
  have hj : IsPullback (pullback.fst (i ≫ p) ρ) j i (pullback.fst p ρ) :=
    IsPullback.of_right (by simpa [j] using (IsPullback.of_hasPullback (i ≫ p) ρ).flip)
      (by simp [j]) (IsPullback.of_hasPullback p ρ).flip |>.flip
  have : RightFibration (pullback.fst p ρ) := .of_isPullback (IsPullback.of_hasPullback p ρ).flip
  have := (leftAnodyneExtensions_le_anodyneExtensions _
    (hi.of_isPullback hj)).isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence
      (fiber.map i rfl (ρ.app _ t) ≫ fiber.toPullback p ρ t) := by
    have : fiber.map i rfl (ρ.app _ t) ≫ fiber.toPullback p ρ t =
        fiber.toPullback (i ≫ p) ρ t ≫ j := by
      ext1 <;> simp [j]
    rw [this]
    infer_instance
  exact .of_postcomp _ (fiber.toPullback p ρ t)

/-- Let `q : E ⟶ K` be a left fibration over a subcomplex `K` of `L`, let `ρ : R ⟶ L` be a map, and
let `t` be a vertex of the part of `R` over `K` which is right anodyne there. Then the fibre of `E`
over `ρ t` is weakly equivalent to `E ×_L R`. -/
theorem isWeakHomotopyEquivalence_toPullback_of_subcomplex {K : L.Subcomplex} (q : E ⟶ K)
    [LeftFibration q] (ρ : R ⟶ L) (t : (K.preimage ρ : SSet.{u}) _⦋0⦌)
    (ht : rightAnodyneExtensions (const t : Δ[0] ⟶ (K.preimage ρ : SSet.{u}))) :
    IsWeakHomotopyEquivalence (fiber.toPullback (q ≫ K.ι) ρ t.val) := by
  let r : pullback (q ≫ K.ι) ρ ⟶ K.preimage ρ :=
    (Subcomplex.isPullback_fromPreimage K ρ).lift (pullback.snd _ _) (pullback.fst _ _ ≫ q)
      (by simp [pullback.condition])
  have hr₁ : r ≫ (K.preimage ρ).ι = pullback.snd _ _ := IsPullback.lift_fst _ _ _ _
  have hr₂ : r ≫ K.fromPreimage ρ = pullback.fst _ _ ≫ q := IsPullback.lift_snd _ _ _ _
  have sq : IsPullback r (pullback.fst _ _) (K.fromPreimage ρ) q :=
    .of_right (by rw [hr₁]; exact (IsPullback.of_hasPullback (q ≫ K.ι) ρ).flip) hr₂
      (Subcomplex.isPullback_fromPreimage K ρ)
  have : LeftFibration r := .of_isPullback sq.flip
  have hc : (const t : Δ[0] ⟶ (K.preimage ρ : SSet.{u})) ≫ (K.preimage ρ).ι = const t.val :=
    const_comp _ _
  have h := fiber.isPullback_toPullback (q ≫ K.ι) ρ t.val
  have sq' : IsPullback (stdSimplex.isTerminalObj₀.from _) (fiber.toPullback (q ≫ K.ι) ρ t.val)
      (const t) r := by
    have hw : stdSimplex.isTerminalObj₀.from _ ≫ const t =
        fiber.toPullback (q ≫ K.ι) ρ t.val ≫ r := by
      rw [← cancel_mono (K.preimage ρ).ι, Category.assoc, Category.assoc, hr₁, hc, h.w]
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ h.lift s.fst s.snd (by rw [← hc, ← hr₁, reassoc_of% s.condition]))
      (fun s ↦ h.lift_fst _ _ _) (fun s ↦ h.lift_snd _ _ _)
      fun s m _ h₂ ↦ h.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simpa using h₂)⟩⟩
  exact (rightAnodyneExtensions_le_anodyneExtensions _
    (ht.of_isPullback sq')).isWeakHomotopyEquivalence

/-- Let `q : E ⟶ K` be a left fibration over a subcomplex `K` of `L`, let `i : E ⟶ F` be a left
anodyne extension over `L`, where `F` is a left fibration over `L`, and let `s` be a vertex of `K`.
Suppose that some subcomplex `U` of `K` contains `s` and is a sieve in `L`, in the sense that its
inclusion is a right fibration. Then `i` is a weak homotopy equivalence on the fibres over `s`. -/
theorem isWeakHomotopyEquivalence_fiber_map_of_sieve {K : L.Subcomplex} (q : E ⟶ K)
    [LeftFibration q] {i : E ⟶ F} (hi : leftAnodyneExtensions i) (p : F ⟶ L) [LeftFibration p]
    (hip : i ≫ p = q ≫ K.ι) (U : L.Subcomplex) [RightFibration U.ι] (hU : U ≤ K) (s : L _⦋0⦌)
    (hs : s ∈ U.obj (Opposite.op ⦋0⦌)) :
    IsWeakHomotopyEquivalence (fiber.map i hip s) := by
  -- Factor the vertex of `U` as a right anodyne vertex of `R` and a right fibration to `U`.
  let d := factorizationData rightAnodyneExtensions rightFibrations
    (const (⟨s, hs⟩ : (U : SSet.{u}) _⦋0⦌) : Δ[0] ⟶ (U : SSet.{u}))
  have : RightFibration d.p := ⟨d.hp⟩
  let t : d.Z _⦋0⦌ := yonedaEquiv d.i
  have ht : const t = d.i := yonedaEquiv.injective (yonedaEquiv_const t)
  let ρ : d.Z ⟶ L := d.p ≫ U.ι
  have : RightFibration ρ := ⟨rightFibrations.comp_mem _ _ d.hp (mem_rightFibrations U.ι)⟩
  have hts : ρ.app _ t = s := by
    have : const (ρ.app _ t) = (const s : Δ[0] ⟶ L) := by
      rw [← const_comp, ht]
      simp [ρ]
    simpa only [yonedaEquiv_const] using congrArg yonedaEquiv this
  -- All of `R` lies over `K`.
  have hK : K.preimage ρ = ⊤ := by
    ext n x
    simpa [ρ] using hU _ (d.p.app n x).property
  let t' : (K.preimage ρ : SSet.{u}) _⦋0⦌ := ⟨t, by rw [hK]; trivial⟩
  have : IsIso (K.preimage ρ).ι := by
    rw [hK]
    infer_instance
  have ht₀ : rightAnodyneExtensions (const t : Δ[0] ⟶ d.Z) := ht ▸ d.hi
  have ht' : rightAnodyneExtensions (const t' : Δ[0] ⟶ (K.preimage ρ : SSet.{u})) := by
    rw [← rightAnodyneExtensions.cancel_right_of_respectsIso _ (K.preimage ρ).ι, const_comp]
    exact ht₀
  have : IsWeakHomotopyEquivalence (fiber.toPullback (q ≫ K.ι) ρ t) :=
    isWeakHomotopyEquivalence_toPullback_of_subcomplex q ρ t' ht'
  have := isWeakHomotopyEquivalence_fiber_map hi hip ρ t ht₀
  rwa [hts] at this

/-- Let `K` be a subcomplex of `L`, let `q : E ⟶ K` be a left fibration, and let
`i : E ⟶ F` be a left anodyne extension over `L`, where `F` is a left fibration over `L`. If `i` is
a weak homotopy equivalence on the fibres over the vertices of `K`, then `F` contains a left
fibration over `L` whose restriction to `K` is `E`, and the inclusion of `E` in it is left
anodyne. -/
theorem exists_extension {K : L.Subcomplex} (q : E ⟶ K) [LeftFibration q] {i : E ⟶ F}
    (hi : leftAnodyneExtensions i) (p : F ⟶ L) [LeftFibration p] (hip : i ≫ p = q ≫ K.ι)
    (h : ∀ s ∈ K.obj (Opposite.op ⦋0⦌), IsWeakHomotopyEquivalence (fiber.map i hip s)) :
    ∃ (G : F.Subcomplex) (e : E ⟶ G), LeftFibration (G.ι ≫ p) ∧ e ≫ G.ι = i ∧
      leftAnodyneExtensions e ∧ IsPullback e q (G.ι ≫ p) K.ι := by
  have : Mono i := anodyneExtensions_le_monomorphisms _
    (leftAnodyneExtensions_le_anodyneExtensions _ hi)
  have hr : Subcomplex.range i ≤ K.preimage p := by
    rintro n _ ⟨x, rfl⟩
    have : p.app n (i.app n x) = (q.app n x).val := congr($(hip).app n x)
    simp [this]
  -- The map from `E` to the restriction of `F` to `K`, which is left anodyne.
  let j : E ⟶ K.preimage p := Subcomplex.lift i hr
  have hj : j ≫ K.fromPreimage p = q := by
    rw [← cancel_mono K.ι, Category.assoc, Subcomplex.fromPreimage_ι, ← hip]
    simp [j]
  have hj' : leftAnodyneExtensions j := by
    have : Mono j := mono_of_mono_fac (Subcomplex.lift_ι i hr)
    rw [leftAnodyneExtensions_iff hj]
    intro s
    have := h _ s.property
    have e : fiber.map j hj s ≫ (fiber.fromPreimageIso p K s).hom =
        (Subcomplex.eqToIso (fiber_comp_subcomplexι q s)).inv ≫ fiber.map i hip s.val := by
      rw [← cancel_mono (fiber p s.val).ι]
      simp [j]
    have : IsWeakHomotopyEquivalence
        (fiber.map j hj s ≫ (fiber.fromPreimageIso p K s).hom) := by
      rw [e]
      infer_instance
    exact .of_postcomp _ (fiber.fromPreimageIso p K s).hom
  have hj₂ : Subcomplex.homOfLE hr = inv (Subcomplex.toRange i) ≫ j := by
    rw [IsIso.eq_inv_comp]
    rfl
  have hr' : leftAnodyneExtensions (Subcomplex.homOfLE hr) := by
    rw [hj₂]
    exact (leftAnodyneExtensions.cancel_left_of_respectsIso _ _).2 hj'
  have : LeftFibration (Subcomplex.homOfLE hr ≫ K.fromPreimage p) := by
    rw [hj₂, Category.assoc, hj]
    exact ⟨(leftFibrations.cancel_left_of_respectsIso _ _).2 (mem_leftFibrations q)⟩
  have hri : leftAnodyneExtensions (Subcomplex.range i).ι := by
    refine (leftAnodyneExtensions.cancel_left_of_respectsIso (Subcomplex.toRange i) _).1 ?_
    simpa using hi
  let G := Subcomplex.relativeCore (K.preimage p) (Subcomplex.range i)
  let e : E ⟶ G := Subcomplex.toRange i ≫ Subcomplex.homOfLE (Subcomplex.le_relativeCore _ _)
  have he : e ≫ G.ι = i := by simp [e, G]
  refine ⟨G, e, leftFibration_relativeCore p K hr hr', he,
    (leftAnodyneExtensions.cancel_left_of_respectsIso (Subcomplex.toRange i) _).2
      (leftAnodyneExtensions_homOfLE_relativeCore p K hr hr' hri), .flip ?_⟩
  have : Mono e := mono_of_mono_fac he
  refine NatTrans.isPullback_of_preimage_range _ _ _ _ (by rw [reassoc_of% he, hip]) ?_
  ext n x
  constructor
  · intro hx
    have : x.val ∈ (Subcomplex.range i).obj n :=
      Subcomplex.relativeCore_inf_le _ _ _ ⟨x.property, by simpa using hx⟩
    obtain ⟨y, hy⟩ := this
    exact ⟨y, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    have : p.app n (i.app n y) = (q.app n y).val := congr($(hip).app n y)
    change p.app n (i.app n y) ∈ (Subcomplex.range K.ι).obj n
    rw [this]
    exact ⟨_, rfl⟩

end LeftFibration

end SSet
