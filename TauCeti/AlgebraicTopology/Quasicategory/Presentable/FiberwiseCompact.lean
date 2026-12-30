/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.CompactEmbedding
public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberMapping
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FilteredPresentation
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SequenceNat
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer

/-!
# Compact colimits in the total space of a coCartesian fibration

Let `p : X ⟶ S` be a coCartesian fibration over the nerve of a category, or any strict Segal
quasicategory. Suppose that the fibres are `κ`-accessible with `κ`-small colimits and that the
pushforward functors preserve small sifted colimits and `κ`-compact objects. We call an object of
`X` fibrewise compact if it is `κ`-compact in its fibre. A `κ`-filtered colimit in a fibre is then a
colimit in `X`, and it is preserved by `Hom(y, -)` for all fibrewise compact objects `y` of `X`,
although `X` need not have `κ`-filtered colimits. So `X` satisfies the hypotheses of the embedding
theorem `SSet.QCat.exists_compactEmbedding`.

## Main definitions

* `SSet.HasAccessibleFibers κ p`: the condition on the fibres and the pushforward functors.
* `SSet.IsFiberwiseCompact κ p`: the objects of `X` which are `κ`-compact in their fibres.

## Main results

* `SSet.HasAccessibleFibers.isCompactColimit`: `κ`-filtered colimits in the fibres are compact.
* `SSet.HasAccessibleFibers.exists_isCompactColimit`: every object of `X` is a compact colimit of
  fibrewise compact objects.
* `SSet.HasAccessibleFibers.isColimitCocone_of_isCardinalFiltered`: `κ`-filtered colimits in the
  fibres are colimits in the total space.
-/

public section

universe w u

open CategoryTheory Opposite Simplicial

namespace SSet

variable {X S : SSet.{u}} (κ : Cardinal.{w}) (p : X ⟶ S)

/-- The fibres of the coCartesian fibration `p` are `κ`-accessible with `κ`-small colimits, and the
pushforward functors preserve small sifted colimits and `κ`-compact objects. -/
structure HasAccessibleFibers [CoCartesianFibration p] : Prop where
  isCardinalAccessible (s : S _⦋0⦌) : IsCardinalAccessible (fiber p s : SSet) κ
  hasCardinalSmallColimits (s : S _⦋0⦌) : (fiber p s : SSet).HasCardinalSmallColimits κ
  isColimitCocone_comp {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e) {K : SSet.{u}}
    [K.Quasicategory] [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [IsSifted K] [IsWeaklyContractible K]
    {φ : join K Δ[0] ⟶ (fiber p s : SSet)} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ T.functor)
  isCardinalCompact_app {s t : S _⦋0⦌} {e : Edge s t} (T : CoCartesianTransport p e)
    (z : (fiber p s : SSet) _⦋0⦌) (hz : IsCardinalCompact z κ) :
    IsCardinalCompact (T.functor.app _ z) κ

/-- The vertices of `X` which are `κ`-compact in their fibre. -/
@[expose]
def IsFiberwiseCompact (x : X _⦋0⦌) : Prop :=
  ∃ (s : S _⦋0⦌) (z : (fiber p s : SSet) _⦋0⦌), z.val = x ∧ IsCardinalCompact z κ

variable {κ p}

namespace HasAccessibleFibers

variable [CoCartesianFibration p]

/-- The target of a coCartesian edge from a fibrewise compact object is compact in its fibre. -/
lemma isCardinalCompact_of_isCoCartesian (hp : HasAccessibleFibers κ p) {y : X _⦋0⦌}
    (hy : IsFiberwiseCompact κ p y) {s : S _⦋0⦌} {z : (fiber p s : SSet) _⦋0⦌} {f : Edge y z.val}
    (hf : f.IsCoCartesian p) : IsCardinalCompact z κ := by
  obtain ⟨t, y, rfl, hy⟩ := hy
  have h₁ : p.app _ y.val = t := fiber.app_coe_obj₀ p y
  have h₂ : p.app _ z.val = s := fiber.app_coe_obj₀ p z
  let e : Edge t s := Edge.mk (p.app _ f.edge) ((f.map p).src_eq.trans h₁)
    ((f.map p).tgt_eq.trans h₂)
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
  obtain ⟨f', hf', he, -⟩ := T.exists_isCoCartesian y
  obtain ⟨g, hg, -⟩ := hf'.exists_isEquivalence hf he.symm
  exact hg.isCardinalCompact_iff.1 (hp.isCardinalCompact_app T y hy)

/-- The pushforward functors preserve the colimits of sequences. -/
lemma isColimitCocone_comp_of_infiniteSpine (hp : HasAccessibleFibers κ p) {s t : S _⦋0⦌}
    {e : Edge s t} (T : CoCartesianTransport p e)
    {φ : join infiniteSpine.{u} Δ[0] ⟶ (fiber p s : SSet)} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ T.functor) := by
  obtain ⟨F, hF⟩ := infiniteSpine.exists_toNat_comp_eq (join.inl _ _ ≫ φ)
  have : IsSifted (nerve (ULift.{u} ℕ)) :=
    IsCardinalFiltered.isSifted Cardinal.isRegular_aleph0.{w} _
  have : IsWeaklyContractible (nerve (ULift.{u} ℕ)) :=
    IsCardinalFiltered.isWeaklyContractible (κ := Cardinal.aleph0.{w}) le_rfl
  exact hφ.comp_of_isFinal infiniteSpine.isFinal_toNat hF.symm _
    fun _ _ h ↦ hp.isColimitCocone_comp T h

variable [S.IsStrictSegal] [S.Quasicategory]

/-- The colimit of a sequence in a fibre is a colimit in the total space. -/
lemma isColimitCocone_infiniteSpine (hp : HasAccessibleFibers κ p) {s : S _⦋0⦌}
    {φ : join infiniteSpine.{u} Δ[0] ⟶ (fiber p s : SSet)} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ (fiber p s).ι) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  refine isColimitCocone_comp_fiber_ι φ fun c e ψ hψ ↦ ?_
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
  exact ((T.isCoCartesianPushforward φ).equivalentFunctors hψ).isColimitCocone_iff.1
    (hp.isColimitCocone_comp_of_infiniteSpine T hφ)

variable {K : SSet.{u}} [K.Quasicategory] [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]

/-- A `κ`-filtered colimit in a fibre is a colimit in the total space. -/
lemma isColimitCocone (hp : HasAccessibleFibers κ p) {s : S _⦋0⦌}
    {φ : join K Δ[0] ⟶ (fiber p s : SSet)} (hφ : IsColimitCocone φ) :
    IsColimitCocone (φ ≫ (fiber p s).ι) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hκ := (hp.isCardinalAccessible s).isRegular
  have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ.aleph0_le
  have := IsCardinalFiltered.isSifted hκ K
  refine isColimitCocone_comp_fiber_ι φ fun c e ψ hψ ↦ ?_
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
  exact ((T.isCoCartesianPushforward φ).equivalentFunctors hψ).isColimitCocone_iff.1
    (hp.isColimitCocone_comp T hφ)

/-- A `κ`-filtered colimit in a fibre is preserved by the maps out of all fibrewise compact
objects of the total space. -/
theorem isCompactColimit (hp : HasAccessibleFibers κ p) {s : S _⦋0⦌} {q : K ⟶ (fiber p s : SSet)}
    {a : (coslice q) _⦋0⦌} (ha : coslice.IsColimit q a) :
    IsCompactColimit (IsFiberwiseCompact κ p)
      ((coslice.map (𝟙 K) (fiber p s).ι (Category.id_comp _)).app _ a) := by
  have hv : (coslice.objEquiv ((coslice.map (𝟙 K) (fiber p s).ι
      (Category.id_comp (q ≫ _))).app _ a)).val = (coslice.objEquiv a).val ≫ (fiber p s).ι := by
    rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [← isColimitCocone_iff, hv]
    exact hp.isColimitCocone ((isColimitCocone_iff a).2 ha)
  · refine comma.isWeakHomotopyEquivalence_map_of_eq
      (by rw [← Category.assoc, (coslice.objEquiv a).property]) _ hv.symm ?_
    refine CoCartesianFibration.isWeakHomotopyEquivalence_comma_map_of_fiber (join.inl K Δ[0])
      (coslice.objEquiv a).property y fun z f hf ↦ ?_
    have := hp.isCardinalCompact_of_isCoCartesian hy hf
    exact IsCardinalCompact.isWeakHomotopyEquivalence_map (x := z) κ ha

end HasAccessibleFibers

/-- Every object of the total space is a compact colimit of fibrewise compact objects. -/
theorem HasAccessibleFibers.exists_isCompactColimit {X S : SSet.{max w u}} {p : X ⟶ S}
    [CoCartesianFibration p] [S.IsStrictSegal] [S.Quasicategory] (hp : HasAccessibleFibers κ p)
    (x : X _⦋0⦌) :
    ∃ (K : SSet.{max w u}) (_ : Small.{w} (Σ n : ℕ, K _⦋n⦌)) (_ : K.IsCardinalFiltered κ)
      (q : K ⟶ X) (a : (coslice q) _⦋0⦌), (∀ k, IsFiberwiseCompact κ p (q.app _ k)) ∧
        IsCompactColimit (IsFiberwiseCompact κ p) a ∧ (coslice.π q).app _ a = x := by
  have := hp.isCardinalAccessible (p.app _ x)
  have := hp.hasCardinalSmallColimits (p.app _ x)
  let x' : (fiber p (p.app _ x) : SSet) _⦋0⦌ :=
    ⟨x, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp)⟩
  obtain ⟨K, _, _, _, q, a, hq, ha, hx⟩ :=
    IsCardinalAccessible.exists_isColimit_quasicategory.{w, u} κ x'
  refine ⟨K, inferInstance, inferInstance, _, _, fun k ↦ ⟨_, _, rfl, hq k⟩,
    hp.isCompactColimit ha, ?_⟩
  rw [coslice.π_app_map_app, hx]
  rfl

/-- The pushforward functors preserve `κ`-filtered colimits of arbitrary shape. -/
lemma HasAccessibleFibers.preservesCardinalFilteredColimits_functor {X S : SSet.{max w u}}
    {p : X ⟶ S} [CoCartesianFibration p] (hp : HasAccessibleFibers κ p) {s t : S _⦋0⦌}
    {e : Edge s t} (T : CoCartesianTransport p e) :
    PreservesCardinalFilteredColimits T.functor κ := by
  have := hp.isCardinalAccessible s
  have := hp.hasCardinalSmallColimits s
  have hκ := (hp.isCardinalAccessible t).isRegular
  have := (hp.isCardinalAccessible t).hasCardinalFilteredColimits
  refine IsCardinalAccessible.preservesCardinalFilteredColimits_of_forall_exists fun x ↦ ?_
  obtain ⟨K, _, _, _, q, a, hK, ha, rfl⟩ :=
    IsCardinalAccessible.exists_isColimit_quasicategory.{w, u} κ x
  have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ.aleph0_le
  have := IsCardinalFiltered.isSifted hκ K
  have hφ := (isColimitCocone_iff a).2 ha
  exact ⟨K, ‹_›, ‹_›, _, hφ, fun k ↦ by rw [(coslice.objEquiv a).property]; exact hK k,
    ⟨eqToIso (congrArg _ (coslice.π_app _).symm)⟩, hp.isColimitCocone_comp T hφ⟩

/-- A `κ`-filtered colimit in a fibre is a colimit in the total space. In contrast to
`SSet.HasAccessibleFibers.isColimitCocone`, the shape need not be a quasicategory. -/
theorem HasAccessibleFibers.isColimitCocone_of_isCardinalFiltered {X S : SSet.{max w u}}
    {p : X ⟶ S} [CoCartesianFibration p] [S.IsStrictSegal] [S.Quasicategory]
    (hp : HasAccessibleFibers κ p) {K : SSet.{max w u}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    [K.IsCardinalFiltered κ] {s : S _⦋0⦌} {φ : join K Δ[0] ⟶ (fiber p s : SSet)}
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ (fiber p s).ι) := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hκ := (hp.isCardinalAccessible s).isRegular
  have : IsWeaklyContractible K := IsCardinalFiltered.isWeaklyContractible hκ.aleph0_le
  refine isColimitCocone_comp_fiber_ι φ fun c e ψ hψ ↦ ?_
  obtain ⟨T⟩ := CoCartesianFibration.exists_transport p e
  have := hp.preservesCardinalFilteredColimits_functor.{w, u} T
  let a : (coslice (join.inl _ _ ≫ φ)) _⦋0⦌ := coslice.objEquiv.symm ⟨φ, rfl⟩
  have ha : (coslice.objEquiv a).val = φ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h := (isColimitCocone_comp_iff a T.functor (Category.id_comp _)).2
    (PreservesCardinalFilteredColimits.isColimit_map (κ := κ) _
      ((isColimitCocone_iff_of_eq rfl).1 hφ))
  rw [ha] at h
  exact ((T.isCoCartesianPushforward φ).equivalentFunctors hψ).isColimitCocone_iff.1 h

end SSet
