/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Yoneda
public import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceFrom
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CompactObject
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.ColimitDetection
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Apex
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Copower
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Compact
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Density
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.SmallSpaces.Total
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalPresentable

/-!
# Functors from a `κ`-small quasicategory to a `κ`-presentable one

Let `κ` be an uncountable regular cardinal, `A` a quasicategory with fewer than `κ` simplices and
`D` a `κ`-accessible quasicategory with small colimits. We show that `Fun(Aᵒᵖ, D)` is `κ`-accessible
and that its `κ`-compact objects take `κ`-compact values
(`SSet.isCardinalAccessible_ihom_op`).

For an object `a` of `A` and a `κ`-compact object `b` of `D`, consider the functor
`a' ↦ Hom_A(a', a) ⊗ b`. It is a `κ`-compact object of `Fun(Aᵒᵖ, D)` by the Yoneda lemma, its values
are `κ`-compact since the spaces `Hom_A(a', a)` have fewer than `κ` simplices, and these functors
detect equivalences. So they generate the `κ`-compact objects under `κ`-small colimits.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.13 and 5.5.3.6.
-/

public section

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

open QCat HomotopyCategory

/-- The values of the representable presheaves of a `κ`-small quasicategory are `κ`-compact. -/
theorem yonedaEmbedding.isCardinalCompact_evalAt {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hκ' : Cardinal.aleph0 < κ) {A : SSet.{w + 1}} [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)]
    (hA : HasCardinalLT A.N κ) (a : A _⦋0⦌) (s : A.op _⦋0⦌) :
    IsCardinalCompact ((evalAt s smallSpaces.{w}).app _ ((yonedaEmbedding A).app _ a)) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  rw [yonedaEmbedding_app, evalAt_app_ihomObj₀Equiv_symm]
  refine smallSpaces.isCardinalCompact_of_hasCardinalLT hκ _ ?_
  let z := (lift (𝟙 A.op) (const a) ≫ homFunctor A).app _ s
  let j : Δ[0] ⟶ A.op ⊗ A := lift (const s) (const a)
  have hj : j ≫ homFunctor A = const z := by
    rw [← const_comp, ← Category.assoc]
    congr 1
  have hT : HasCardinalLT (twistedArrow A).N κ := by
    rw [hasCardinalLT_N_iff hκ'] at hA ⊢
    refine hA.of_injective (fun x ↦ ⟨2 * x.1 + 1, twistedArrow.objEquiv x.2⟩)
      fun ⟨n, x⟩ ⟨m, y⟩ h ↦ ?_
    obtain rfl : n = m := by have := congrArg Sigma.fst h; dsimp at this; omega
    simpa using h
  have hm : Mono (smallSpaces.totalMap j (homFunctor A) hj) := by
    have : Mono j := ⟨fun f g _ ↦ stdSimplex.isTerminalObj₀.hom_ext f g⟩
    exact (MorphismProperty.monomorphisms SSet).of_isPullback
      (smallSpaces.isPullback_totalMap j (homFunctor A) hj).flip ‹Mono j›
  exact hasCardinalLT_N_of_mono
    (smallSpaces.totalMap j (homFunctor A) hj ≫ (homFunctorIso A).inv) hT

/-- An edge of the quasicategory of presheaves is an equivalence if it is one as seen from all
representable presheaves. -/
theorem yonedaEmbedding.isEquivalence_of_isEquivalenceFrom {A : SSet.{w + 1}} [Quasicategory A]
    [Small.{w} (Σ n : ℕ, A _⦋n⦌)] {y z : (presheaves A) _⦋0⦌} (e : Edge y z)
    (he : ∀ a, e.IsEquivalenceFrom ((yonedaEmbedding A).app _ a)) : e.IsEquivalence := by
  have := presheaves.isCardinalAccessible A Cardinal.isRegular_aleph0
  have : Fact (Cardinal.aleph0.{w}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  refine IsCardinalAccessible.isEquivalence_of_isEquivalenceFrom (κ := Cardinal.aleph0.{w}) e
    fun x _ ↦ ?_
  obtain ⟨K, r, c, _, hc, rfl⟩ := yonedaEmbedding.exists_isColimit x
  exact .of_isColimit (fun k ↦ by
    rw [NatTrans.comp_app_apply]
    exact he _) hc

variable {κ : Cardinal.{w}} {D : SSet.{w + 1}} [Quasicategory D] [HasColimitsOfSize.{w, w + 1} D]

/-- Values of `κ`-small colimits of functors with `κ`-compact values are `κ`-compact. -/
lemma isCardinalCompact_evalAt_of_isColimit [Fact κ.IsRegular] {S K : SSet.{w + 1}}
    (hK : HasCardinalLT K.N κ)
    {p : K ⟶ (ihom S).obj D} {c : (coslice p) _⦋0⦌} (hc : coslice.IsColimit p c) (s : S _⦋0⦌)
    (h : ∀ k, IsCardinalCompact ((evalAt s D).app _ (p.app _ k)) κ) :
    IsCardinalCompact ((evalAt s D).app _ ((coslice.π p).app _ c)) κ := by
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D κ
  have := HasCardinalSmallColimits.of_hasColimitsOfSize.{w, w + 1} D κ
  have := IsCardinalCompact.of_isColimit hK (d := p ≫ evalAt s D) h
    ((coslice.isColimit_iff_forall_evalAt
      (fun _ ↦ HasCardinalSmallColimits.exists_isColimit κ hK _) c).1 hc s)
  have h : (coslice.π (p ≫ evalAt s D)).app _
      ((coslice.map (𝟙 K) (evalAt s D) (Category.id_comp _)).app _ c) =
        (evalAt s D).app _ ((coslice.π p).app _ c) := by
    rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply]
  exact (congrArg (IsCardinalCompact · κ) h).mp this

/-- A small set of `κ`-compact objects of a `κ`-accessible quasicategory detects equivalences. -/
theorem IsCardinalAccessible.exists_isEquivalence_of_isEquivalenceFrom (D : SSet.{max w u})
    [Quasicategory D] (κ : Cardinal.{w}) [IsCardinalAccessible D κ] :
    ∃ S : Set (D _⦋0⦌), Small.{w} S ∧ (∀ b ∈ S, IsCardinalCompact b κ) ∧
      ∀ ⦃y z : D _⦋0⦌⦄ (e : Edge y z), (∀ b ∈ S, e.IsEquivalenceFrom b) → e.IsEquivalence := by
  have : Fact κ.IsRegular := ⟨IsCardinalAccessible.isRegular (C := D)⟩
  obtain ⟨S, hS, hc, hg⟩ := IsCardinalAccessible.exists_generators (C := D) (κ := κ)
  refine ⟨S, hS, hc, fun y z e he ↦
    IsCardinalAccessible.isEquivalence_of_isEquivalenceFrom (κ := κ) e fun x _ ↦ ?_⟩
  obtain ⟨K, _, _, p, hp, c, hc, ⟨i⟩⟩ :=
    (generatesUnderCardinalFilteredColimits_iff _ _).1 hg x
  obtain ⟨c', hc', rfl⟩ := hc.exists_π_app_eq i.symm
  exact .of_isColimit (fun k ↦ he _ (hp k)) hc'

/-- **Functors from a `κ`-small quasicategory.** Let `κ` be an uncountable regular cardinal, `A` a
quasicategory with fewer than `κ` simplices and `D` a `κ`-accessible quasicategory with small
colimits. Then `Fun(Aᵒᵖ, D)` is `κ`-accessible, and the values of its `κ`-compact objects are
`κ`-compact. -/
theorem isCardinalAccessible_ihom_op (hκ : κ.IsRegular) (hκ' : Cardinal.aleph0 < κ)
    {A : SSet.{w + 1}} [Quasicategory A] [Small.{w} (Σ n : ℕ, A _⦋n⦌)] (hA : HasCardinalLT A.N κ)
    [IsCardinalAccessible D κ] :
    IsCardinalAccessible ((ihom A.op).obj D) κ ∧ ∀ F, IsCardinalCompact F κ →
      ∀ s : A.op _⦋0⦌, IsCardinalCompact ((evalAt s D).app _ F) κ := by
  have : Fact κ.IsRegular := ⟨hκ⟩
  have := IsCardinalAccessible.isLocallySmall (C := D) (κ := κ)
  have hop : Small.{w} (Σ n : ℕ, A.op _⦋n⦌) := inferInstanceAs (Small.{w} (Σ n : ℕ, A _⦋n⦌))
  have := isLocallySmall_ihom.{w, w + 1} A.op D
  have := small_obj_of_small_sigma.{w} A 0
  have hcD := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D κ
  have hcE := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} ((ihom A.op).obj D) κ
  have := (smallSpaces.cardinalPresentableObjects.{w} hκ).1
  obtain ⟨S, _, hS, hS'⟩ :=
    IsCardinalAccessible.exists_isEquivalence_of_isEquivalenceFrom.{w, w + 1} D κ
  choose T M adj hTM hT using exists_copower.{w} (⟨D, inferInstance⟩ : QCat.{w + 1})
  -- The generators.
  let G (x : A _⦋0⦌ × S) : ((ihom A.op).obj D) _⦋0⦌ :=
    ((ihom A.op).map (T x.2.val).hom).app _ ((yonedaEmbedding A).app _ x.1)
  have hev (x : A _⦋0⦌ × S) (s : A.op _⦋0⦌) : (evalAt s D).app _ (G x) =
      (T x.2.val).hom.app _ ((evalAt s smallSpaces.{w}).app _ ((yonedaEmbedding A).app _ x.1)) := by
    rw [← NatTrans.comp_app_apply, ihom_map_evalAt, NatTrans.comp_app_apply]
  have hiso (s : A.op _⦋0⦌) (F F' : ((ihom A.op).obj D) _⦋0⦌) (h : Nonempty (mk F ≅ mk F'))
      (hF : IsCardinalCompact ((evalAt s D).app _ F') κ) :
      IsCardinalCompact ((evalAt s D).app _ F) κ := by
    obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 h
    exact (he.map (evalAt s D)).isCardinalCompact_iff.2 hF
  have hG (x : A _⦋0⦌ × S) : IsCardinalCompact (G x) κ := by
    have hb := hS _ x.2.property
    have := (adj x.2.val).some.preservesCardinalFilteredColimits_right (κ := κ)
      (hT _ κ hκ hκ' hb)
    have := yonedaEmbedding.isCardinalCompact x.1 κ
    have : PreservesCardinalFilteredColimits
        (postcomposition A.op (M x.2.val)).hom κ :=
      preservesCardinalFilteredColimits_ihom_map (M x.2.val).hom
    exact ((adj x.2.val).some.postcompose A.op).isCardinalCompact_obj _ κ
  obtain ⟨h₁, h₂⟩ := isCardinalAccessible_of_isCardinalCompact_generators.{w, w + 1} hκ hκ'
    (Set.range G) (by rintro _ ⟨x, rfl⟩; exact hG x) fun y z e he ↦ by
      refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun s ↦
        hS' _ fun b hb ↦ (hTM b _).2 ?_
      have h := yonedaEmbedding.isEquivalence_of_isEquivalenceFrom
        (e.map ((ihom A.op).map (M b).hom)) fun a ↦
          (Edge.isEquivalenceFrom_iff_of_adjunction ((adj b).some.postcompose A.op) e _).1
            (he _ ⟨(a, ⟨b, hb⟩), rfl⟩)
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h.map (evalAt s smallSpaces.{w}))
      simp only [Edge.map_edge, ← NatTrans.comp_app_apply, ihom_map_evalAt]
  refine ⟨h₁, fun F hF s ↦ h₂ (fun F ↦ IsCardinalCompact ((evalAt s D).app _ F) κ) ?_
    (hiso s) (fun K hK p c hp hc ↦ ?_) F hF⟩
  · rintro _ ⟨x, rfl⟩
    rw [hev]
    exact hT _ κ hκ hκ' (hS _ x.2.property) _
      (yonedaEmbedding.isCardinalCompact_evalAt hκ hκ' hA _ _)
  · exact isCardinalCompact_evalAt_of_isColimit hK hc s hp

end SSet

end
