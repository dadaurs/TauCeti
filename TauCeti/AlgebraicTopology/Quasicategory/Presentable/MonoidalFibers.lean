/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FiberwiseCompact
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.PresentablyMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FinitePower
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SeparateColimits
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit

/-!
# The fibres of a presentably symmetric monoidal quasicategory

Let `q : C^⊗ ⟶ N(Fin_*)` be a `κ`-presentably symmetric monoidal quasicategory, for an uncountable
regular cardinal `κ`. The fibre of `q` over `⟨n⟩` is the finite power `C^n`. We show that it is
`κ`-accessible, that its compact objects are the families of compact objects of `C`, and that the
transport functors preserve small sifted colimits and compact objects. So `q` satisfies the
condition `SSet.HasAccessibleFibers`, under which filtered colimits in the fibres are compact
colimits in `C^⊗`.

## Main results

* `SSet.IsCardinalPresentablyMonoidal.isCardinalCompact_iff`: the compact objects of the fibres.
* `SSet.IsCardinalPresentablyMonoidal.hasAccessibleFibers`

## References

* J. Lurie, *Higher Algebra*, §3.2.3 and Lemma 5.3.2.12.
-/

public section

universe w

open CategoryTheory Limits Opposite Simplicial TauCeti SSet.SymmetricMonoidal SSet.InfinityOperad
  SSet.CoCartesianTransport

namespace SSet.IsCardinalPresentablyMonoidal

variable {X : SSet.{w + 1}} {κ : Cardinal.{w}} {q : X ⟶ nerve FinPointed.{w + 1}}
  [CoCartesianFibration q]

/-- The transports along the inert projections whose product is an equivalence. -/
private lemma exists_transports (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q)
    (n : FinPointed.{w + 1}) :
    ∃ T : ∀ i : Fin n.len, CoCartesianTransport q (nerve.edgeMk (FinPointed.ρ i)),
      QCat.IsCategoricalEquivalence (X := ⟨fiber q n.vertex, inferInstance⟩)
        (Y := ⟨∏ᶜ fun _ : Fin n.len ↦ (fiber q (FinPointed.mk 1).vertex : SSet), inferInstance⟩)
        (ObjectProperty.homMk (piFunctor T)) :=
  (isSegal_iff q).1 hq.symmetricMonoidal.isSegal n

/-- **Compact objects of the fibres.** An object of the fibre `C^n` is `κ`-compact exactly when it
is a family of `κ`-compact objects of `C`. -/
theorem isCardinalCompact_iff (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q)
    (hκ' : Cardinal.aleph0 < κ) (n : FinPointed.{w + 1}) (x : (fiber q n.vertex : SSet) _⦋0⦌) :
    IsCardinalCompact x κ ↔
      x.val ∈ (fullSubcategory q fun x ↦ IsCardinalCompact x κ).obj (op ⦋0⦌) := by
  obtain ⟨T, hT⟩ := hq.exists_transports n
  have := hq.isCardinalAccessible
  have := hq.hasColimitsOfSize
  have hκ :=
    IsCardinalAccessible.isRegular (C := (fiber q (FinPointed.mk 1).vertex : SSet)) (κ := κ)
  rw [mem_fullSubcategory_iff_forall_transport
    isClosedUnderEquivalences_isCardinalCompact'.{w, w + 1} T]
  refine (hT.isCardinalCompact_iff x κ).symm.trans
    ((isCardinalCompact_pi_iff n.len hκ hκ' _).trans (forall_congr' fun i ↦ ?_))
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (piFunctor_π T i) (op ⦋0⦌)) x
  exact iff_of_eq (congrArg (fun y ↦ IsCardinalCompact y κ) h)

/-- **The fibres of a presentably symmetric monoidal quasicategory are accessible.** -/
theorem hasAccessibleFibers (hq : IsCardinalPresentablyMonoidal.{w, w + 1} κ q)
    (hκ' : Cardinal.aleph0 < κ) : HasAccessibleFibers κ q := by
  have := hq.isCardinalAccessible
  have := hq.hasColimitsOfSize
  have hκ :=
    IsCardinalAccessible.isRegular (C := (fiber q (FinPointed.mk 1).vertex : SSet)) (κ := κ)
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun {s t e} T K _ _ _ _ φ hφ ↦ ?_, fun {s t e} T z hz ↦ ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, FinPointed.vertex n = s := nerveEquiv.symm.surjective s
    obtain ⟨T, hT⟩ := hq.exists_transports n
    exact (hT.isCardinalAccessible_iff κ).2 (isCardinalAccessible_pi n.len hκ hκ')
  · obtain ⟨n, rfl⟩ : ∃ n, FinPointed.vertex n = s := nerveEquiv.symm.surjective s
    obtain ⟨T, hT⟩ := hq.exists_transports n
    have := hasCardinalSmallColimits_pi (κ := κ) (C := (fiber q (FinPointed.mk 1).vertex : SSet))
      n.len
    exact hT.hasCardinalSmallColimits
  · have := hq.symmetricMonoidal
    have hK : PreservesTensorColimits (fun _ : PUnit.{1} ↦ K) q := fun a ↦ by
      obtain ⟨s, t, h₀, h₁, h₂, ht⟩ := hq.preservesTensorColimits a
      have := (preservesColimitsOfShapes_smallShape_iff t).1 ht
      exact ⟨s, t, h₀, h₁, h₂, (preservesColimitsOfShapes_iff_isColimit_map _ t).2
        fun _ _ _ h _ hc ↦ PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} t h hc⟩
    exact hK.isColimitCocone_comp_transport ((hasColimitsOfShapes_iff_exists_isColimit _).2
      fun _ p ↦ HasColimitsOfSize.exists_isColimit_of_small.{w, w + 1} p) T hφ
  · obtain ⟨m, rfl⟩ : ∃ n, FinPointed.vertex n = s := nerveEquiv.symm.surjective s
    obtain ⟨n, rfl⟩ : ∃ n, FinPointed.vertex n = t := nerveEquiv.symm.surjective t
    obtain ⟨f, hf, -⟩ := T.exists_isCoCartesian z
    exact (hq.isCardinalCompact_iff hκ' n _).2
      (hq.isTensorClosed.mem_of_isCoCartesian ((hq.isCardinalCompact_iff hκ' m z).1 hz) f hf)

end SSet.IsCardinalPresentablyMonoidal
