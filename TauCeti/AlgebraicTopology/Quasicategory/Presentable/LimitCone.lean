/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FunctorCategory
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.LimitCone
public import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallLocalClass
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.FunctorCategory
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AccessibleFunctor
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.AdjointFunctorTheorem
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.FullyFaithful
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocalObjects
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Accessible
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Objectwise
import TauCeti.AlgebraicTopology.Quasicategory.Localization.SmallGeneration
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Limits
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RaiseCardinal
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Cone
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Join.SmallSimplices

/-!
# Limit cones in a presentable quasicategory as local objects

Let `D` be a presentable quasicategory and `J` a small quasicategory. We show that the limit cones
of shape `J` in `D` are the local objects for a small set of maps of the presentable quasicategory
`Fun(Δ[0] ⋆ J, D)` of all cones (`SSet.isSmallLocalClass_isLimitCone`).

Restriction to `J` is a functor `ρ : Fun(Δ[0] ⋆ J, D) ⟶ Fun(J, D)` which preserves small limits and
colimits, so it has a left adjoint and a right adjoint. A limit cone `x` is terminal over `ρ x`, so
that the maps `y ⟶ x` correspond to the maps `ρ y ⟶ ρ x`. Hence the right adjoint of `ρ` is fully
faithful with essential image the limit cones, and
`SSet.QCat.exists_small_isLocalObject_iff` applies.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.3.2.15 and 5.5.4.19.
-/

public section

open CategoryTheory MonoidalClosed Opposite Simplicial

universe w

namespace CategoryTheory

variable {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {R : B ⥤ A}

private lemma comp_unit_app_eq (adj : F ⊣ R) (x y : A) :
    (fun f : y ⟶ x ↦ f ≫ adj.unit.app x) = (adj.homEquiv y (F.obj x)) ∘ F.map := by
  ext f
  simp [Adjunction.homEquiv_unit]

/-- Let `F ⊣ R`. The unit at `x` is an isomorphism exactly when `F` is bijective on the maps to
`x`. -/
private lemma isIso_unit_app_iff_bijective_map (adj : F ⊣ R) (x : A) :
    IsIso (adj.unit.app x) ↔ ∀ y, Function.Bijective (F.map : (y ⟶ x) → _) := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun y ↦ ?_
  change Function.Bijective (fun f : y ⟶ x ↦ f ≫ adj.unit.app x) ↔ _
  rw [comp_unit_app_eq, (adj.homEquiv _ _).comp_bijective]

/-- If every object of the target of a left adjoint `F` is the value at an object at which the unit
is an isomorphism, then the counit is an isomorphism. -/
private lemma isIso_counit_of_forall_exists (adj : F ⊣ R)
    (h : ∀ b, ∃ x, F.obj x = b ∧ IsIso (adj.unit.app x)) : IsIso adj.counit := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun b ↦ ?_
  obtain ⟨x, rfl, _⟩ := h b
  exact isIso_of_hom_comp_eq_id _ (adj.left_triangle_components x)

/-- If a functor `F` is bijective on the maps to `x` and to `x'` and `F x = F x'`, then `x` and `x'`
are isomorphic. -/
private lemma nonempty_iso_of_bijective_map {x x' : A}
    (hx : ∀ y, Function.Bijective (F.map : (y ⟶ x) → _))
    (hx' : ∀ y, Function.Bijective (F.map : (y ⟶ x') → _)) (h : F.obj x = F.obj x') :
    Nonempty (x ≅ x') := by
  obtain ⟨f, hf⟩ := (hx' x).2 (eqToHom h)
  obtain ⟨g, hg⟩ := (hx x').2 (eqToHom h.symm)
  exact ⟨⟨f, g, (hx x).1 (by simp [hf, hg]), (hx' x').1 (by simp [hf, hg])⟩⟩

end CategoryTheory

namespace SSet

open QCat HomotopyCategory

/-- A limit-preserving functor between presentable quasicategories which preserves `κ`-filtered
colimits for all `κ` has a left adjoint. -/
private lemma exists_leftAdjoint {C E : QCat.{w + 1}} [IsPresentable.{w, w + 1} C.obj]
    [IsPresentable.{w, w + 1} E.obj] (G : C ⟶ E) [PreservesLimitsOfSize.{w, w + 1} G.hom]
    (hG : ∀ κ : Cardinal.{w}, IsCardinalAccessible C.obj κ →
      PreservesCardinalFilteredColimits G.hom κ) :
    ∃ L : E ⟶ C, Nonempty (Bicategory.Adjunction L G) := by
  have := IsAccessible.isLocallySmall.{w} E.obj
  refine exists_adjunction_of_preservesLimitsOfSize.{w, w + 1} G fun c ↦ ?_
  obtain ⟨κ, -, hκ⟩ := IsPresentable.exists_forall_isCardinalAccessible.{w, w + 1} C.obj
  obtain ⟨μ, hμ, hμ', h⟩ := IsAccessible.exists_forall_isCardinalCompact.{w} E.obj
    (fun _ : Unit ↦ c) κ
  exact ⟨μ, hκ μ hμ hμ', hG μ (hκ μ hμ hμ'), h ()⟩

/-- Precomposition on functors to a presentable quasicategory has a left adjoint. -/
theorem exists_leftAdjoint_precomposition {A B : SSet.{w + 1}} (i : A ⟶ B) (D : QCat.{w + 1})
    [IsPresentable.{w, w + 1} D.obj] [IsPresentable.{w, w + 1} (diagrams A D).obj]
    [IsPresentable.{w, w + 1} (diagrams B D).obj] :
    ∃ L : diagrams A D ⟶ diagrams B D,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk ((pre i).app D.obj))) := by
  have := IsPresentable.hasLimitsOfSize.{w, w + 1} D.obj
  let G : diagrams B D ⟶ diagrams A D := ObjectProperty.homMk ((pre i).app D.obj)
  have : PreservesLimitsOfSize.{w, w + 1} G.hom :=
    inferInstanceAs (PreservesLimitsOfSize.{w, w + 1} ((pre i).app D.obj))
  refine exists_leftAdjoint G fun κ _ ↦ ?_
  have := HasColimitsOfSize.hasCardinalFilteredColimits.{w, w + 1} D.obj κ
  exact preservesCardinalFilteredColimits_pre_app i

/-- Precomposition on functors to a presentable quasicategory has a right adjoint. -/
theorem exists_rightAdjoint_precomposition {A B : SSet.{w + 1}} (i : A ⟶ B) (D : QCat.{w + 1})
    [IsPresentable.{w, w + 1} D.obj] [IsPresentable.{w, w + 1} (diagrams A D).obj]
    [IsPresentable.{w, w + 1} (diagrams B D).obj] :
    ∃ R : diagrams A D ⟶ diagrams B D,
      Nonempty (Bicategory.Adjunction (ObjectProperty.homMk ((pre i).app D.obj)) R) := by
  have := IsAccessible.isLocallySmall.{w} (diagrams A D).obj
  let G : diagrams B D ⟶ diagrams A D := ObjectProperty.homMk ((pre i).app D.obj)
  have : PreservesColimitsOfSize.{w, w + 1} G.hom :=
    inferInstanceAs (PreservesColimitsOfSize.{w, w + 1} ((pre i).app D.obj))
  exact exists_adjunction_of_preservesColimitsOfSize.{w, w + 1} G

/-- Let `F : C ⟶ D` be a functor with a left and a right adjoint, with `C` presentable, and let `P`
be a class of objects of `C`, closed under equivalence, such that `F` is bijective on the maps to an
object of `P` and every object of `D` is the image of an object of `P`. Then `P` is the class of
local objects for a small set of maps. -/
private lemma isSmallLocalClass_of_bijective {C D : QCat.{w + 1}}
    [IsPresentable.{w, w + 1} C.obj] {F : C ⟶ D} {L R : D ⟶ C}
    (adj₁ : Bicategory.Adjunction L F) (adj₂ : Bicategory.Adjunction F R)
    (P : C.obj _⦋0⦌ → Prop)
    (hP : ∀ ⦃x x' : C.obj _⦋0⦌⦄ (e : Edge x x'), e.IsEquivalence → (P x ↔ P x'))
    (hF : ∀ x, P x → ∀ y : C.obj _⦋0⦌, Function.Bijective
      fun f : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x ↦ (mapHomotopyCategory F.hom).map f)
    (hD : ∀ d, ∃ x, F.hom.app _ x = d ∧ P x) :
    IsSmallLocalClass.{w} P := by
  have hF' (x) (hx : P x) (y : C.obj.HomotopyCategory) : Function.Bijective
      fun f : y ⟶ HomotopyCategory.mk x ↦ (mapHomotopyCategory F.hom).map f := by
    induction y with | mk y => exact hF x hx y
  have hu (x) (hx : P x) : IsIso (adj₂.mapHomotopyCategory.unit.app (HomotopyCategory.mk x)) :=
    (isIso_unit_app_iff_bijective_map _ _).2 (hF' x hx)
  have : IsFullyFaithful R.hom := by
    refine adj₂.isFullyFaithful_right_iff_isIso_counit.2 (adj₂.isIso_counit_iff.2
      (isIso_counit_of_forall_exists _ fun b ↦ ?_))
    induction b with | mk b => ?_
    obtain ⟨x, rfl, hx⟩ := hD b
    exact ⟨HomotopyCategory.mk x, rfl, hu x hx⟩
  obtain ⟨W, hW, h⟩ := exists_small_isLocalObject_iff.{w, w + 1} adj₁ adj₂
  refine isSmallLocalClass_iff.2 ⟨W, hW, fun x ↦ ?_⟩
  rw [h, adj₂.isLocalObject_iff_isIso_unit]
  refine ⟨fun hx ↦ ?_, hu x⟩
  obtain ⟨x', hx', hx'P⟩ := hD (F.hom.app _ x)
  obtain ⟨i⟩ := nonempty_iso_of_bijective_map ((isIso_unit_app_iff_bijective_map _ _).1 hx)
    (hF' x' hx'P) (congrArg HomotopyCategory.mk hx'.symm)
  obtain ⟨e, he⟩ := nonempty_iso_mk_iff.1 ⟨i⟩
  exact (hP e he).2 hx'P

/-- **Limit cones are the local objects for a small set of maps.** Let `J` be a quasicategory with a
small set of simplices and let `D` be a presentable quasicategory. There is a small set `W` of maps
of the quasicategory `Fun(Δ[0] ⋆ J, D)` such that a cone `Δ[0] ⋆ J ⟶ D` is a limit cone if and only
if it is `W`-local. -/
theorem isSmallLocalClass_isLimitCone (J D : SSet.{w + 1}) [J.Quasicategory]
    [Small.{w} (Σ n : ℕ, J _⦋n⦌)] [D.Quasicategory] [IsPresentable.{w, w + 1} D] :
    IsSmallLocalClass.{w} fun G : ((ihom (join Δ[0] J)).obj D) _⦋0⦌ ↦
      IsLimitCone (ihomObj₀Equiv _ D G) := by
  have := small_sigma_stdSimplex.{w, w + 1} 0
  let E : QCat.{w + 1} := ⟨D, inferInstance⟩
  have : IsPresentable.{w, w + 1} E.obj := ‹_›
  have : IsPresentable.{w, w + 1} (diagrams J E).obj := isPresentable_ihom J D
  have : IsPresentable.{w, w + 1} (diagrams (join Δ[0] J) E).obj :=
    isPresentable_ihom (join Δ[0] J) D
  have := IsPresentable.hasLimitsOfSize.{w, w + 1} D
  obtain ⟨L, ⟨adj₁⟩⟩ := exists_leftAdjoint_precomposition (join.inr Δ[0] J) E
  obtain ⟨R, ⟨adj₂⟩⟩ := exists_rightAdjoint_precomposition (join.inr Δ[0] J) E
  refine isSmallLocalClass_of_bijective adj₁ adj₂
    (fun G ↦ IsLimitCone (ihomObj₀Equiv _ D G))
    (fun _ _ e he ↦ isLimitCone_iff_of_isEquivalence e he) (fun G hG y ↦ ?_) fun q ↦ ?_
  · obtain ⟨G, rfl⟩ := (ihomObj₀Equiv _ D).symm.surjective G
    rw [Equiv.apply_symm_apply] at hG
    exact (slice.IsLimit.isTerminalVertexOver hG).bijective_mapHomotopyCategory_map y
  · obtain ⟨q, rfl⟩ := (ihomObj₀Equiv _ D).symm.surjective q
    obtain ⟨c, hc⟩ := HasLimitsOfSize.exists_isLimit_of_small.{w, w + 1} q
    refine ⟨(ihomObj₀Equiv _ D).symm (slice.objEquiv c).val, ?_, ?_⟩
    · exact (pre_app_app_ihomObj₀Equiv_symm _ _).trans
        (congrArg _ (slice.objEquiv c).property)
    · rw [Equiv.apply_symm_apply]
      exact (isLimitCone_iff c).2 hc

end SSet
