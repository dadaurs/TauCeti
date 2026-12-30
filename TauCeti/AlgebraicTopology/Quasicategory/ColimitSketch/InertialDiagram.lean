/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearPoints
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MultilinearReplacement
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary

/-!
# Families of commutative monoids from multilinear diagrams

Let `M` be a multilinear diagram on `Fin_* × T` with the first projection as its index functor,
whose values are the products of their factors. Suppose that `M` is *inertial*: the components of
the maps of `M` over inert maps are equivalences between factors. We show that the functor `S` of
`M`, with the inert projections `S(⟨n⟩, t) ⟶ S(⟨1⟩, t)` in place of the projections of `M`, is a
multilinear family of homotopy commutative monoids, and that a functor which is associated with `M`
is associated with this family.

## Main definitions

* `SSet.MultilinearDiagram.IsInertial`

## Main results

* `SSet.MultilinearDiagram.IsInertial.isSegalDiagram`
* `SSet.MultilinearDiagram.IsInertial.isMultilinearFamily`
* `SSet.MultilinearDiagram.IsInertial.isAssociated`

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti
open scoped Prod

namespace SSet

open MultilinearOperators HomotopyCategory QCat

attribute [local instance] uliftCategory

variable {ι : Type w'} {K : ι → SSet.{u}} {T : Type u} [SmallCategory T]

/-- If the projections of `M` are the inert ones, multilinearity gives a multilinear family. -/
theorem IsMultilinearFamily.of_isMultilinear {S : FinPointed.{u} × T ⥤ SSet.{u}}
    [∀ l, Quasicategory (S.obj l)] (hS : (monoidFamily S).IsMultilinear K) :
    IsMultilinearFamily K S where
  isMultilinearMonoid t m n β j := hS (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t)) j
  preservesColimitsOfShapes {t t'} f := by
    let β : (FinPointed.mk.{u} 1, t) ⟶ (.mk 1, t') := 𝟙 (FinPointed.mk.{u} 1) ×ₘ f
    have hρ : FinPointed.ρ (n := .mk.{u} 1) 0 = 𝟙 _ := FinPointed.hom_ext fun i ↦ by
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · exact (FinPointed.ρ _).map_zero
      · obtain rfl := Subsingleton.elim i 0
        exact FinPointed.ρ_toFun_self _
    obtain ⟨g, hg, hg'⟩ := hS β (0 : Fin 1)
    let i₀ : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) (0 : Fin 1) := ⟨0, rfl⟩
    let B : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) (0 : Fin 1) → SSet.{u} :=
      fun _ ↦ S.obj (.mk 1, t)
    have hg₁ : piObj.proj B i₀ ≫ piObj.unarySection B i₀ ≫ g = g :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (piObj.proj_unarySection B i₀)).trans
        (Category.id_comp _))
    have hg₂ : PreservesColimitsOfShapes K (piObj.unarySection B i₀ ≫ g) :=
      (isContinuous_pi_iff_of_subsingleton (A := B) (i := i₀) K _).1 (hg₁.symm ▸ hg)
    refine (EquivalentFunctors.preservesColimitsOfShapes_iff K ?_).2 hg₂
    have h₁ : S.map (FinPointed.ρ (n := .mk.{u} 1) 0 ×ₘ 𝟙 t) = 𝟙 _ := by
      rw [hρ]
      exact S.map_id _
    have h₂ : S.map (FinPointed.ρ (n := .mk.{u} 1) 0 ×ₘ 𝟙 t') = 𝟙 _ := by
      rw [hρ]
      exact S.map_id _
    refine (EquivalentFunctors.of_eq ?_).trans
      ((show EquivalentFunctors _ _ from hg').trans (.of_eq ?_))
    · exact ((congrArg (S.map β ≫ ·) h₂).trans (Category.comp_id _)).symm
    · refine (congrArg (piObj.lift _ ≫ ·) hg₁.symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.id_comp _))

namespace MultilinearDiagram

/-- The index functor is the first projection, and the components of the maps over inert maps of
finite pointed sets and identities of `T` are equivalences between factors. -/
structure IsInertial (M : MultilinearDiagram (FinPointed.{u} × T))
    [∀ l i, Quasicategory (M.factor l i)] : Prop where
  index_eq : M.index = CategoryTheory.Prod.fst _ _
  exists_component {m n : FinPointed.{u}} (t : T) (β : m ⟶ n) (h : β.IsInert)
    (j : Fin (M.index.obj (n, t)).len)
    (i : FinPointed.Hom.Over (M.index.map (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t))) j) :
    ∃ c : M.factor (m, t) i.val ⟶ M.factor (n, t) j,
      IsCategoricalEquivalence (X := ⟨M.factor (m, t) i.val, inferInstance⟩)
        (Y := ⟨M.factor (n, t) j, inferInstance⟩) (ObjectProperty.homMk c) ∧
      EquivalentFunctors (M.functor.map (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t)) ≫ M.proj (n, t) j)
        (M.proj (m, t) i.val ≫ c)

namespace IsInertial

variable {M : MultilinearDiagram (FinPointed.{u} × T)} [∀ l, Quasicategory (M.functor.obj l)]
  [∀ l i, Quasicategory (M.factor l i)] (h : M.IsInertial)
  (hS : ∀ l, IsCategoricalEquivalence (X := ⟨M.functor.obj l, inferInstance⟩)
    (Y := ⟨piObj (M.factor l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (M.proj l))))

/-- The projection of `S(⟨1⟩, t)` to its only factor is an equivalence. -/
private lemma isCategoricalEquivalence_proj_one {S : FinPointed.{u} × T ⥤ SSet.{u}}
    {A : ∀ l : FinPointed.{u} × T, Fin l.1.len → SSet.{u}} {p : ∀ l i, S.obj l ⟶ A l i}
    [∀ l, Quasicategory (S.obj l)] [hA : ∀ l i, Quasicategory (A l i)]
    (hS : ∀ l, IsCategoricalEquivalence (X := ⟨S.obj l, inferInstance⟩)
      (Y := ⟨piObj (A l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (p l)))) (t : T) :
    IsCategoricalEquivalence (X := ⟨S.obj (.mk 1, t), inferInstance⟩)
      (Y := ⟨A (.mk 1, t) (0 : Fin 1), inferInstance⟩)
        (ObjectProperty.homMk (p (.mk 1, t) (0 : Fin 1))) := by
  have : Subsingleton (Fin (FinPointed.mk.{u} 1).len) := inferInstanceAs (Subsingleton (Fin 1))
  let F : (⟨piObj (A (.mk 1, t)), inferInstance⟩ : QCat) ⟶
      ⟨A (.mk 1, t) (0 : Fin 1), inferInstance⟩ :=
    ObjectProperty.homMk (piObj.proj (A (.mk 1, t)) (0 : Fin 1))
  have : IsIso F := ⟨ObjectProperty.homMk (piObj.unarySection _ _),
    ObjectProperty.hom_ext _ (piObj.proj_unarySection _ _),
    ObjectProperty.hom_ext _ (piObj.unarySection_proj _ _)⟩
  exact (hS (.mk 1, t)).comp (.of_isIso F)

/-- The comparison of the inert projections with the projections of `M`. -/
private lemma exists_isReplacement {S : FinPointed.{u} × T ⥤ SSet.{u}}
    {A : ∀ l : FinPointed.{u} × T, Fin l.1.len → SSet.{u}} {p : ∀ l i, S.obj l ⟶ A l i}
    [∀ l, Quasicategory (S.obj l)] [hA : ∀ l i, Quasicategory (A l i)]
    (h : IsInertial (T := T) ⟨CategoryTheory.Prod.fst _ _, S, A, p⟩)
    (hS : ∀ l, IsCategoricalEquivalence (X := ⟨S.obj l, inferInstance⟩)
      (Y := ⟨piObj (A l), inferInstance⟩) (ObjectProperty.homMk (piObj.lift (p l)))) :
    ∃ a : ∀ (l : FinPointed.{u} × T) (i : Fin l.1.len), S.obj (FinPointed.mk.{u} 1, l.2) ⟶ A l i,
      IsReplacement (L := FinPointed.{u} × T) ⟨CategoryTheory.Prod.fst _ _, S, A, p⟩
        (S' := S) (A' := fun l _ ↦ S.obj (.mk 1, l.2))
        (fun l i ↦ S.map (FinPointed.ρ i ×ₘ 𝟙 l.2)) (𝟙 S) a := by
  have hp := isCategoricalEquivalence_proj_one hS
  have hc (l : FinPointed.{u} × T) (i : Fin l.1.len) := h.exists_component
    l.2 (FinPointed.ρ i) (FinPointed.isInert_ρ i) (0 : Fin 1) ⟨i, FinPointed.ρ_toFun_self i⟩
  choose c hc hc' using hc
  choose b hb hb' using fun l i ↦ (hc l i).exists_inverse
  refine ⟨fun l i ↦ p (.mk 1, l.2) (0 : Fin 1) ≫ (b l i).hom, fun l ↦ .id _, fun l i ↦
    (hp l.2).comp (hb l i), fun l i ↦ ?_⟩
  refine (EquivalentFunctors.of_eq (Category.assoc _ _ _).symm).trans ?_
  refine ((show EquivalentFunctors _ _ from hc' l i).comp_right (b l i).hom).trans ?_
  refine (EquivalentFunctors.of_eq (Category.assoc _ _ _)).trans ?_
  exact ((hb' l i).comp_left (p l i)).trans (.of_eq ((Category.comp_id _).trans
    (Category.id_comp _).symm))

include h hS

/-- The underlying quasicategories of the family are equivalent to factors of `M`. -/
theorem exists_isCategoricalEquivalence_proj (t : T) : ∃ i, IsCategoricalEquivalence
    (X := ⟨M.functor.obj (.mk 1, t), inferInstance⟩) (Y := ⟨M.factor (.mk 1, t) i, inferInstance⟩)
      (ObjectProperty.homMk (M.proj (.mk 1, t) i)) := by
  obtain ⟨J, S, A, p⟩ := M
  obtain rfl : J = CategoryTheory.Prod.fst _ _ := h.index_eq
  exact ⟨(0 : Fin 1), isCategoricalEquivalence_proj_one hS t⟩

theorem isSegalDiagram (t : T) : IsSegalDiagram (monoidFamily.member M.functor t) := by
  obtain ⟨J, S, A, p⟩ := M
  obtain rfl : J = CategoryTheory.Prod.fst _ _ := h.index_eq
  obtain ⟨a, ha⟩ := exists_isReplacement h hS
  exact fun n ↦ ha.isCategoricalEquivalence_lift (n, t) (hS (n, t))

theorem isMultilinearFamily (hM : M.IsMultilinear K) : IsMultilinearFamily K M.functor := by
  obtain ⟨J, S, A, p⟩ := M
  obtain rfl : J = CategoryTheory.Prod.fst _ _ := h.index_eq
  obtain ⟨a, ha⟩ := exists_isReplacement h hS
  exact .of_isMultilinear (ha.isMultilinear hM)

/-- **Invariance.** A functor that is associated with an inertial multilinear diagram is associated
with the multilinear family given by its functor. -/
theorem isAssociated {P : SSet.{u} → Prop} [IsColimitClass K P] {hM : M.IsMultilinear K}
    {hP : ∀ l i, P (M.factor l i)} (hP' : ∀ t, P (M.functor.obj (.mk 1, t)))
    (h₀ : ∀ X, P X → ∃ a, X.IsInitialVertex a) {I : Type (u + 1)} [SmallCategory I]
    {E : I ⥤ ULift.{u + 1} (FinPointed.{u} × T)}
    {s : nerve I ⟶ SimplicialNerve (MultilinearOperators K P)} (hs : hM.IsAssociated hP E s) :
    (h.isMultilinearFamily hS hM).isMultilinear.IsAssociated (P := P) (fun l _ ↦ hP' l.2) E s := by
  obtain ⟨J, S, A, p⟩ := M
  obtain rfl : J = CategoryTheory.Prod.fst _ _ := h.index_eq
  obtain ⟨a, ha⟩ := exists_isReplacement h hS
  exact ha.isAssociated (hP := hP) (fun l _ ↦ hP' l.2) (fun l i ↦ h₀ _ (hP l i))
    (fun l _ ↦ h₀ _ (hP' l.2)) hS hs

end IsInertial

end MultilinearDiagram

end SSet

end
