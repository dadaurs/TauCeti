/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.IndexRestriction
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.StrictCorepresentation

/-!
# The underlying diagram of a family of symmetric monoidal quasicategories

Let `M : Fin_* × T ⥤ SSet` be a strict family of symmetric monoidal quasicategories with colimits
of the shapes `K`, and let `Φ` be the associated functor to commutative algebras in the operad of
functors of several variables. We show that the composite of `Φ` with evaluation at `⟨1⟩` is
equivalent to the functor given by the strict diagram `t ↦ M(⟨1⟩, t)`.

## Main definitions

* `SSet.IsMultilinearFamily.underlying`: the strict diagram `t ↦ M(⟨1⟩, t)` in the simplicial
  category of functors of several variables.

## Main results

* `SSet.IsMultilinearFamily.IsAssociated.equivalentFunctors_underlying`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Definition 3.9.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti
open scoped Prod

namespace SSet

open MultilinearOperators HomotopyCategory InfinityOperad

attribute [local instance] uliftCategory

namespace IsMultilinearFamily

variable {ι : Type w'} {K : ι → SSet.{u}} {T : Type u} [SmallCategory T]
  {M : FinPointed.{u} × T ⥤ SSet.{u}} {P : SSet.{u} → Prop}
  (hM : IsMultilinearFamily K M) (hP : ∀ t, P (M.obj (.mk 1, t)))

include hM in
/-- The transition functors define continuous functors of one variable. -/
lemma isContinuous_transition {t t' : T} (f : t ⟶ t') (l : Fin 1) :
    (ColimitSketch.pi fun _ : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) l ↦
      .ofSSet K (M.obj (.mk 1, t))).IsContinuous
        (piObj.proj (fun _ : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) l ↦ M.obj (.mk 1, t))
          ⟨l, rfl⟩ ≫ monoidFamily.transition M f) :=
  (isContinuous_pi_iff_of_subsingleton
    (A := fun _ : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) l ↦ M.obj (.mk 1, t))
    (i := ⟨l, rfl⟩) K _).2 (hM.preservesColimitsOfShapes f)

/-- The sequence with one term given by a member of the family. -/
@[expose]
def underlyingObj (t : T) : MultilinearOperators K P :=
  MultilinearDiagram.sequence K (monoidFamily M) (P := P) (fun l _ ↦ hP l.2) (.mk 1, t)

/-- The operation of one variable given by a transition functor. -/
@[expose]
def underlyingMap {t t' : T} (f : t ⟶ t') :
    underlyingObj (K := K) hP t ⟶ underlyingObj hP t' :=
  ⟨𝟙 (FinPointed.mk.{u} 1), fun l ↦ ⟨(ihomObj₀Equiv _ _).symm
    (piObj.proj (fun _ : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) l ↦ M.obj (.mk 1, t))
      ⟨l, rfl⟩ ≫ monoidFamily.transition M f), (mem_multilinear_obj_zero_iff _).2
        ((congrArg (ColimitSketch.IsContinuous _) (Equiv.apply_symm_apply _ _)).mpr
          (hM.isContinuous_transition f l))⟩⟩

lemma ihomObj₀Equiv_underlyingMap {t t' : T} (f : t ⟶ t') (l : Fin 1) :
    ihomObj₀Equiv _ _ ((underlyingMap hM hP f).2 l).val =
      piObj.proj (fun _ : FinPointed.Hom.Over (𝟙 (FinPointed.mk.{u} 1)) l ↦ M.obj (.mk 1, t))
        ⟨l, rfl⟩ ≫ monoidFamily.transition M f :=
  Equiv.apply_symm_apply _ _

/-- Morphisms over the identity of `⟨1⟩` are equal if their components are. -/
lemma underlyingObj_hom_ext {t t' : T} {f g : underlyingObj (K := K) hP t ⟶ underlyingObj hP t'}
    (hf : f.1 = 𝟙 (FinPointed.mk.{u} 1)) (hg : g.1 = 𝟙 (FinPointed.mk.{u} 1))
    (h : ∀ l, HEq (ihomObj₀Equiv _ _ (f.2 l).val) (ihomObj₀Equiv _ _ (g.2 l).val)) : f = g := by
  obtain ⟨f₁, f₂⟩ := f
  obtain ⟨g₁, g₂⟩ := g
  obtain rfl : f₁ = g₁ := hf.trans hg.symm
  exact mapping_ext fun l ↦ (ihomObj₀Equiv _ _).injective (eq_of_heq (h l))

lemma underlyingMap_id (t : T) : underlyingMap hM hP (𝟙 t) = 𝟙 _ :=
  underlyingObj_hom_ext hP rfl rfl fun l ↦ heq_of_eq <| by
    refine (ihomObj₀Equiv_underlyingMap hM hP _ l).trans ?_
    refine .trans ?_ (ihomObj₀Equiv_projSimplex _ _).symm
    exact (congrArg (_ ≫ ·) (M.map_id _)).trans (Category.comp_id _)

lemma underlyingMap_comp {t t' t'' : T} (f : t ⟶ t') (g : t' ⟶ t'') :
    underlyingMap hM hP (f ≫ g) = underlyingMap hM hP f ≫ underlyingMap hM hP g :=
  underlyingObj_hom_ext hP rfl rfl fun l ↦ heq_of_eq <| by
    refine (ihomObj₀Equiv_underlyingMap hM hP _ l).trans ?_
    refine .trans ?_ (ihomObj₀Equiv_multiComp _ _ _ _ _ _).symm
    have h : monoidFamily.transition M (f ≫ g) =
        monoidFamily.transition M f ≫ monoidFamily.transition M g :=
      (congrArg M.map (Prod.ext rfl rfl)).trans (M.map_comp (𝟙 (FinPointed.mk 1) ×ₘ f) (𝟙 _ ×ₘ g))
    refine (congrArg (_ ≫ ·) h).trans ?_
    refine .trans ?_ (congrArg (_ ≫ ·) (ihomObj₀Equiv_underlyingMap hM hP g l)).symm
    refine (Category.assoc _ _ _).symm.trans (.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ monoidFamily.transition M g) ?_
    refine .trans ?_ (congrArg (piObj.reindex (overIncl (𝟙 (FinPointed.mk.{u} 1))
      (𝟙 (FinPointed.mk 1)) l ⟨l, rfl⟩) (fun _ ↦ M.obj (.mk 1, t)) ≫ ·)
        (ihomObj₀Equiv_underlyingMap hM hP f l)).symm
    rfl

/-- The strict diagram of the underlying quasicategories of a family. -/
@[expose]
def underlying {T' : Type (u + 1)} [SmallCategory T'] (E : T' ⥤ ULift.{u + 1} T) :
    T' ⥤ MultilinearOperators K P where
  obj t := underlyingObj hP (E.obj t).down
  map f := underlyingMap hM hP (E.map f)
  map_id t := (congrArg (underlyingMap hM hP) (E.map_id t)).trans (underlyingMap_id hM hP _)
  map_comp f g := (congrArg (underlyingMap hM hP) (E.map_comp f g)).trans
    (underlyingMap_comp hM hP _ _)

variable [IsColimitClass K P] [∀ l, Quasicategory (M.obj l)]

/-- **The underlying diagram.** The composite of an associated functor with evaluation at `⟨1⟩` is
the functor given by the strict diagram of the underlying quasicategories. -/
theorem IsAssociated.equivalentFunctors_underlying {hM : IsMultilinearFamily K M}
    {hP : ∀ t, P (M.obj (.mk 1, t))}
    (h₀ : ∀ t, ∃ a, (M.obj (.mk 1, t)).IsInitialVertex a)
    (hS : ∀ t, IsSegalDiagram (monoidFamily.member M t))
    {T' : Type (u + 1)} [SmallCategory T'] {E : T' ⥤ ULift.{u + 1} T}
    {Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))} (h : hM.IsAssociated hP E Φ) :
    EquivalentFunctors
      (nerveMap (CategoryTheory.Prod.sectR (FinPointed.mk.{u + 1} 1) T') ≫
        commAlgebras.toDiagram Φ)
      (nerveToSimplicialNerve (underlying hM hP E)) := by
  let Θ := hM.isMultilinear.diagram P
  let F : ULift.{u + 1} T ⥤ ULift.{u + 1} (FinPointed.{u} × T) :=
    { obj t := .up (.mk 1, t.down)
      map {t t'} f := show ((FinPointed.mk 1, t.down) : FinPointed.{u} × T) ⟶ (.mk 1, t'.down) from
        𝟙 (FinPointed.mk 1) ×ₘ f
      map_id t := rfl
      map_comp f g := rfl }
  let β : E ⋙ F ⟶ CategoryTheory.Prod.sectR (FinPointed.mk.{u + 1} 1) T' ⋙ familyIndex E :=
    { app t := 𝟙 (F.obj (E.obj t))
      naturality _ _ f := (Category.comp_id (F.map (E.map f))).trans
        (Category.id_comp (F.map (E.map f))).symm }
  have (t : T') : IsIso (β.app t) := inferInstanceAs (IsIso (𝟙 (F.obj (E.obj t))))
  have : IsIso β := NatIso.isIso_of_isIso_app β
  have hΘ := hM.isMultilinear.kanComplex_diagram (P := P)
  have hr (n : ULift.{u + 1} (FinPointed.{u} × T)) (Y : MultilinearOperators K P) :=
    hM.isMultilinear.isWeakHomotopyEquivalence_corepMap (P := P) (fun l _ ↦ hP l.2) n.down
      (fun _ ↦ (h₀ n.down.2).choose_spec) (hS n.down.2 n.down.1) Y
  have h₁ := h.restrictIndex β hΘ hr
  have hr' (l : ULift.{u + 1} T) (Y : MultilinearOperators K P) : IsWeakHomotopyEquivalence
      (CopresheafDiagram.Cograph.corepMap (Θ.precomp F) (l := l) (MultilinearDiagram.projections K
        (monoidFamily M) (P := P) (fun l _ ↦ hP l.2) (F.obj l).down) Y) :=
    (congrArg IsWeakHomotopyEquivalence
      ((CopresheafDiagram.Cograph.corepMap_eq (Θ := Θ.precomp F) (l := l) _ Y).trans
        (CopresheafDiagram.Cograph.corepMap_eq (Θ := Θ) (l := F.obj l) _ Y).symm)).mpr
          (hr (F.obj l) Y)
  have h₂ := CopresheafDiagram.Cograph.corepresents_of_strict (Θ := Θ.precomp F)
    (r := fun t ↦ MultilinearDiagram.projections K (monoidFamily M) (P := P) (fun l _ ↦ hP l.2)
      (.mk 1, t.down)) E (fun {_ _} f ↦ underlyingMap hM hP (E.map f))
      (underlying hM hP E).map_id (underlying hM hP E).map_comp fun {i j} f ↦ ?_
  · exact h₁.equivalentFunctors (fun l ↦ hΘ (F.obj l)) hr' h₂
  · have h₃ := hM.isMultilinear.corepMap_projections (P := P) (fun l _ ↦ hP l.2)
      (.mk 1, (E.obj i).down) (underlyingObj hP (E.obj j).down)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((CopresheafDiagram.Cograph.corepMap_eq (Θ := Θ.precomp F) (l := E.obj i) _ _).trans
        ((CopresheafDiagram.Cograph.corepMap_eq (Θ := Θ) (l := F.obj (E.obj i)) _ _).symm.trans
          h₃)) (op ⦋0⦌)) _).trans ?_
    refine (congrArg _ (MultilinearOperators.homEquiv'_apply _)).trans ?_
    refine MultilinearDiagram.values_ext rfl fun l ↦ ?_
    let f' : (E.obj i).down ⟶ (E.obj j).down := E.map f
    have h₄ : M.map (FinPointed.ρ l ×ₘ 𝟙 (E.obj i).down) ≫ M.map (𝟙 (FinPointed.mk 1) ×ₘ f') =
        M.map (𝟙 (FinPointed.mk 1) ×ₘ f') ≫ M.map (FinPointed.ρ l ×ₘ 𝟙 (E.obj j).down) := by
      refine (M.map_comp _ _).symm.trans (.trans (congrArg M.map ?_) (M.map_comp _ _))
      exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    refine (pre_app_app_ihomObj₀Equiv_symm (piObj.lift ((monoidFamily M).fiberProjections
      (l := (.mk 1, (E.obj i).down)) (𝟙 (FinPointed.mk.{u} 1)) l)) _).trans ?_
    refine .trans ?_ (pre_app_app_ihomObj₀Equiv_symm (M.map (𝟙 (FinPointed.mk 1) ×ₘ f'))
      (M.map (FinPointed.ρ l ×ₘ 𝟙 (E.obj j).down))).symm
    exact congrArg (ihomObj₀Equiv _ _).symm h₄

end IsMultilinearFamily

end SSet

end
