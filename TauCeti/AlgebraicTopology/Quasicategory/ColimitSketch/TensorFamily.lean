/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModelBaseChange
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidFamily
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidULift
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.DegenerateTransport
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidProduct

/-!
# Families of symmetric monoidal `∞`-categories whose tensor products preserve colimits

Let `S` be an `∞`-category. A family of symmetric monoidal `∞`-categories over `S`, functorial for
symmetric monoidal functors, is given by a coCartesian fibration `p : X ⟶ N(Fin_*) × S` whose
restriction to `N(Fin_*) × {s}` is a symmetric monoidal `∞`-category for each object `s` of `S`. We
consider families for which the tensor products and the transition functors preserve colimits of
given shapes `K`. For a functor `ℓ : N(T) ⟶ S` from the nerve of a small category, the strict model
of the restriction of `p` is a functor `Fin_* × T ⥤ SSet`, which is a multilinear family.

## Main definitions

* `SSet.IsTensorFamily K p`: families of symmetric monoidal `∞`-categories, as above.
* `SSet.familyModel p ℓ`: the strict model.
* `SSet.familyModel.toMember`: the comparison of its members with the strict models of the members
  of the family `p`.

## Main results

* `SSet.IsTensorFamily.isMultilinearFamily`
* `SSet.IsTensorFamily.isSegalDiagram`
* `SSet.familyModel.isCategoricalEquivalence_transition`: the transition functors over degenerate
  edges are equivalences.

## References

* J. Lurie, *Higher Algebra*, Remark 2.4.2.6 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
open scoped Prod

namespace SSet

variable {ι : Type w'} (K : ι → SSet.{u}) {X S : SSet.{u}} (p : X ⟶ nerve FinPointed.{u} ⊗ S)

/-- A family of symmetric monoidal `∞`-categories over `S`: a coCartesian fibration over
`N(Fin_*) × S` whose members are symmetric monoidal, such that the tensor products of the members
and the functors between underlying `∞`-categories given by the edges of `S` preserve colimits of
the shapes `K`. -/
structure IsTensorFamily : Prop where
  coCartesianFibration : CoCartesianFibration p
  /-- The member over a vertex `s`. -/
  exists_member (s : S _⦋0⦌) : ∃ (Y : SSet.{u}) (a : Y ⟶ X) (q : Y ⟶ nerve FinPointed.{u}),
    IsPullback a q p (lift (𝟙 _) (const s)) ∧ SymmetricMonoidal q ∧ PreservesTensorColimits K q
  /-- Transport of underlying objects. -/
  preservesColimitsOfShapes {x y : (nerve FinPointed.{u} ⊗ S : SSet) _⦋0⦌} (e : Edge x y)
    (he : (fst _ _ : nerve FinPointed.{u} ⊗ S ⟶ _).app _ e.edge =
      (Edge.id (FinPointed.mk.{u} 1).vertex).edge) (F : CoCartesianTransport p e) :
    PreservesColimitsOfShapes K F.functor

variable {T : Type u} [SmallCategory T] (ℓ : nerve T ⟶ S)

/-- The strict model of the restriction of a family along a functor from the nerve of a category. -/
@[expose]
noncomputable def familyModel : FinPointed.{u} × T ⥤ SSet.{u} :=
  strictModelAlong p ((nerve.prodIso _ _).hom ≫ nerve FinPointed.{u} ◁ ℓ)

namespace familyModel

instance [InnerFibration p] (l : FinPointed.{u} × T) : Quasicategory ((familyModel p ℓ).obj l) :=
  inferInstanceAs (Quasicategory ((strictModelAlong p _).obj l))

lemma edgeMk_map_familyBase_edge {t t' : T} (f : t ⟶ t') :
    ((nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1) ×ₘ f)).map
      ((nerve.prodIso _ _).hom ≫ nerve FinPointed.{u} ◁ ℓ)).edge =
        ((Edge.id (FinPointed.mk.{u} 1).vertex).edge, ((nerve.edgeMk f).map ℓ).edge) := by
  refine (Edge.map_edge _ _).trans ?_
  refine (congrArg ((nerve FinPointed.{u} ◁ ℓ).app _)
    (nerve.prodIso_hom_app_edgeMk_edge (𝟙 (FinPointed.mk.{u} 1)) f)).trans ?_
  exact Prod.ext (congrArg Edge.edge (nerve.edgeMk_id _)) (Edge.map_edge _ _).symm

variable {p} in
/-- The comparison of a member of the strict model with the strict model of the corresponding member
of the family. -/
noncomputable def toMember {Y : SSet.{u}} {a : Y ⟶ X} {q : Y ⟶ nerve FinPointed.{u}} {t : T}
    (sq : IsPullback a q p (lift (𝟙 _) (const (ℓ.app (op ⦋0⦌) (nerveEquiv.symm t))))) :
    monoidFamily.member (familyModel p ℓ) t ⟶ strictModel q :=
  strictModelAlong.baseChange sq (CategoryTheory.Prod.sectL _ t) (by
    rw [← Category.assoc, commAlgebras.nerveMap_sectL_prodIso_hom, lift_whiskerLeft,
      Category.id_comp]
    exact congrArg (lift (𝟙 _)) (const_comp _ _))

variable {p} in
/-- **Members.** The comparison is an equivalence. -/
theorem isCategoricalEquivalence_toMember_app [Quasicategory S] [CoCartesianFibration p]
    {Y : SSet.{u}} {a : Y ⟶ X} {q : Y ⟶ nerve FinPointed.{u}} [CoCartesianFibration q] {t : T}
    (sq : IsPullback a q p (lift (𝟙 _) (const (ℓ.app (op ⦋0⦌) (nerveEquiv.symm t)))))
    (n : FinPointed.{u}) : QCat.IsCategoricalEquivalence
      (X := ⟨(monoidFamily.member (familyModel p ℓ) t).obj n, inferInstance⟩)
      (Y := ⟨(strictModel q).obj n, inferInstance⟩)
        (ObjectProperty.homMk ((toMember ℓ sq).app n)) :=
  strictModelAlong.isCategoricalEquivalence_baseChange_app sq _ _ n

/-- The transition functors over degenerate edges are equivalences. -/
theorem isCategoricalEquivalence_transition [Quasicategory S] [CoCartesianFibration p] {t t' : T}
    (f : t ⟶ t') (hf : ((nerve.edgeMk f).map ℓ).edge ∈ S.degenerate 1) :
    QCat.IsCategoricalEquivalence (X := ⟨(familyModel p ℓ).obj (.mk 1, t), inferInstance⟩)
      (Y := ⟨(familyModel p ℓ).obj (.mk 1, t'), inferInstance⟩)
        (ObjectProperty.homMk (monoidFamily.transition (familyModel p ℓ) f)) := by
  refine strictModelAlong.isCategoricalEquivalence_map_of_mem_degenerate _ _ ?_
  obtain ⟨x, hx⟩ : ∃ x, S.σ 0 x = ((nerve.edgeMk f).map ℓ).edge := by
    simpa [SSet.degenerate_eq_iUnion_range_σ] using hf
  have h := edgeMk_map_familyBase_edge ℓ f
  rw [h, ← hx]
  exact SSet.σ_mem_degenerate (nerve FinPointed.{u} ⊗ S) (0 : Fin 1)
    ((FinPointed.mk.{u} 1).vertex, x)

end familyModel

namespace IsTensorFamily

variable {K p} (hp : IsTensorFamily K p) [Quasicategory S]
include hp

theorem isSegalDiagram [CoCartesianFibration p] (t : T) :
    IsSegalDiagram (monoidFamily.member (familyModel p ℓ) t) := by
  obtain ⟨Y, a, q, sq, hq, -⟩ := hp.exists_member (ℓ.app (op ⦋0⦌) (nerveEquiv.symm t))
  have : CoCartesianFibration q := hq.toCoCartesianFibration
  exact IsSegalDiagram.of_natTrans (familyModel.toMember ℓ sq)
    (familyModel.isCategoricalEquivalence_toMember_app ℓ sq)
      (strictModel.isCategoricalEquivalence_segal q hq.isSegal)

/-- **The strict model is a multilinear family.** -/
theorem isMultilinearFamily [CoCartesianFibration p] :
    IsMultilinearFamily K (familyModel p ℓ) where
  isMultilinearMonoid t := by
    obtain ⟨Y, a, q, sq, hq, hK⟩ := hp.exists_member (ℓ.app (op ⦋0⦌) (nerveEquiv.symm t))
    have : CoCartesianFibration q := hq.toCoCartesianFibration
    exact (hK.preservesProductColimits.of_natTrans (familyModel.toMember ℓ sq)
      (familyModel.isCategoricalEquivalence_toMember_app ℓ sq)).isMultilinearMonoid
        (hp.isSegalDiagram ℓ t)
  preservesColimitsOfShapes {t t'} f := by
    let φ := (nerve.prodIso _ _).hom ≫ nerve FinPointed.{u} ◁ ℓ
    let f' : (FinPointed.mk.{u} 1, t) ⟶ (FinPointed.mk 1, t') := 𝟙 _ ×ₘ f
    obtain ⟨F⟩ := CoCartesianFibration.exists_transport p ((nerve.edgeMk f').map φ)
    have h := EquivalentFunctors.iff_exists_edge.2
      (strictModelAlong.exists_isEquivalence_map_eval p φ f' F)
    have he (l) : QCat.IsCategoricalEquivalence
        (X := ⟨(strictModelAlong p φ).obj l, inferInstance⟩) (Y := ⟨fiber p _, inferInstance⟩)
          (ObjectProperty.homMk (strictModelAlong.eval p φ l)) :=
      .of_rlp_monomorphisms (strictModelAlong.rlp_eval p φ l)
    refine .of_comp_right (he _) ((h.preservesColimitsOfShapes_iff K).1
      (((he _).preservesColimitsOfShapes K).comp (hp.preservesColimitsOfShapes _ ?_ F)))
    exact congrArg Prod.fst (familyModel.edgeMk_map_familyBase_edge ℓ f)

end IsTensorFamily

end SSet

end
