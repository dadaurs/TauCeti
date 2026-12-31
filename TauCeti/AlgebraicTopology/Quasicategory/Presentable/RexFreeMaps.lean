/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexMarkedMaps
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDetection

/-!
# Maps out of a simplicial set, on quasicategories with `κ`-small colimits

For a simplicial set `A`, we consider the simplicial copresheaf `X ↦ Fun(A, X)^≃` on the simplicial
category of small quasicategories with `κ`-small colimits. If `A` is the universe lift of a finite
simplicial set, then it is corepresented by a `κ`-compact object, the free quasicategory with
`κ`-small colimits on `A`.

## Main definitions

* `SSet.freeMaps`: the copresheaf.
* `SSet.freeMaps.value`: the map `A ⟶ X` given by a vertex.

## Main results

* `SSet.exists_isColimitPresentation_isCardinalCompact`

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 2.9.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SimplicialCategory SimplicialNerve
  Simplicial Opposite EnrichedCategory HomotopicalAlgebra SSet.modelCategoryQuillen

universe w u

namespace SSet

open CatInftyΔ QCat

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}

/-- The free quasicategory with `κ`-small colimits on a finite simplicial set is `κ`-compact. -/
theorem exists_isColimitPresentation_isCardinalCompact [Fact κ.IsRegular]
    (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K) (A : SSet.{w}) [A.Finite] :
    ∃ (B : QCat.{max w u}) (hB : IsRexObject.{w, max w u} κ B)
      (k : uliftFunctor.{u}.obj A ⟶ B.obj), IsColimitPresentation K (fun _ _ ↦ False) k ∧
        IsCardinalCompact (C := RexCardinal.{w, max w u} κ)
          ((vertexEquiv _).symm (rexMk B hB)) κ := by
  obtain ⟨T, e, R, η, hR₀, hη, hR'⟩ := exists_rexPresentationData.{w, u} hκ hK
  obtain ⟨-, hc, -⟩ := isCardinalAccessible_rexCardinal_and e hκ hK η hR₀ hη hR'
  let U := ShapeMarked.uliftFunctor.{w, u} e
  let A' := ShapeMarked.unmarked T A
  have := isCardinalPresentable_shape e hκ hK
  have : IsCardinalPresentable A' κ := isCardinalPresentable_unmarked hκ T A
  have h := IsSaturated.isColimitPresentation (B := U.obj (R.obj A')) (hR₀ A').saturated
    (U.map (η.app A')) (hη A')
  have hE (i : ι) : IsEmpty ((U.obj A').Label i) :=
    ⟨fun m ↦ isEmptyElim (ShapeMarked.uliftLabelEquiv e _ i m)⟩
  have hR : (fun i φ ↦ ∃ m : (U.obj A').Label i, (U.obj A').marked m = φ) =
      fun _ _ ↦ False := by
    funext i φ
    exact eq_false fun ⟨m, _⟩ ↦ (hE i).false m
  have h' := (congrArg (fun R ↦ IsColimitPresentation K R (U.map (η.app A')).right) hR).mp h
  let S : (saturated e).FullSubcategory := ⟨R.obj A', (hR₀ A').saturated⟩
  exact ⟨saturatedQCat e S, isRexObject_saturatedQCat hκ hK S, (U.map (η.app A')).right, h', hc A'⟩

variable (hK : IsCardinalShapeFamily κ K)

/-- The simplicial copresheaf `X ↦ Fun(A, X)^≃` on small quasicategories with `κ`-small
colimits. -/
noncomputable abbrev freeMaps (A : SSet.{max w u}) :
    SimplicialCopresheaf (RexSimplicial.{w, max w u} κ) :=
  relationMaps (A := A) K (fun _ _ ↦ False) hK

/-- Restriction of maps along `a : A ⟶ B`. -/
noncomputable abbrev freeMapsRestrict {A B : SSet.{max w u}} (a : A ⟶ B) :
    SimplicialCopresheaf.Hom (freeMaps hK B) (freeMaps hK A) :=
  relationMapsRestrict hK a fun _ _ h ↦ h

/-- The quasicategory underlying an object of `RexSimplicial κ`. -/
abbrev RexSimplicial.toQCat (X : RexSimplicial.{w, max w u} κ) : QCat.{max w u} :=
  CatInftyΔ.toQCat.obj X.obj.obj

/-- The functor underlying a morphism of `RexSimplicial κ`. -/
abbrev RexSimplicial.toQCatMap {X Y : RexSimplicial.{w, max w u} κ} (f : X ⟶ Y) :
    X.toQCat ⟶ Y.toQCat :=
  CatInftyΔ.toQCat.map f.hom.hom

/-- If the edge of `Fun(B, Z)` given by a homotopy restricts to a degenerate edge of `Fun(A, Z)`,
then the components of the homotopy at the vertices from `A` are degenerate. -/
private lemma component_edge_of_pre_eq {A B Z : SSet.{u}} (a : A ⟶ B) {f g : B ⟶ Z}
    (H : Homotopy f g) {x : ((ihom A).obj Z) _⦋0⦌}
    (h : ((pre a).app Z).app _ ((ihomEdgeEquiv _ _).symm H).edge = ((ihom A).obj Z).σ 0 x)
    (v : A _⦋0⦌) :
    (H.component (a.app _ v)).edge = Z.σ 0 ((ihomObj₀Equiv _ _ x).app _ v) := by
  rw [H.component_eq_ofEq_map_evalAt]
  refine (Edge.ofEq_edge _ _ _).trans ((Edge.map_edge _ _).trans ?_)
  rw [← pre_app_comp_evalAt]
  refine (congrArg ((evalAt v Z).app _) h).trans ?_
  refine (NatTrans.naturality_apply (evalAt v Z) _ _).trans (congrArg _ ?_)
  refine .trans ?_ (evalAt_app_ihomObj₀Equiv_symm v (ihomObj₀Equiv _ _ x))
  exact congrArg ((evalAt v Z).app _) ((ihomObj₀Equiv _ _).symm_apply_apply _).symm

namespace freeMaps

variable {hK} {A B : SSet.{max w u}} {X Y : RexSimplicial.{w, max w u} κ}

/-- The map given by a vertex of `Fun(A, X)^≃`. -/
noncomputable def value (p : ((freeMaps hK A).obj X) _⦋0⦌) : A ⟶ X.toQCat.obj :=
  ihomObj₀Equiv _ _ ((relationMapsι hK (Y := X.toQCat) X.property).app _ p)

lemma value_def (p : ((freeMaps hK A).obj X) _⦋0⦌) : value p =
    ihomObj₀Equiv _ _ ((relationMapsι hK (Y := X.toQCat) X.property).app _ p) :=
  (rfl)

lemma value_injective : Function.Injective
    (value : ((freeMaps hK A).obj X) _⦋0⦌ → (A ⟶ X.toQCat.obj)) := fun _ _ h ↦
  Subtype.ext ((ihomObj₀Equiv _ _).injective h)

lemma value_surjective (f : A ⟶ X.toQCat.obj) :
    ∃ p : ((freeMaps hK A).obj X) _⦋0⦌, value p = f := by
  let x : ((ihom A).obj X.toQCat.obj) _⦋0⦌ := (ihomObj₀Equiv _ _).symm f
  let l := Subcomplex.lift (yonedaEquiv.symm x)
    ((range_le_relationSubcomplex_iff (K := K) (R := fun _ _ ↦ False) _).2
      ⟨fun _ _ _ h ↦ h.elim, fun y ↦ by
        obtain rfl : y = (Δ[0] : SSet.{max w u}).σ 0 (yonedaEquiv (𝟙 _)) :=
          yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id x)
        refine .trans ?_ (NatTrans.naturality_apply (yonedaEquiv.symm x) _ _).symm
        refine congrArg (((ihom A).obj X.toQCat.obj).σ 0) ?_
        refine .trans ?_ (yonedaEquiv_comp (𝟙 _) (yonedaEquiv.symm x))
        rw [Category.id_comp, Equiv.apply_symm_apply]⟩)
  refine ⟨yonedaEquiv l, ?_⟩
  have h : l ≫ (relationSubcomplex K (fun _ _ ↦ False) X.toQCat.obj).ι = yonedaEquiv.symm x :=
    Subcomplex.lift_ι _ _
  refine (Equiv.eq_symm_apply _).1 ?_
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  exact (congrArg yonedaEquiv h).trans (yonedaEquiv.apply_symm_apply x)

lemma value_map (f : X ⟶ Y) (p : ((freeMaps hK A).obj X) _⦋0⦌) :
    value (hK := hK) (((freeMaps hK A).toFunctor.map f).app _ p) =
      value p ≫ (RexSimplicial.toQCatMap f).hom := by
  have h := toFunctor_relationMaps_map_ι (R := fun _ (_ : _ ⟶ A) ↦ False) hK X.property Y.property
    (RexSimplicial.toQCatMap f) f.hom.property
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) p
  refine (congrArg (ihomObj₀Equiv _ _) h').trans ?_
  exact ihomObj₀Equiv_ihom_map_app _ _ _

lemma value_restrict (a : A ⟶ B) (p : ((freeMaps hK B).obj X) _⦋0⦌) :
    value (hK := hK) (((freeMapsRestrict hK a).app X).app _ p) = a ≫ value p := by
  have h := relationMapsRestrict_app_ι (R := fun _ _ ↦ False) (R' := fun _ _ ↦ False) hK a
    (fun _ _ h ↦ h) X.property
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) p
  exact (congrArg (ihomObj₀Equiv _ _) h').trans (ihomObj₀Equiv_pre_app_app a _)

/-- An edge of `Fun(A, X)^≃` is a homotopy. -/
lemma exists_homotopy {p q : ((freeMaps hK A).obj X) _⦋0⦌} (e : Edge p q) :
    ∃ H : Homotopy (value p) (value q), ((ihomEdgeEquiv _ _).symm H).edge =
      (relationMapsι hK (Y := X.toQCat) X.property).app _ e.edge :=
  ⟨ihomEdgeEquiv _ _ ((e.map (relationMapsι hK (Y := X.toQCat) X.property)).ofEq
    ((ihomObj₀Equiv _ _).symm_apply_apply _).symm ((ihomObj₀Equiv _ _).symm_apply_apply _).symm), by
      rw [Equiv.symm_apply_apply]
      exact (Edge.ofEq_edge _ _ _).trans (Edge.map_edge _ _)⟩

/-- If the restriction of an edge of `Fun(B, X)^≃` along `a : A ⟶ B` is degenerate, then so are the
components of the homotopy at the vertices from `A`. -/
lemma component_edge_of_restrict_eq {a : A ⟶ B} {p p' : ((freeMaps hK B).obj X) _⦋0⦌}
    {e : Edge p p'} {H : Homotopy (value p) (value p')}
    (hH : ((ihomEdgeEquiv _ _).symm H).edge =
      (relationMapsι hK (Y := X.toQCat) X.property).app _ e.edge)
    {q : ((freeMaps hK A).obj X) _⦋0⦌}
    (h : ((freeMapsRestrict hK a).app X).app _ e.edge = ((freeMaps hK A).obj X).σ 0 q)
    (v : A _⦋0⦌) :
    (H.component (a.app _ v)).edge = X.toQCat.obj.σ 0 ((value q).app _ v) := by
  refine component_edge_of_pre_eq a H (x := (relationMapsι hK (Y := X.toQCat) X.property).app _ q)
    ?_ v
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (relationMapsRestrict_app_ι
    (R := fun _ _ ↦ False) (R' := fun _ _ ↦ False) hK a (fun _ _ h ↦ h) X.property) (op ⦋1⦌)) e.edge
  refine (congrArg _ hH).trans (h₂.symm.trans ?_)
  refine (congrArg ((relationMapsι hK (Y := X.toQCat) X.property).app _) h).trans ?_
  exact NatTrans.naturality_apply (relationMapsι hK (Y := X.toQCat) X.property) _ _

end freeMaps

end SSet

end
