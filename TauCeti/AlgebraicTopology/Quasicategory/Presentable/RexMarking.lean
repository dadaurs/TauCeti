/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSaturatedModel
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeIso
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Saturation
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.SimplicialNerve
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ULift

/-!
# The colimit cocones as marked maps on `Rex_κ`

Each object of the simplicial category `SSet.RexSimplicial κ` of quasicategories with `κ`-small
colimits is a simplicial set whose colimit cocones of the shapes `K i` can be marked. We show that
this is a marking in the sense of `SSet.Marking`, and we compare it with the marked cocones of
saturated simplicial sets.

## Main definitions

* `SSet.rexMarking`: the marking by colimit cocones.
* `SSet.toRexMarking`: the natural morphism from a saturated simplicial set with marked cocones to
  the same simplicial set with all its colimit cocones marked.

## Main results

* `SSet.edgesMarked_rexMarking`: the mapping spaces of `RexSimplicial κ` act by marked edges, if one
  of the shapes is a point.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite MorphismProperty

universe w

namespace SSet

open CatInftyΔ QCat

section Edge

variable {K X : SSet.{w}} [Quasicategory X]

private lemma stdSimplex_iso_hom_eq {Y : SSet.{w}} {n : ℕ} (a b : Y ≅ Δ[n]) : a.hom = b.hom := by
  let c : (Δ[n] : SSet.{w}) ⟶ Δ[n] := a.inv ≫ b.hom
  have hc : c = 𝟙 _ := by
    obtain ⟨f, hf⟩ := stdSimplex.{w}.map_surjective c
    have : IsIso (stdSimplex.{w}.map f) := hf ▸ inferInstance
    have := isIso_of_reflects_iso f stdSimplex.{w}
    rw [← hf, SimplexCategory.eq_id_of_isIso f, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm.trans ((congrArg (a.hom ≫ ·) hc.symm).trans
    (a.hom_inv_id_assoc _))

/-- A cocone over a point is a colimit cocone if and only if its edge is an equivalence. -/
theorem isColimitCocone_iff_isEquivalence (k : K ≅ Δ[0]) (a : join K Δ[0] ≅ Δ[1])
    (φ : Δ[1] ⟶ X) :
    IsColimitCocone (a.hom ≫ φ) ↔ (Edge.mk' (yonedaEquiv φ)).IsEquivalence := by
  rw [stdSimplex_iso_hom_eq a (asIso (join.map k.hom (𝟙 Δ[0])) ≪≫ join.stdSimplexIso 0 0)]
  refine (congrArg IsColimitCocone (Category.assoc _ _ _)).to_iff.trans
    ((isColimitCocone_map_comp_iff _ _).trans ((isColimitCocone_iff_of_eq rfl).trans
      ((coslice.isColimit_iff_isEquivalence_edge _ (stdSimplex.obj₀Equiv.symm 0)).trans
        (Edge.isEquivalence_iff_of_edge_eq ?_))))
  rw [coslice.edge_edge, Equiv.apply_symm_apply, stdSimplex.isTerminalObj₀.hom_ext (const _) (𝟙 _),
    join.map_id, Category.id_comp, Iso.inv_hom_id_assoc, Edge.mk'_edge]

private lemma evalAt_app_eq_sHomEval {X Y : SSet.{w}} (x : X _⦋0⦌) (H : ((ihom X).obj Y) _⦋1⦌) :
    (evalAt x Y).app _ H = sHomEval H (X.σ 0 x) := by
  rw [σ_zero_eq_yonedaEquiv_const, evalAt_eq]
  rfl

end Edge

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{w}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i))

/-- The models of the cones on the shapes, in the same universe. -/
@[expose]
noncomputable def selfModel (i : ι) : join (K i) Δ[0] ≅ T i :=
  e i ≪≫ uliftFunctorTrivial.{w, w}.app (T i)

lemma selfModel_hom_comp {i : ι} {X : SSet.{w}} (φ : T i ⟶ X) :
    (selfModel e i).hom ≫ φ ≫ uliftFunctorTrivial.{w, w}.inv.app X =
      (e i).hom ≫ uliftFunctor.{w}.map φ := by
  refine (Category.assoc _ _ _).trans (congrArg ((e i).hom ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) (uliftFunctorTrivial.{w, w}.inv.naturality φ)).trans ?_
  exact Iso.hom_inv_id_app_assoc uliftFunctorTrivial.{w, w} _ _

variable (hK : IsCardinalShapeFamily κ K)

/-- The map of simplicial sets underlying the morphism of `RexSimplicial κ` given by a functor. -/
lemma underlyingFunctor_map_rexHom {X Y : QCat.{w}} (hX : IsRexObject.{w, w} κ X)
    (hY : IsRexObject.{w, w} κ Y) (F : X ⟶ Y) (hF : PreservesCardinalSmallColimits F.hom κ) :
    (underlyingFunctor (toSSet (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ))).map
      (rexHom hX hY F hF) = F.hom :=
  (eHomEquiv SSet).injective ((eHomEquiv_underlyingFunctor_map _ _).trans
    (eHomEquiv_homMk_toSSet_map (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ) hX hY
      F hF))

lemma preservesCardinalSmallColimits_underlyingFunctor_map {Y Y' : RexSimplicial.{w, w} κ}
    (f : Y ⟶ Y') : PreservesCardinalSmallColimits ((underlyingFunctor
      (toSSet (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ))).map f) κ := by
  obtain ⟨F, hF, rfl⟩ : ∃ F hF, rexHom (X := toQCat.obj Y.obj.obj) (Y := toQCat.obj Y'.obj.obj)
    Y.property Y'.property F hF = f := ⟨toQCat.map f.hom.hom, f.hom.property, rfl⟩
  exact (congrArg (fun g ↦ PreservesCardinalSmallColimits g κ)
    (underlyingFunctor_map_rexHom _ _ F hF)).mpr hF

/-- The marking of the quasicategories with `κ`-small colimits by the colimit cocones. -/
@[expose]
noncomputable def rexMarking :
    Marking (toSSet (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ)) T where
  IsMarked {i _} φ := IsColimitCocone ((selfModel e i).hom ≫ φ)
  isMarked_comp {i Y Y' φ} hφ f := by
    have h := (hK.preservesColimitsOfShapes_iff _).2
      (preservesCardinalSmallColimits_underlyingFunctor_map f) i _ hφ
    exact (congrArg IsColimitCocone (Category.assoc _ _ _)).mp h

/-- If one of the shapes is a point, then the mapping spaces of `RexSimplicial κ` act by marked
edges. -/
theorem edgesMarked_rexMarking {i₀ : ι} (k : K i₀ ≅ Δ[0]) (e₀ : T i₀ ≅ Δ[1]) :
    (rexMarking e hK).EdgesMarked e₀ := by
  intro X Y h x
  let U := toSSet (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ)
  have : Quasicategory (U.obj X) := (toQCat.obj X.obj.obj).property
  have : Quasicategory (U.obj Y) := (toQCat.obj Y.obj.obj).property
  have hh : (Edge.mk' ((U.map X Y).app _ h)).IsEquivalence :=
    isEquivalence_toSSet_map_app (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ)
      (X := toQCat.obj X.obj.obj) (Y := toQCat.obj Y.obj.obj) X.property Y.property h
  refine (congrArg IsColimitCocone (Category.assoc _ _ _)).mp
    ((isColimitCocone_iff_isEquivalence k (selfModel e i₀ ≪≫ e₀) _).2 ?_)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hh.map (evalAt x (U.obj Y)))
  refine .trans ?_ (Equiv.apply_symm_apply _ _).symm
  exact evalAt_app_eq_sHomEval x (Y := U.obj Y) ((U.map X Y).app _ h)

/-- The constant maps out of the interval are marked. -/
lemma isColimitCocone_selfModel_const {X : SSet.{w}} [Quasicategory X] {i₀ : ι}
    (k : K i₀ ≅ Δ[0]) (e₀ : T i₀ ≅ Δ[1]) (x : X _⦋0⦌) :
    IsColimitCocone ((selfModel e i₀).hom ≫ (const x : T i₀ ⟶ X)) := by
  have h := (isColimitCocone_iff_isEquivalence k (selfModel e i₀ ≪≫ e₀) (const x : _ ⟶ X)).2
    ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x) (e' := Edge.mk' _)
      ((Edge.id_edge x).trans (σ_zero_eq_yonedaEquiv_const x))).1 (Edge.isEquivalence_id x))
  refine (congrArg IsColimitCocone ?_).mp h
  rw [comp_const, comp_const]

variable (hκ : Cardinal.aleph0 < κ)

/-- The morphism from a saturated simplicial set with marked cocones to the same simplicial set with
all its colimit cocones marked. -/
@[expose]
noncomputable def toRexMarking :
    (saturated e).ι ⟶ saturatedToRex e hκ hK ⋙ (rexMarking e hK).functor where
  app M := ShapeMarked.homMk (uliftFunctorTrivial.{w, w}.inv.app M.obj.right)
    (fun i m ↦ ⟨M.obj.marked m ≫ uliftFunctorTrivial.{w, w}.inv.app M.obj.right,
      (congrArg IsColimitCocone (selfModel_hom_comp e (M.obj.marked m))).mpr
        (M.property.isColimitCocone (i := i) ⟨m⟩)⟩) fun _ _ ↦ rfl
  naturality M N f := by
    have h : uliftFunctorTrivial.{w, w}.inv.app M.obj.right ≫ (underlyingFunctor
        (toSSet (IsRexObject.{w, w} κ) (preservesCardinalSmallColimits κ))).map
          ((saturatedToRex e hκ hK).map f) =
        f.hom.right ≫ uliftFunctorTrivial.{w, w}.inv.app N.obj.right :=
      (congrArg (_ ≫ ·) (underlyingFunctor_map_rexHom _ _ _ _)).trans
        (uliftFunctorTrivial.{w, w}.inv.naturality f.hom.right).symm
    refine ShapeMarked.hom_ext h.symm fun i m ↦ Subtype.ext ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (M.obj.marked m ≫ ·) h).symm
    exact (congrArg (· ≫ uliftFunctorTrivial.{w, w}.inv.app N.obj.right)
      (ShapeMarked.marked_comp f.hom m).symm).trans (Category.assoc _ _ _)

instance (M : (saturated e).FullSubcategory) : IsIso ((toRexMarking e hK hκ).app M).right :=
  inferInstanceAs (IsIso (uliftFunctorTrivial.{w, w}.inv.app M.obj.right))

/-- The two cones in the closure cell. -/
@[expose]
noncomputable def closureCone (i : ι) (b : Bool) : T i ⟶ join (K i) isoCell :=
  (selfModel e i).inv ≫ isoCellCone (K i) b

/-- The source of the closure cell: a family of cones parametrized by an isomorphism, one of which
is marked. -/
@[expose]
noncomputable def closureSrc (i : ι) : ShapeMarked T :=
  ShapeMarked.addMark (A := .unmarked T (join (K i) isoCell)) (closureCone e i false)

/-- The closure cell, which marks the other cone. A functor that inverts it treats the marked maps
as if they were closed under equivalence. -/
@[expose]
noncomputable def closureCell (i : ι) :
    closureSrc e i ⟶ ShapeMarked.addMark (A := closureSrc e i) (closureCone e i true) :=
  ShapeMarked.addMarkι (A := closureSrc e i) (closureCone e i true)

variable {D : SSet.{w + 1}} [Quasicategory D] {Φ : nerve (ShapeMarked T) ⟶ D}

/-- A functor that preserves cell attachments and that inverts the ends of the cylinders, the
marking of the degenerate edge of a point and the closure cells does not distinguish a saturated
simplicial set from the same simplicial set with all colimit cocones marked. -/
theorem nerveInverted_toRexMarking {i₀ : ι} (k : K i₀ ≅ Δ[0]) (e₀ : T i₀ ≅ Δ[1])
    (hΦ : ShapeMarked.PreservesCellAttachments Φ)
    (hc : ∀ A v, nerveInverted Φ (ShapeMarked.cylinderι e₀ A v))
    (hp : nerveInverted Φ (ShapeMarked.addMarkι (ShapeMarked.pointMark T i₀)))
    (hcl : ∀ i, nerveInverted Φ (closureCell e i)) (M : (saturated e).FullSubcategory) :
    nerveInverted Φ ((toRexMarking e hK hκ).app M) := by
  have hM : Quasicategory (uliftFunctor.{w}.obj M.obj.right) := M.property.quasicategory
  refine hΦ.nerveInverted_of_isIso_right e₀ hc hp _ (fun x ↦
    ⟨⟨const x, isColimitCocone_selfModel_const (X := uliftFunctor.{w}.obj M.obj.right) e k e₀ x⟩,
      rfl⟩) fun i m ↦ ?_
  let u := uliftFunctorTrivial.{w, w}.app M.obj.right
  obtain ⟨φ, hφ⟩ := m
  let φ' : join (K i) Δ[0] ⟶ uliftFunctor.{w}.obj M.obj.right := (selfModel e i).hom ≫ φ
  have hφ' : IsColimitCocone φ' := hφ
  obtain ⟨⟨m⟩, hm⟩ := M.property.exists_marked (i := i) (join.inl _ _ ≫ φ')
  let ψ : join (K i) Δ[0] ⟶ uliftFunctor.{w}.obj M.obj.right :=
    (e i).hom ≫ uliftFunctor.{w}.map (M.obj.marked m)
  have hψ : IsColimitCocone ψ := M.property.isColimitCocone (i := i) ⟨m⟩
  obtain ⟨G, hG₀, hG₁⟩ := exists_isoCellCone_comp_eq hψ hφ' hm
  have hG₀' : closureCone e i false ≫ G ≫ u.hom = M.obj.marked m := by
    have h : ψ ≫ u.hom = (selfModel e i).hom ≫ M.obj.marked m := by
      rw [← cancel_mono u.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc]
      exact (selfModel_hom_comp e (M.obj.marked m)).symm
    rw [closureCone, Category.assoc, reassoc_of% hG₀, h, Iso.inv_hom_id_assoc]
  let g : closureSrc e i ⟶ M.obj := ShapeMarked.addMarkDesc
    (ShapeMarked.unmarkedDesc (A := M.obj) (G ≫ u.hom)) m hG₀'
  refine ⟨closureSrc e i, closureCone e i true, g, ?_, hcl i⟩
  have h : closureCone e i true ≫ (G ≫ u.hom) ≫ u.inv = φ := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, closureCone, Category.assoc, hG₁]
    exact Iso.inv_hom_id_assoc _ _
  exact h

end SSet
