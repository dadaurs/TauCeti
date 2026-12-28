/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexDecomposition
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.SaturatedReplacement

/-!
# Functorial strict colimit cocones

Consider a family of small diagrams of saturated simplicial sets with marked cocones which depends
functorially on a parameter. A functorial saturated replacement of their colimits gives a family of
cocones, which depends functorially on the parameter and is compatible with the filtered colimits
which are preserved by the diagrams.

## Main definitions

* `SSet.cellularDiagram`: the family of cocones.

## Main results

* `SSet.isColimitOfCocones_cellularDiagram`: its decomposition along a `κ`-filtered colimit in
  the parameter.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite

universe w u

namespace SSet

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  {R : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ R) (hR : ∀ A, HasColimitExtensions e (R.obj A))
  {W : Type w} [SmallCategory W] {𝓓 : Type*} [Category* 𝓓]
  (V : W ⥤ 𝓓 ⥤ ShapeMarked T) (hV : ∀ x d, HasColimitExtensions e ((V.obj x).obj d))

/-- The cocone on a family of diagrams given by a replacement of the colimits. -/
@[expose]
noncomputable def replacementCocone : Cocone V where
  pt := colimit V ⋙ R
  ι := (colimit.cocone V).ι ≫ (Functor.const _).map (Functor.whiskerLeft (colimit V) η)

include hR hV in
lemma hasColimitExtensions_ofCocone (x : WithTerminal W) (d : 𝓓) :
    HasColimitExtensions e (((WithTerminal.ofCocone (replacementCocone η V)).obj x).obj d) :=
  match x with
  | .of x => hV x d
  | .star => hR _

/-- The functorial family of cocones of saturated objects, whose cone points are the replacements
of the colimits. -/
@[expose]
noncomputable def cellularDiagram : 𝓓 ⥤ WithTerminal W ⥤ (saturated e).FullSubcategory where
  obj d := (saturated e).lift ((WithTerminal.ofCocone (replacementCocone η V)).flip.obj d)
    fun x ↦ (hasColimitExtensions_ofCocone e η hR V hV x d).saturated
  map f :=
    { app x := ObjectProperty.homMk
        (((WithTerminal.ofCocone (replacementCocone η V)).flip.map f).app x)
      naturality _ _ g := by
        ext : 1
        exact ((WithTerminal.ofCocone (replacementCocone η V)).flip.map f).naturality g }
  map_id d := by
    ext x : 3
    exact ((WithTerminal.ofCocone (replacementCocone η V)).obj x).map_id d
  map_comp f g := by
    ext x : 3
    exact ((WithTerminal.ofCocone (replacementCocone η V)).obj x).map_comp f g

/-- The colimit cocone of the diagram at a parameter. -/
@[expose]
noncomputable def colimitCoconeAt (d : 𝓓) :
    Cocone ((WithTerminal.incl ⋙ (cellularDiagram e η hR V hV).obj d) ⋙ (saturated e).ι) where
  pt := (colimit V).obj d
  ι :=
    { app x := (colimit.ι V x).app d
      naturality _ _ f := (((CategoryTheory.evaluation _ _).obj d).mapCocone
        (colimit.cocone V)).ι.naturality f }

/-- The colimit cocone at a parameter is a colimit cocone. -/
noncomputable def isColimitColimitCoconeAt (d : 𝓓) :
    IsColimit (colimitCoconeAt e η hR V hV d) :=
  isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj d) (colimit.isColimit V)

lemma cellularDiagram_map_homFrom (d : 𝓓) (x : W) :
    (((cellularDiagram e η hR V hV).obj d).map (WithTerminal.homFrom x)).hom =
      (colimitCoconeAt e η hR V hV d).ι.app x ≫ η.app ((colimit V).obj d) :=
  rfl

variable {D : Type w} [SmallCategory D] {Φ : D ⥤ 𝓓} {c : Cocone Φ} (hc : IsColimit c)
  [PreservesColimitsOfShape D R] [∀ x, PreservesColimit Φ (V.obj x)]

include hc in
/-- The underlying diagrams of simplicial sets of the family of cocones preserve the colimits of
the parameter. -/
lemma nonempty_isColimit_cellularDiagram (x : WithTerminal W) :
    Nonempty (IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone (WithTerminal.toCocone
      ((WithTerminal.ofCocone c ⋙ cellularDiagram e η hR V hV).flip.obj x)))) := by
  have : PreservesColimit Φ (colimit V) :=
    (ObjectProperty.preservesColimit Φ).prop_colimit _ fun _ ↦ inferInstance
  have : PreservesColimit Φ ((WithTerminal.ofCocone (replacementCocone η V)).obj x) :=
    match x with
    | .of x => inferInstanceAs (PreservesColimit Φ (V.obj x))
    | .star => inferInstanceAs (PreservesColimit Φ (colimit V ⋙ R))
  exact ⟨isColimitOfPreserves
    ((WithTerminal.ofCocone (replacementCocone η V)).obj x ⋙ Comma.snd _ _) hc⟩

/-- **Decomposition of functorial strict cocones.** Along a `κ`-directed colimit in the parameter
which is preserved by the diagrams, the functorial cocones give a decomposition of the cocone at
the colimit. -/
theorem isColimitOfCocones_cellularDiagram [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    (hK : IsCardinalShapeFamily κ K) {D : Type w} [Preorder D] {Φ : D ⥤ 𝓓} {c : Cocone Φ}
    (hc : IsColimit c) [PreservesColimitsOfShape D R] [∀ x, PreservesColimit Φ (V.obj x)]
    [CategoryTheory.IsCardinalFiltered D κ]
    {P : RexCardinal.{w, max w u} κ _⦋0⦌ → Prop} (hP' : ∀ y, P y → IsExactAt e hκ hK y)
    {Λ : SSet.{max w u + 1}} (ρ : Λ ⟶ nerve (AsSmall.{max w u + 1} W))
    {r : join Λ Δ[0] ⟶ RexCardinal.{w, max w u} κ}
    (hr : ∃ a : Edge ((ihomObj₀Equiv _ _).symm
        (strictCocone ρ (liftDiagram e hκ hK ((cellularDiagram e η hR V hV).obj c.pt))))
      ((ihomObj₀Equiv _ _).symm r), a.IsEquivalence)
    (hd : ∀ d : D, IsColimitCocone
      (strictCocone ρ (liftDiagram e hκ hK ((cellularDiagram e η hR V hV).obj (Φ.obj d)))))
    (hP : ∀ (d : D) x, P ((vertexEquiv _).symm ((saturatedToRex e hκ hK).obj
      (((cellularDiagram e η hR V hV).obj (Φ.obj d)).obj x)))) :
    IsColimitOfCocones P (strictFamily ρ (liftDiagram₂ e hκ hK
      (WithTerminal.ofCocone c ⋙ cellularDiagram e η hR V hV))) r :=
  isColimitOfCocones_strictFamily e hκ hK _ ρ hr hd hP
    (nonempty_isColimit_cellularDiagram e η hR V hV hc) hP'

end SSet
