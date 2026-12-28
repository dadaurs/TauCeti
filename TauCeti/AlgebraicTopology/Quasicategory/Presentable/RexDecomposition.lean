/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.Recognition
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictFamily

/-!
# Filtered decompositions of colimit cocones

A diagram of cocones of saturated simplicial sets with marked cocones, indexed by a `κ`-directed
preorder, gives a decomposition of its colimit in the sense of the recognition theorem for
`κ`-accessible quasicategories.

## Main definitions

* `SSet.liftDiagram₂`: the strict diagram of cocones in the simplicial category.
* `SSet.IsExactAt`: the objects out of which the mapping spaces commute with the strict
  `κ`-directed colimits.

## Main results

* `SSet.isColimitOfCocones_strictFamily`.

## References

* J. Lurie, *Higher Topos Theory*, §5.4.7.
-/

public section

open CategoryTheory Limits SimplicialCategory SimplicialNerve Simplicial Opposite

universe w u

namespace SSet

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{max w u}}
  [Fact κ.IsRegular] {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {D W : Type w} [Preorder D] [CategoryTheory.IsCardinalFiltered D κ] [SmallCategory W]

omit [Fact κ.IsRegular] [CategoryTheory.IsCardinalFiltered D κ] in
/-- The strict diagram of cocones in the simplicial category given by a diagram of cocones of
saturated simplicial sets with marked cocones. -/
@[expose]
noncomputable def liftDiagram₂
    (G : WithTerminal D ⥤ WithTerminal W ⥤ (saturated e).FullSubcategory) :
    WithTerminal (AsSmall.{max w u + 1} D) ⥤ WithTerminal (AsSmall.{max w u + 1} W) ⥤
      RexSimplicial.{w, max w u} κ :=
  WithTerminal.map AsSmall.down ⋙ G ⋙ (Functor.whiskeringLeft _ _ _).obj
    (WithTerminal.map AsSmall.down) ⋙ (Functor.whiskeringRight _ _ _).obj (saturatedToRex e hκ hK)

variable {P : RexCardinal.{w, max w u} κ _⦋0⦌ → Prop}

private lemma isWeakHomotopyEquivalence_comma_map_congr {L X : SSet.{u}} {f g : join L Δ[0] ⟶ X}
    (h : f = g) (y : X _⦋0⦌)
    (hg : IsWeakHomotopyEquivalence (comma.map (i := g) (b := y) (join.inl _ Δ[0]) rfl)) :
    IsWeakHomotopyEquivalence (comma.map (i := f) (b := y) (join.inl _ Δ[0]) rfl) := by
  subst h
  exact hg

/-- The objects of `RexCardinal κ` out of which the mapping spaces commute with the strict
`κ`-filtered colimits. -/
@[expose]
def IsExactAt (y : RexCardinal.{w, max w u} κ _⦋0⦌) : Prop :=
  ∀ (D : Type w) [Preorder D] [CategoryTheory.IsCardinalFiltered D κ]
    (G : WithTerminal D ⥤ (saturated e).FullSubcategory),
    Nonempty (IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone (WithTerminal.toCocone G))) →
      IsWeakHomotopyEquivalence (comma.map
        (i := nerve.joinWithTerminal (AsSmall.{max w u + 1} D) ≫
          nerveToSimplicialNerve (liftDiagram e hκ hK G)) (b := y) (join.inl _ Δ[0]) rfl)

/-- A diagram of colimit cocones between objects satisfying `P`, whose colimit is computed on the
underlying simplicial sets, is a decomposition of its colimit if the mapping spaces out of the
objects satisfying `P` commute with the strict `κ`-filtered colimits. -/
theorem isColimitOfCocones_strictFamily
    (G : WithTerminal D ⥤ WithTerminal W ⥤ (saturated e).FullSubcategory)
    {Λ : SSet.{max w u + 1}} (ρ : Λ ⟶ nerve (AsSmall.{max w u + 1} W))
    {r : join Λ Δ[0] ⟶ RexCardinal.{w, max w u} κ}
    (hr : ∃ a : Edge ((ihomObj₀Equiv _ _).symm (strictCocone ρ (liftDiagram e hκ hK (G.obj .star))))
      ((ihomObj₀Equiv _ _).symm r), a.IsEquivalence)
    (hG : ∀ d : D, IsColimitCocone (strictCocone ρ (liftDiagram e hκ hK (G.obj (.of d)))))
    (hP : ∀ (d : D) x,
      P ((vertexEquiv _).symm ((saturatedToRex e hκ hK).obj ((G.obj (.of d)).obj x))))
    (hG' : ∀ x, Nonempty (IsColimit (((saturated e).ι ⋙ Comma.snd _ _).mapCocone
      (WithTerminal.toCocone (G.flip.obj x)))))
    (hP' : ∀ y, P y → IsExactAt e hκ hK y) :
    IsColimitOfCocones P (strictFamily ρ (liftDiagram₂ e hκ hK G)) r where
  exists_isEquivalence := by
    rw [← Equiv.symm_apply_apply (ihomObj₀Equiv _ _) ((strictFamily ρ _).app _ _),
      ihomObj₀Equiv_strictFamily_app_inr]
    exact hr
  isColimitCocone k := by
    obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective k
    rw [ihomObj₀Equiv_inl_strictFamily_app]
    exact hG _
  prop k v := by
    obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective k
    rw [ihomObj₀Equiv_inl_strictFamily_app, strictCocone_app_vertex]
    exact hP _ _
  isWeakHomotopyEquivalence v y hy :=
    let x : WithTerminal W := (WithTerminal.map AsSmall.down).obj
      (nerveEquiv ((join.map ρ (𝟙 _) ≫ nerve.joinWithTerminal _).app _ v))
    have h := hP' y hy D (G.flip.obj x) (hG' x)
    isWeakHomotopyEquivalence_comma_map_congr (strictFamily_evalAt ρ _ v) y h

end SSet
