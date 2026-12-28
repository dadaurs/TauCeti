/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterUnion
import TauCeti.AlgebraicTopology.SimplicialSet.CosimplicialExtension
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.InnerAnodyne

/-!
# Coherent extension over compactification bisimplices with parameters

For an additional simplicial direction the relative latching object now pairs
each coface of the interval poset with the corresponding coface of the standard
simplex. To extend diagrams across this union, use the relative pairing of
interval chains for arbitrary subfamilies of cofaces and vary the family over
the parameter simplex. A retraction onto the combined support gives agreement
on intersections.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorems 4.27 and 5.4.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SSet

universe u

namespace TauCeti.compactificationBisimplex

/-- The ordinary diagonals of the compactification bisimplices. -/
@[expose]
public def diagonal : SimplexCategory ⥤ SSet.{u} where
  obj n := bisimplex.op ⋙ yoneda.obj (compactificationBisimplex.obj n)
  map f := Functor.whiskerLeft bisimplex.op (yoneda.map (compactificationBisimplex.map f))
  map_id n := by simp
  map_comp _ _ := by simp

/-- The cosimplicial comparison from ordinary to restricted diagonals for the
compactification bisimplices. -/
@[expose]
public def diagonalInclusion :
    diagonal.{u} ⟶ compactificationBisimplex ⋙ restrictedDiagonalFunctor where
  app n := restrictedDiagonalMap (compactificationBisimplex.obj n)
  naturality _ _ _ := (restrictedDiagonalMap_naturality _ _).symm

/-- Restrict diagrams on the interval posets to the ordinary diagonals. -/
public def diagramRestriction (Q : SSet.{u}) :
    (compactificationBisimplex ⋙ restrictedDiagonalFunctor).op ⋙ yoneda.obj Q ⟶
      diagonal.op ⋙ yoneda.obj Q :=
  Functor.whiskerRight (NatTrans.op diagonalInclusion) (yoneda.obj Q)

public lemma diagramRestriction_app_apply (Q : SSet.{u}) {n : SimplexCategoryᵒᵖ}
    (φ : restrictedDiagonal (compactificationBisimplex.obj n.unop) ⟶ Q) :
    (diagramRestriction Q).app n φ =
      restrictedDiagonalMap (compactificationBisimplex.obj n.unop) ≫ φ :=
  (rfl)

/-- Restricting diagrams on the interval posets to the ordinary diagonals gives a trivial
fibration for every quasicategory of values. -/
public theorem rlp_monomorphisms_diagramRestriction (Q : SSet.{u}) [Q.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (diagramRestriction Q) := by
  unfold diagramRestriction
  refine rlp_monomorphisms_whiskerRight_op_of_innerAnodyne _ ?_ ?_ ?_ ?_ Q
  · exact strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_restrictedDiagonalMap 0)
  · exact fun n ↦ (strongInnerAnodyneExtensions_restrictedDiagonalMap (n + 1)).mono
  · exact fun n ↦ strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_relative_restrictedDiagonalMap n id)
  · exact fun _ _ x ↦ exists_common_retraction x

private abbrev intervals := compactificationBisimplex.{u} ⋙ restrictedDiagonalFunctor

private lemma relative_extension (n : ℕ) :
    innerAnodyneExtensions
      (Subcomplex.range ((diagonalInclusion.{u} ▷ SSet.stdSimplex).app ⦋n + 1⦌) ⊔
        ⨆ i : Fin (n + 2), Subcomplex.range
          ((intervals ⊗ SSet.stdSimplex).map (SimplexCategory.δ i))).ι := by
  let A := Subcomplex.range (diagonalInclusion.{u}.app ⦋n + 1⦌)
  let D (i : Fin (n + 2)) := Subcomplex.range (intervals.{u}.map (SimplexCategory.δ i))
  let E (i : Fin (n + 2)) := Subcomplex.range (SSet.stdSimplex.{u}.map (SimplexCategory.δ i))
  have h (s : Finset (Fin (n + 2))) : innerAnodyneExtensions (A ⊔ ⨆ i ∈ s, D i).ι := by
    rw [iSup_subtype']
    exact strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_relative_restrictedDiagonalMap n (fun i : s => i.val))
  have e : A.unionProd (⊥ : (Δ[n + 1] : SSet.{u}).Subcomplex) =
      Subcomplex.range ((diagonalInclusion.{u} ▷ SSet.stdSimplex).app ⦋n + 1⦌) := by
    change _ = Subcomplex.range (diagonalInclusion.app ⦋n + 1⦌ ▷ Δ[n + 1])
    rw [← tensorHom_id, Subcomplex.range_tensorHom, Subcomplex.range_eq_top (𝟙 _)]
    ext m x
    exact or_iff_right (fun h => h.2)
  have e' : (⨆ i, (D i).prod (E i)) = ⨆ i : Fin (n + 2), Subcomplex.range
      ((intervals.{u} ⊗ SSet.stdSimplex).map (SimplexCategory.δ i)) :=
    iSup_congr fun i => (Subcomplex.range_tensorHom
      (intervals.map (SimplexCategory.δ i)) (SSet.stdSimplex.map (SimplexCategory.δ i))).symm
  rw [← e, ← e']
  exact innerAnodyneExtensions_parameterUnion A D h E _

private lemma joint_retraction {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (z : ((intervals.{u} ⊗ SSet.stdSimplex).obj ⦋n⦌).obj m) :
    ∃ r : ⦋n⦌ ⟶ ⦋n⦌,
      ((intervals ⊗ SSet.stdSimplex).map r).app m z = z ∧ ∀ f : ⦋n⦌ ⟶ ⦋n⦌,
        ((intervals ⊗ SSet.stdSimplex).map f).app m z = z → r ≫ f = r := by
  obtain ⟨x, y⟩ := z
  let t := stdSimplex.objEquiv y
  obtain ⟨p, hp, hp'⟩ := exists_common_retraction x
  let S := Set.range p.toOrderHom ∪ Set.range t.toOrderHom
  obtain ⟨r, hr, hr'⟩ := exists_retraction S ⟨_, Or.inl ⟨0, rfl⟩⟩
  have pr : p ≫ r = p := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    exact hr _ (Or.inl ⟨j, rfl⟩)
  have tr : t ≫ r = t := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    exact hr _ (Or.inr ⟨j, rfl⟩)
  refine ⟨r, Prod.ext ?_ (stdSimplex.objEquiv.injective tr), ?_⟩
  · change (intervals.map r).app m x = x
    change (intervals.map p).app m x = x at hp
    rw [← hp, ← types_comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, pr]
  · intro f hf
    have pf := hp' f (congrArg Prod.fst hf)
    have tf : t ≫ f = t := congrArg stdSimplex.objEquiv (congrArg Prod.snd hf)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    change f.toOrderHom (r.toOrderHom j) = r.toOrderHom j
    obtain (⟨i, hi⟩ | ⟨i, hi⟩) := hr' j
    · rw [← hi]
      exact congrArg (fun g => g.toOrderHom i) pf
    · rw [← hi]
      exact congrArg (fun g => g.toOrderHom i) tf

/-- Restrict diagrams on interval chains times the parameter simplex along
the ordinary diagonal in the first factor. -/
@[expose]
public def parameterRestriction (Q : SSet.{u}) :
    ((compactificationBisimplex ⋙ restrictedDiagonalFunctor) ⊗ SSet.stdSimplex).op ⋙
      yoneda.obj Q ⟶ (diagonal ⊗ SSet.stdSimplex).op ⋙ yoneda.obj Q :=
  Functor.whiskerRight (NatTrans.op (diagonalInclusion ▷ SSet.stdSimplex)) (yoneda.obj Q)

/-- Restriction is a trivial fibration even with a varying parameter simplex. -/
public theorem rlp_monomorphisms_parameterRestriction (Q : SSet.{u}) [Q.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (parameterRestriction Q) := by
  unfold parameterRestriction
  refine rlp_monomorphisms_whiskerRight_op_of_innerAnodyne _ ?_ ?_ relative_extension
    (fun _ _ z => joint_retraction z) Q
  · exact (strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_restrictedDiagonalMap 0)).whiskerRight _
  · intro n
    have h := (strongInnerAnodyneExtensions_restrictedDiagonalMap.{u} (n + 1)).mono
    rw [NatTrans.mono_iff_mono_app]
    intro m
    refine (mono_iff_injective _).2 fun _ _ e => Prod.ext
      (((mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h m)) (congrArg Prod.fst e))
      ?_
    have es := congrArg Prod.snd e
    exact es

end TauCeti.compactificationBisimplex
