/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.BoxShape
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.BoxExtension
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MappingSpace.Evaluation

/-!
# The marked extension problem for simultaneous boxes

The inclusion of the boxes, thickened by the boundary of a diagram variable,
is cosimplicial. Its marked restriction is an objectwise trivial fibration.
The diagonal evaluation maps define the lower square of Liu–Zheng (5.13).

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35 and Theorem 5.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MorphismProperty Simplicial SSet

universe u

namespace TauCeti.MarkedSSet.Box

open mapSharp

variable {B : SSet.{u}} (A : B.Subcomplex)

/-- The ambient product with the parameter square marked sharp. -/
def ambient (B : SSet.{u}) : SimplexCategory ⥤ MarkedSSet.{u} where
  obj n := sharp.obj (params.obj n) ⊗ flat.obj (B ⊗ shapes.obj n)
  map d := sharp.map (params.map d) ⊗ₘ flat.map (B ◁ shapes.map d)
  map_id n := by simp
  map_comp d e := by simp

/-- Reindex the relative box region without changing the diagram variable. -/
def restrictionMap {m n : SimplexCategory} (d : m ⟶ n) :
    parameterRegion (boundaryRegion A (region m)) ⟶
      parameterRegion (boundaryRegion A (region n)) where
  hom :=
    { app r := TypeCat.ofHom fun z =>
        ⟨(params.map d ⊗ₘ (B ◁ shapes.map d)).app r z.val,
          z.property.imp id (fun h => map_mem_region d (z := (z.val.1, z.val.2.2)) h)⟩
      naturality r s f := by
        apply ConcreteCategory.hom_ext
        intro z
        have eq := (params.map d ⊗ₘ (B ◁ shapes.map d)).naturality f
        have h := ConcreteCategory.congr_hom eq z.val
        exact Subtype.ext h }
  map_mem_marked {e} he := by
    obtain ⟨x, hx⟩ := he
    refine ⟨(B ◁ shapes.map d).app _ x, ?_⟩
    rw [← SSet.σ_naturality_apply, hx]
    rfl

/-- The part on which diagrams are prescribed. -/
def prescribed : SimplexCategory ⥤ MarkedSSet.{u} where
  obj n := parameterRegion (boundaryRegion A (region n))
  map d := restrictionMap A d
  map_id n := by
    refine hom_ext (NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun z => ?_))
    exact Subtype.ext (congr($(show (params.map (𝟙 n) ⊗ₘ (B ◁ shapes.map (𝟙 n))) =
      𝟙 _ by simp).app r z.val))
  map_comp {m n k} d e := by
    refine hom_ext (NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun z => ?_))
    have eq : (params.map (d ≫ e) ⊗ₘ (B ◁ shapes.map (d ≫ e))) =
        (params.map d ⊗ₘ (B ◁ shapes.map d)) ≫ (params.map e ⊗ₘ (B ◁ shapes.map e)) := by simp
    have h := ConcreteCategory.congr_hom (congr_app eq r) z.val
    exact Subtype.ext h

/-- The relative box inclusion. -/
def inclusion : prescribed A ⟶ ambient B where
  app n := parameterRegionι (boundaryRegion A (region n))
  naturality _ _ _ := rfl

theorem rlp_inclusion (Q : SSet.{u}) [Q.Quasicategory] (n : SimplexCategory) :
    (monomorphisms SSet.{u}).rlp (precomp ((inclusion A).app n) (markEquivalences Q)) := by
  let : (markEquivalences Q).toSSet.Quasicategory := ‹Q.Quasicategory›
  exact rlp_monomorphisms_precomp_simultaneousBoxes_boundary (Axis n) _ A
    (markedAtEquivalences_markEquivalences Q)

/-- Read a diagram on the full region along principal upper sets. -/
def fullDiagonal (B : SSet.{u}) : simplexProduct B ⟶ ambient B where
  app n := fromFlat
    { app r := TypeCat.ofHom fun z =>
        ((diagonal n |>.app r z.2).1, z.1, (diagonal n |>.app r z.2).2)
      naturality r s f := by
        apply ConcreteCategory.hom_ext
        intro z
        have e := (diagonal n).naturality_apply f z.2
        have h₁ := congrArg Prod.fst e
        have h₂ := congrArg Prod.snd e
        exact Prod.ext h₁ (Prod.ext rfl h₂) }
  naturality m n d := by
    apply hom_ext
    simp only [hom_comp, fromFlat_hom]
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have e := ConcreteCategory.congr_hom (congr_app (diagonal_naturality d) r) z.2
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Prod.ext h₁ (Prod.ext rfl h₂)

/-- Along the boundary, the diagonal already lands in the prescribed region. -/
def boundaryDiagonal : simplexProduct (A : SSet) ⟶ prescribed A where
  app n := fromFlat
    { app r := TypeCat.ofHom fun z =>
        ⟨((diagonal n |>.app r z.2).1, z.1.val, (diagonal n |>.app r z.2).2), Or.inl z.1.property⟩
      naturality r s f := by
        apply ConcreteCategory.hom_ext
        intro z
        have e := (diagonal n).naturality_apply f z.2
        have h₁ := congrArg Prod.fst e
        have h₂ := congrArg Prod.snd e
        exact Subtype.ext (Prod.ext h₁ (Prod.ext rfl h₂)) }
  naturality m n d := by
    apply hom_ext
    simp only [hom_comp, fromFlat_hom]
    refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun z => ?_)
    have e := ConcreteCategory.congr_hom (congr_app (diagonal_naturality d) r) z.2
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    exact Subtype.ext (Prod.ext h₁ (Prod.ext rfl h₂))

@[reassoc]
lemma boundaryDiagonal_inclusion :
    boundaryDiagonal A ≫ inclusion A = simplexProductMap A.ι ≫ fullDiagonal B := by
  refine NatTrans.ext (funext fun n => hom_ext ?_)
  simp only [NatTrans.comp_app, hom_comp, boundaryDiagonal, fullDiagonal, fromFlat_hom]
  rfl

end TauCeti.MarkedSSet.Box
