/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.ParameterFamily
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Sharp
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Limits
public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.MarkedAtEquivalences
-- Constructing the marking needs the unexposed definition of `MarkedAtEquivalences`.
import all TauCeti.AlgebraicTopology.SimplicialSet.Marked.MarkedAtEquivalences

/-!
# Marked regions of families of diagrams

A subcomplex of `Y ⊗ X` inherits the product marking from `Y♯ ⊗ X♭`. For a further
parameter `R` with a prescribed subcomplex `T`, the extension problem for this
inclusion against a quasicategory marked at equivalences reduces to extension
of sharp families from a region in `(R ⊗ Y) ⊗ X`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.35.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet

namespace TauCeti.MarkedSSet

variable {X Y R Q : SSet.{u}}

/-- The simplicial set `Q` marked precisely at its equivalences. -/
def markEquivalences (Q : SSet.{u}) : MarkedSSet.{u} where
  toSSet := Q
  marked := {e | (Edge.mk' e).IsEquivalence}
  σ_mem_marked x := (Edge.isEquivalence_mk'_edge_iff (Edge.id x)).mpr (Edge.isEquivalence_id x)

lemma markedAtEquivalences_markEquivalences (Q : SSet.{u}) :
    (markEquivalences Q).MarkedAtEquivalences :=
  fun _ _ e ↦ Edge.isEquivalence_mk'_edge_iff e

/-- The region `L` with edges marked when they lie over a constant edge of `X`. -/
def parameterRegion (L : (Y ⊗ X).Subcomplex) : MarkedSSet.{u} where
  toSSet := L
  marked := {e | e.val.2 ∈ Set.range (X.σ 0)}
  σ_mem_marked x := ⟨x.val.2, rfl⟩

/-- The inclusion of a region in the ambient marked product. -/
def parameterRegionι (L : (Y ⊗ X).Subcomplex) :
    parameterRegion L ⟶ sharp.obj Y ⊗ flat.obj X :=
  ⟨L.ι, fun _ h ↦ ⟨trivial, h⟩⟩

@[simp]
lemma parameterRegionι_hom (L : (Y ⊗ X).Subcomplex) : (parameterRegionι L).hom = L.ι := rfl

/-- A marked map out of the region is a diagram sharp in its parameter. -/
def parameterRegionHomEquiv (L : (Y ⊗ X).Subcomplex) (Q : SSet.{u}) :
    (parameterRegion L ⟶ markEquivalences Q) ≃
      {f : (L : SSet) ⟶ Q // Subcomplex.SharpOn f} where
  toFun f := ⟨f.hom, fun y x h ↦
    f.map_mem_marked (e := ⟨(y, X.σ 0 x), h⟩) ⟨x, rfl⟩⟩
  invFun f := ⟨f.val, by
    rintro ⟨⟨y, z⟩, hz⟩ ⟨x, rfl⟩
    exact f.property y x hz⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Include the entire product over `T` and the prescribed region `L` elsewhere. -/
def relativeRegion (T : R.Subcomplex) (L : (Y ⊗ X).Subcomplex) :
    ((R ⊗ Y) ⊗ X).Subcomplex :=
  (T.unionProd L).preimage (α_ R Y X).hom

lemma mem_relativeRegion_iff (T : R.Subcomplex) (L : (Y ⊗ X).Subcomplex)
    {n : SimplexCategoryᵒᵖ} (r : R.obj n) (y : Y.obj n) (x : X.obj n) :
    ((r, y), x) ∈ (relativeRegion T L).obj n ↔ (y, x) ∈ L.obj n ∨ r ∈ T.obj n :=
  Subcomplex.mem_unionProd_iff T L (r, y, x)

/-- Extending sharp families on the relative region suffices to solve the lifting
problem for the marked inclusion, relative to a prescribed family over `T`. -/
theorem exists_lift_parameterRegion (T : R.Subcomplex)
    (L : (Y ⊗ X).Subcomplex)
    (h : ∀ f : (relativeRegion T L : SSet) ⟶ Q, Subcomplex.SharpOn f →
      ∃ t : (R ⊗ Y) ⊗ X ⟶ Q, IsSharp t ∧ (relativeRegion T L).ι ≫ t = f)
    (u : sharp.obj (T : SSet) ⊗ (sharp.obj Y ⊗ flat.obj X) ⟶ markEquivalences Q)
    (v : sharp.obj R ⊗ parameterRegion L ⟶ markEquivalences Q)
    (he : sharp.obj (T : SSet) ◁ parameterRegionι L ≫ u = sharp.map T.ι ▷ parameterRegion L ≫ v) :
    ∃ t : sharp.obj R ⊗ (sharp.obj Y ⊗ flat.obj X) ⟶ markEquivalences Q,
      sharp.map T.ι ▷ (sharp.obj Y ⊗ flat.obj X) ≫ t = u ∧
        sharp.obj R ◁ parameterRegionι L ≫ t = v := by
  let po := Subcomplex.unionProd.isPushout T L
  have w : T.ι ▷ (L : SSet) ≫ v.hom = (T : SSet) ◁ L.ι ≫ u.hom :=
    congrArg Hom.hom he.symm
  let q := po.desc v.hom u.hom w
  have hv : Subcomplex.unionProd.ι₁ T L ≫ q = v.hom := po.inl_desc _ _ _
  have hu : Subcomplex.unionProd.ι₂ T L ≫ q = u.hom := po.inr_desc _ _ _
  let f := (T.unionProd L).fromPreimage (α_ R Y X).hom ≫ q
  have hf : Subcomplex.SharpOn f := by
    rintro ⟨r, y⟩ x hx
    rcases (mem_relativeRegion_iff T L r y (X.σ 0 x)).mp hx with hl | hr
    · have he := v.map_mem_marked (e := (r, ⟨(y, X.σ 0 x), hl⟩)) ⟨trivial, x, rfl⟩
      rw [← hv] at he
      exact he
    · have he := u.map_mem_marked (e := (⟨r, hr⟩, y, X.σ 0 x)) ⟨trivial, trivial, x, rfl⟩
      rw [← hu] at he
      exact he
  obtain ⟨a, ha, e⟩ := h f hf
  have ea : (T.unionProd L).ι ≫ (α_ R Y X).inv ≫ a = q := by
    ext n ⟨⟨r, y, x⟩, hm⟩ : 4
    exact congrArg (fun k : (relativeRegion T L : SSet) ⟶ Q ↦ k.app n ⟨((r, y), x), hm⟩) e
  refine ⟨⟨(α_ R Y X).inv ≫ a, ?_⟩, hom_ext ?_, hom_ext ?_⟩
  · rintro ⟨r, y, z⟩ ⟨-, -, x, rfl⟩
    have hz := ((range_le_core_iff _).mp ha (r, y)).mk'_app (evalAt x Q)
    rw [evalAt_app_curry_app, const_app_one, Edge.id_edge] at hz
    exact hz
  · rw [← ea] at hu
    exact hu
  · rw [← ea] at hv
    exact hv

end TauCeti.MarkedSSet
