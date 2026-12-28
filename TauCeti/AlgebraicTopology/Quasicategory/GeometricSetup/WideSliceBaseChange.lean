/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.Slice
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.AdmissibleSlice

/-!
# Base change of the full setups on wide slices

The slice of the admissible subcategory is the full subcategory on admissible
arrows in the ambient slice. Pullback along an arbitrary edge induces a morphism
of the resulting full geometric setups.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet
variable {C : SSet.{u}} [Quasicategory C] {E : Set (C _⦋1⦌)}
  {x y : (wideSubcategory C E : SSet) _⦋0⦌}

/-- Include the slice of the admissible subcategory in the ambient slice. -/
noncomputable def wideSliceInclusion (x : (wideSubcategory C E : SSet) _⦋0⦌) :
    SSet.slice (yonedaEquiv.symm x) ⟶ SSet.slice (yonedaEquiv.symm x.val) :=
  slice.map (𝟙 _) (wideSubcategory C E).ι
    ((Category.id_comp _).trans (yonedaEquiv_symm_comp x _))

omit [Quasicategory C] in
lemma wideSliceInclusion_arrow (a : (SSet.slice (yonedaEquiv.symm x)) _⦋0⦌) :
    slice.arrow ((wideSliceInclusion x).app _ a) = (slice.arrow a).val := by
  rw [wideSliceInclusion, slice.arrow, slice.leg_edge, slice.objEquiv_map_app_coe,
    join.map_id, Category.id_comp, ← Category.assoc, ← Category.assoc, yonedaEquiv_comp,
    slice.arrow, slice.leg_edge]
  rfl

private lemma lift_cones {A K : SSet.{u}} [K.Nonempty] (hE : IsGeometricSetup C E)
    {p : K ⟶ (wideSubcategory C E : SSet)} {q : K ⟶ C}
    (hp : p ≫ (wideSubcategory C E).ι = q) (F : A ⟶ slice q)
    (h : ∀ a : A _⦋0⦌, ∀ k : K _⦋0⦌, (slice.leg (F.app _ a) k).edge ∈ E) :
    ∃ G : A ⟶ slice p, G ≫ slice.map (𝟙 _) (wideSubcategory C E).ι
      ((Category.id_comp _).trans hp) = F := by
  subst q
  exact hE.exists_lift_cones F h

lemma IsGeometricSetup.lift_slice {A : SSet.{u}} (hE : IsGeometricSetup C E)
    (F : A ⟶ SSet.slice (yonedaEquiv.symm x.val))
    (h : ∀ a : A _⦋0⦌, slice.arrow (F.app _ a) ∈ E) :
    ∃ G : A ⟶ SSet.slice (yonedaEquiv.symm x), G ≫ wideSliceInclusion x = F := by
  apply lift_cones hE (yonedaEquiv_symm_comp x _) F
  intro a k
  have hk : k = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.ext _ _ fun _ ↦ Fin.ext (by omega)
  rw [hk]
  exact h a

lemma IsGeometricSetup.isPullbackSquare_wideSlice_iff (hE : IsGeometricSetup C E)
    (s : Δ[1] ⊗ Δ[1] ⟶ SSet.slice (yonedaEquiv.symm x)) :
    IsPullbackSquare (s ≫ wideSliceInclusion x ≫ slice.π _) ↔ IsPullbackSquare s := by
  have := hE.quasicategory_wideSubcategory
  rw [wideSliceInclusion, slice.map_π, ← Category.assoc, hE.isPullbackSquare_map_ι_iff,
    RightFibration.isPullbackSquare_map_iff]

/-- Base change of full setups over a geometric setup along an arbitrary edge. -/
theorem IsGeometricSetup.exists_baseChange_wide (hE : IsGeometricSetup C E)
    (f : C.Edge x.val y.val) :
    ∃ F : SSet.slice (yonedaEquiv.symm y) ⟶ SSet.slice (yonedaEquiv.symm x),
      IsGeometricSetupHom Set.univ Set.univ F ∧
      ∀ a : (SSet.slice (yonedaEquiv.symm y)) _⦋0⦌,
        ∃ s : Δ[1] ⊗ Δ[1] ⟶ C, IsPullbackSquare s ∧
          (square.edgeFst s 1).edge = (slice.arrow a).val ∧
          (square.edgeSnd s 1).edge = f.edge ∧
          (square.edgeFst s 0).edge = (slice.arrow (F.app _ a)).val := by
  have h (a : (SSet.slice (yonedaEquiv.symm y)) _⦋0⦌) :
      slice.arrow ((wideSliceInclusion y).app _ a) ∈ E := by
    rw [wideSliceInclusion_arrow]
    exact (hE.mem_wideSubcategory_one_iff _).mp (slice.arrow a).property
  obtain ⟨B⟩ := hE.exists_sliceBaseChange (wideSliceInclusion y) f h
  obtain ⟨F, hF⟩ := hE.lift_slice (x := x) B.map (B.arrow_mem hE h)
  refine ⟨F, (isGeometricSetupHom_univ_iff _).mpr ?_, fun a ↦ ?_⟩
  · intro s hs
    rw [← hE.isPullbackSquare_wideSlice_iff, Category.assoc,
      ← Category.assoc F, hF]
    exact B.isPullbackSquare_map ((hE.isPullbackSquare_wideSlice_iff s).mpr hs)
  · have ha := B.pullback a
    rw [wideSliceInclusion_arrow, ← hF, NatTrans.comp_app, ConcreteCategory.comp_apply,
      wideSliceInclusion_arrow] at ha
    exact ha

/-- The slice of the admissible subcategory is exactly the full subcategory on
the admissible objects of the ambient slice. -/
lemma IsGeometricSetup.range_wideSliceInclusion (hE : IsGeometricSetup C E)
    (x : (wideSubcategory C E : SSet) _⦋0⦌) :
    Subcomplex.range (wideSliceInclusion x) = admissibleSlice E x.val := by
  refine le_antisymm ((range_le_fullEnhancedSubcategory_iff
    (fun a ↦ slice.arrow a ∈ E) _).mpr ?_) ?_
  · intro a
    rw [wideSliceInclusion_arrow]
    exact (hE.mem_wideSubcategory_one_iff _).mp (slice.arrow a).property
  · obtain ⟨G, hG⟩ := hE.lift_slice (x := x) (admissibleSlice E x.val).ι admissibleSlice.mem
    have hg := Subfunctor.range_comp_le G (wideSliceInclusion x)
    rw [hG] at hg
    exact (Subfunctor.range_ι _).symm.le.trans hg

omit [Quasicategory C] in
instance (x : (wideSubcategory C E : SSet) _⦋0⦌) : Mono (wideSliceInclusion x) := by
  unfold wideSliceInclusion
  infer_instance

/-- The comparison commutes strictly with the inclusion into the ambient slice. -/
noncomputable def IsGeometricSetup.admissibleSliceIso (hE : IsGeometricSetup C E)
    (x : (wideSubcategory C E : SSet) _⦋0⦌) :
    SSet.slice (yonedaEquiv.symm x) ≅ (admissibleSlice E x.val : SSet) :=
  Subcomplex.isoOfRangeEq (wideSliceInclusion x) (admissibleSlice E x.val).ι
    ((hE.range_wideSliceInclusion x).trans (Subfunctor.range_ι _).symm)

@[reassoc (attr := simp)]
lemma IsGeometricSetup.admissibleSliceIso_hom_ι (hE : IsGeometricSetup C E)
    (x : (wideSubcategory C E : SSet) _⦋0⦌) :
    (hE.admissibleSliceIso x).hom ≫ (admissibleSlice E x.val).ι = wideSliceInclusion x := by
  rw [admissibleSliceIso, Subcomplex.isoOfRangeEq_hom_comp]

end SSet
