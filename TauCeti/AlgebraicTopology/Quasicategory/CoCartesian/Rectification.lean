/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.ArrowCone
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.HomotopyPullback
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyCancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HomotopyUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.PathHomotopy

/-!
# Rectification of functors of coCartesian fibrations

Let `M` and `X` be diagrams of quasicategories indexed by a category `C`. A functor `G : ∫ M ⟶ ∫ X`
over the nerve of `C` which preserves coCartesian edges need not come from a natural transformation
`M ⟶ X`. We show that it does after replacing `M` by a levelwise equivalent diagram, up to an
equivalence over the nerve of `C`. If `G` is given by a natural transformation on a subdiagram `V`
of `M`, then the replacement can be chosen compatible with `V`.

## Main results

* `SSet.exists_rectification`

## References

* J. Lurie, *Higher Topos Theory*, §3.2.5 and Proposition 3.2.5.18.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial
open CategoryTheory.Functor CategoryTheory.Functor.weightedNerve

namespace SSet

variable {C : Type u} [SmallCategory C] {V M X : C ⥤ SSet.{u}}
  [∀ c, Quasicategory (V.obj c)] [∀ c, Quasicategory (M.obj c)] [∀ c, Quasicategory (X.obj c)]

/-- **Rectification.** Let `G : ∫ M ⟶ ∫ X` be a functor over the nerve of `C` which preserves
coCartesian edges, and let `m : V ⟶ M` and `f : V ⟶ X` be natural transformations such that `G`
restricts to `∫ f` along the monomorphism `∫ m`. Then there are a diagram `P` under `V`, a levelwise
equivalence `P ⟶ M` under `V` and a natural transformation `g : P ⟶ X` under `V`, such that `∫ g` is
equivalent to the restriction of `G` to `∫ P`, by an equivalence over the nerve of `C` which is
constant on `∫ V`. -/
theorem exists_rectification (m : V ⟶ M) [Mono (weightedNerve.map m)] (f : V ⟶ X)
    (G : CoCartesianFunctor (π M) (π X))
    (h : weightedNerve.map m ≫ G.hom = weightedNerve.map f) :
    ∃ (P : C ⥤ SSet.{u}) (v : V ⟶ P) (p : P ⟶ M) (g : P ⟶ X), IsLevelwiseEquivalence p ∧
      v ≫ p = m ∧ v ≫ g = f ∧
      ∃ H : Homotopy (weightedNerve.map p ≫ G.hom) (weightedNerve.map g),
        H.h ≫ π X = fst _ _ ≫ π P ∧ (∀ x, (H.component x).IsEquivalence) ∧
          weightedNerve.map v ▷ _ ≫ H.h = fst _ _ ≫ weightedNerve.map f := by
  let l := strictModel.lift G
  let j := strictModel.lift (.id (π X))
  have hj : IsLevelwiseEquivalence j :=
    strictModel.isLevelwiseEquivalence_lift CoCartesianFunctor.isFiberwiseEquivalence_id
  have hG : (mapCoCartesianFunctor m).comp G = mapCoCartesianFunctor f :=
    CoCartesianFunctor.ext (by
      rw [CoCartesianFunctor.comp_hom, mapCoCartesianFunctor_hom, mapCoCartesianFunctor_hom, h])
  have hv : f ≫ j = m ≫ l := by
    rw [strictModel.comp_lift, strictModel.comp_lift, hG, CoCartesianFunctor.comp_id]
  let P := homotopyPullback j l
  let v : V ⟶ P := homotopyPullback.lift f m hv
  let p : P ⟶ M := homotopyPullback.snd j l
  let g : P ⟶ X := homotopyPullback.fst j l
  have hvp : v ≫ p = m := homotopyPullback.lift_snd f m hv
  have hvg : v ≫ g = f := homotopyPullback.lift_fst f m hv
  have hp : IsLevelwiseEquivalence p := homotopyPullback.isLevelwiseEquivalence_snd_of_left l hj
  have : ∀ c, Quasicategory (P.obj c) := hp.1
  have hvp' : weightedNerve.map v ≫ weightedNerve.map p = weightedNerve.map m := by
    rw [← weightedNerve.map_comp, hvp]
  have : Mono (weightedNerve.map v ≫ weightedNerve.map p) := hvp' ▸ inferInstance
  have : Mono (weightedNerve.map v) := mono_of_mono _ (weightedNerve.map p)
  -- The paths in the homotopy pullback give an equivalence from `g ≫ j` to `p ≫ l`.
  let ρ := isom.weightedNerveHomotopy (a := g ≫ j) (b := p ≫ l)
    (fun c ↦ isoComma.path (j.app c) (l.app c)) (fun f ↦ isoComma.lift_path _ _ _ _ _)
    (fun c ↦ isoComma.path_isomSource _ _) (fun c ↦ isoComma.path_isomTarget _ _)
  have hρ : ρ.h ≫ π _ = fst _ _ ≫ weightedNerve.map (g ≫ j) ≫ π _ :=
    (isom.weightedNerveHomotopy_h_π _ _ _ _).trans (by rw [map_π])
  obtain ⟨ρ', hρ₁, hρ₂, hρ₃⟩ := Homotopy.exists_symm_of_whiskerRight_eq ρ hρ
    (isom.isEquivalence_component_weightedNerveHomotopy _ _ _ _) (weightedNerve.map v)
    ((isom.whiskerRight_weightedNerveHomotopy_h _ _ _ _ v fun c ↦
      (isoComma.lift_path _ _ _ _ _).trans (by rw [← Category.assoc v g j, hvg])).trans
      (by rw [weightedNerve.map_comp]))
  -- The comparison of `G` with its strict natural transformation.
  obtain ⟨K, hK₁, hK₂, hK₃⟩ := strictModel.exists_homotopy_map_lift G m f h
  let K' : Homotopy (weightedNerve.map (p ≫ l))
      ((weightedNerve.map p ≫ G.hom) ≫ weightedNerve.map j) :=
    .mk' (K.precomp (weightedNerve.map p)).h
      ((K.precomp (weightedNerve.map p)).h₀.trans (weightedNerve.map_comp p l).symm)
      ((K.precomp (weightedNerve.map p)).h₁.trans (Category.assoc _ _ _).symm)
  have hK' : K'.h = weightedNerve.map p ▷ _ ≫ K.h := Homotopy.precomp_h _ _
  let ρ'' : Homotopy (weightedNerve.map (p ≫ l)) (weightedNerve.map g ≫ weightedNerve.map j) :=
    .mk' ρ'.h ρ'.h₀ (ρ'.h₁.trans (weightedNerve.map_comp g j))
  have hπ : ρ''.h ≫ π _ = fst _ _ ≫ π P := by
    rw [Homotopy.mk'_h, hρ₁, map_π]
  have hπ' : K'.h ≫ π _ = fst _ _ ≫ π P := by
    rw [hK', Category.assoc, hK₁, whiskerRight_fst_assoc, map_π]
  have hi : weightedNerve.map v ▷ _ ≫ K'.h = fst _ _ ≫ weightedNerve.map (m ≫ l) := by
    rw [hK', ← comp_whiskerRight_assoc, hvp', hK₃, weightedNerve.map_comp]
  have hi' : weightedNerve.map v ▷ _ ≫ ρ''.h = fst _ _ ≫ weightedNerve.map (m ≫ l) := by
    rw [Homotopy.mk'_h, hρ₃, ← weightedNerve.map_comp, ← Category.assoc v p l, hvp]
  obtain ⟨L, hL₁, hL₂, hL₃⟩ := Homotopy.exists_of_isCoCartesian_of_whiskerRight_eq
    (p := π (strictModel (π X))) K' ρ'' (hπ'.trans hπ.symm)
    (fun x ↦ by
      refine ((hK₂ ((weightedNerve.map p).app _ x)).isCoCartesian _).of_edge_eq ?_
      rw [← Homotopy.component_precomp, Homotopy.component_edge, Homotopy.component_edge]
      rfl)
    (fun x ↦ ((hρ₂ x).isCoCartesian _).of_edge_eq (by
      rw [Homotopy.component_edge, Homotopy.component_edge]
      rfl)) (weightedNerve.map v) (hi.trans hi'.symm)
  have hvG : weightedNerve.map v ≫ weightedNerve.map p ≫ G.hom = weightedNerve.map f := by
    rw [reassoc_of% hvp', h]
  have hjh : (mapCoCartesianFunctor j).hom = weightedNerve.map j := mapCoCartesianFunctor_hom j
  let L' : Homotopy ((weightedNerve.map p ≫ G.hom) ≫ (mapCoCartesianFunctor j).hom)
      (weightedNerve.map g ≫ (mapCoCartesianFunctor j).hom) :=
    .mk' L.h (L.h₀.trans (by rw [hjh])) (L.h₁.trans (by rw [hjh]))
  obtain ⟨H, hH₁, hH₂, hH₃⟩ := (mapCoCartesianFunctor j).exists_homotopy_of_comp
    hj.isFiberwiseEquivalence (f := weightedNerve.map p ≫ G.hom) (g := weightedNerve.map g)
    (k := π P) (by rw [Category.assoc, G.hom_comp, map_π]) L'
    (hL₁.trans (by rw [Category.assoc, map_π, Category.assoc, G.hom_comp, map_π]))
    (fun x ↦ (hL₂ x).of_edge_eq (by
      rw [Homotopy.component_edge, Homotopy.component_edge]
      rfl))
    (weightedNerve.map v) (by rw [hvG, ← weightedNerve.map_comp, hvg]) (hL₃.trans (by rw [hjh]))
  exact ⟨P, v, p, g, hp, hvp, hvg, H, hH₁, hH₂, by rw [hH₃, hvG]⟩

end SSet

end
