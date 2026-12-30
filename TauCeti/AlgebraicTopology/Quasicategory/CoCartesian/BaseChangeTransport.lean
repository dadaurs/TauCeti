/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Functors
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison

/-!
# Transport of base changes along homotopies

Let `p : X ⟶ T` be a coCartesian fibration and let `J` be a homotopy between maps `j` and `j'`
from `Z` to `T`. Transport along `J` gives a functor between the base changes of `X` along `j` and
`j'`, which preserves coCartesian edges, together with a coCartesian homotopy in `X`. These data can
be prescribed on a simplicial subset.

## Main results

* `SSet.CoCartesianFibration.exists_transport_baseChange`

## References

* J. Lurie, *Higher Topos Theory*, Section 3.1.2 and Proposition 3.3.2.8.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.CoCartesianFibration

open HomotopyCategory

variable {X T Z Y Y' K : SSet.{u}} {p : X ⟶ T} {j j' : Z ⟶ T} {ι : Y ⟶ X} {π : Y ⟶ Z}
  {ι' : Y' ⟶ X} {π' : Y' ⟶ Z}

/-- **Transport of base changes along homotopies.** -/
theorem exists_transport_baseChange [T.Quasicategory] [CoCartesianFibration p]
    (J : Homotopy j j') (h : IsPullback ι π p j) (h' : IsPullback ι' π' p j')
    (i : K ⟶ Y) [Mono i] (b : K ⟶ Y') (hb : b ≫ π' = i ≫ π) (H₀ : Homotopy (i ≫ ι) (b ≫ ι'))
    (h₀ : H₀.h ≫ p = (i ≫ π) ▷ _ ≫ J.h) (hc₀ : ∀ x, (H₀.component x).IsCoCartesian p) :
    ∃ (F : CoCartesianFunctor π π') (H : Homotopy ι (F.hom ≫ ι')), i ≫ F.hom = b ∧
      i ▷ _ ≫ H.h = H₀.h ∧ H.h ≫ p = π ▷ _ ≫ J.h ∧ ∀ x, (H.component x).IsCoCartesian p := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨H, hH, hH₀, hHp, hc⟩ := exists_lift_homotopy_extension p i ι (π ▷ _ ≫ J.h)
    (by rw [ι₀_comp_assoc, J.h₀, h.w]) H₀.h H₀.h₀ (by rw [h₀, comp_whiskerRight_assoc])
    (fun x ↦ (hc₀ x).of_edge_eq (H₀.component_edge x))
  have hF : (ι₁ ≫ H) ≫ p = π ≫ j' := by rw [Category.assoc, hHp, ι₁_comp_assoc, J.h₁]
  let F := h'.lift (ι₁ ≫ H) π hF
  let H' : Homotopy ι (F ≫ ι') := .mk' H hH₀ (h'.lift_fst _ _ _).symm
  have hc' (x) : (H'.component x).IsCoCartesian p := (hc x).of_edge_eq (H'.component_edge x).symm
  refine ⟨⟨F, h'.lift_snd _ _ _, fun {x y} e he ↦ ?_⟩, H', ?_, hH, hHp, hc'⟩
  · have he' := (Edge.isCoCartesian_iff_map_of_isPullback h e).1 he
    refine (Edge.isCoCartesian_iff_map_of_isPullback h' _).2 ?_
    obtain ⟨d, hd⟩ := homMk_surjective (homMk (e.map ι) ≫ homMk (H'.component y))
    have hdc := he'.of_compStruct (hc' y) ((homMk_comp_homMk_eq_iff _ _ _).1 hd.symm).some
    exact ((hc' x).right_of_compStruct hdc ((homMk_comp_homMk_eq_iff _ _ _).1
      ((H'.homMk_component_naturality e).symm.trans hd.symm)).some).of_edge_eq rfl
  · refine h'.hom_ext ?_ ?_
    · rw [Category.assoc, h'.lift_fst, ← ι₁_comp_assoc, hH, H₀.h₁]
    · rw [Category.assoc, h'.lift_snd, hb]

end SSet.CoCartesianFibration
