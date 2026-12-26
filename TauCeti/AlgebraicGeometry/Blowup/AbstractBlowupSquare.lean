/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Modification

/-!
# Abstract blowup squares whose exceptional divisor is given by an ideal sheaf

Consider an abstract blowup square
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in which `E` is the closed subscheme `V(J)` of an ideal sheaf `J` on `X`. The model case is the
blowup of `Y` along an ideal sheaf `I`, with `J` the inverse image of `I`. This file gives two ways
to obtain such squares in which the morphism `q` is not specified, but only its existence is
stated: the restriction of a given square to an open of `Y`, and the blowup square with the centre
given by any closed immersion with ideal sheaf `I`.

## Main results

* `TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.exists_restrict_comap`: the restriction over an
  open of the base of an abstract blowup square with exceptional divisor `V(J)` is an abstract
  blowup square with exceptional divisor cut out by the restriction of `J`.
* `AlgebraicGeometry.Scheme.IdealSheafData.exists_isAbstractBlowupSquare_blowupToBase`: a proper
  blowup along `I`, a closed immersion with ideal sheaf `I` and the exceptional divisor form an
  abstract blowup square.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Section 2.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare

variable {X Z Y : Scheme.{u}} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- The restriction over an open `V` of the base of an abstract blowup square whose exceptional
divisor is the closed subscheme of an ideal sheaf `J` is an abstract blowup square whose
exceptional divisor is the closed subscheme of the restriction of `J`. Compare
`TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare.restrict`, where the exceptional divisor of the
restriction is an open subscheme of the exceptional divisor. -/
theorem exists_restrict_comap {J : X.IdealSheafData} {q : J.subscheme ⟶ Z}
    (h : IsAbstractBlowupSquare J.subschemeι q f i) (V : Y.Opens) :
    ∃ b : (J.comap (f ⁻¹ᵁ V).ι).subscheme ⟶ (i ⁻¹ᵁ V).toScheme,
      IsAbstractBlowupSquare (J.comap (f ⁻¹ᵁ V).ι).subschemeι b (f ∣_ V) (i ∣_ V) := by
  have hX := (isPullback_morphismRestrict f V).flip
  have hZ := (isPullback_morphismRestrict i V).flip
  -- The exceptional divisor of the restriction is the fibre product of `f⁻¹(V)` and `Z` over `Y`.
  have hE := (J.isPullback_comap_subschemeι (f ⁻¹ᵁ V).ι).paste_vert h.isPullback
  rw [← morphismRestrict_ι] at hE
  refine ⟨hZ.lift _ _ (hE.w.symm.trans (Category.assoc _ _ _).symm),
    h.of_isPullback hX hZ (IsPullback.of_right ?_ ?_ hZ).flip⟩
  · rw [hZ.lift_fst]
    exact hE.flip
  · exact hZ.lift_snd _ _ _

end TauCeti.AlgebraicGeometry.IsAbstractBlowupSquare

namespace AlgebraicGeometry.Scheme.IdealSheafData

open TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **The blowup square, for a closed immersion.** Let `j : Z ⟶ X` be a closed immersion with ideal
sheaf `I` whose blowup `Bl_I X ⟶ X` is proper. Then the blowup, `j` and the exceptional divisor
`V(I 𝒪_{Bl_I X})` form an abstract blowup square. For `j` the inclusion of `V(I)` see
`AlgebraicGeometry.Scheme.IdealSheafData.isAbstractBlowupSquare_blowupToBase`. -/
theorem exists_isAbstractBlowupSquare_blowupToBase [IsProper I.blowupToBase] {Z : Scheme.{u}}
    (j : Z ⟶ X) [IsClosedImmersion j] (hj : j.ker = I) :
    ∃ q : (I.comap I.blowupToBase).subscheme ⟶ Z,
      IsAbstractBlowupSquare (I.comap I.blowupToBase).subschemeι q I.blowupToBase j := by
  subst hj
  -- `j` is the inclusion of the closed subscheme of its ideal sheaf, up to an isomorphism.
  have hι : inv j.toImage ≫ j = j.ker.subschemeι := by
    rw [IsIso.inv_comp_eq, Hom.toImage_imageι]
  have hE := (j.ker.isPullback_comap_subschemeι j.ker.blowupToBase).paste_vert
    (.of_vert_isIso ⟨(Category.comp_id _).trans hι.symm⟩ :
      IsPullback j.ker.subschemeι (inv j.toImage) (𝟙 _) j)
  rw [Category.comp_id] at hE
  refine ⟨_, isAbstractBlowupSquare_blowupToBase.of_range_subset hE ?_⟩
  rw [← hι, Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end AlgebraicGeometry.Scheme.IdealSheafData
