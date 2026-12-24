/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Blowup.Restriction
public import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import TauCeti.AlgebraicGeometry.Morphisms.Separated

/-!
# Abstract blowup squares

An *abstract blowup square* is a cartesian square of schemes
```
E --e--> X
|        |
q        f
v        v
Z --i--> Y
```
in which `i` is a closed immersion, `f` is proper, and `f` is an isomorphism over the complement
of the image of `i`. The last condition is expressed with the centre of `f`, the closed set of
points of `Y` over which `f` is not an isomorphism: it is contained in the image of `i`. Neither
density of the complement of `Z` nor surjectivity of `f` is required, so `f` need not be a
modification.

The pair `{f, i}` of an abstract blowup square is a covering for the h-topology and for the
v-topology. To compare descent data for this pair with triples consisting of an object on `X`, an
object on `Z` and an isomorphism of their restrictions to `E`, one needs that the fibre product
`X ×_Y X` is covered by the diagonal and by the part lying over `Z`. Both are closed immersions,
and they are jointly surjective because the first projection `X ×_Y X ⟶ X` is injective over the
locus where `f` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.IsAbstractBlowupSquare`: the predicate on four morphisms forming a square.

## Main results

* `AlgebraicGeometry.IsAbstractBlowupSquare.of_isPullback`,
  `AlgebraicGeometry.IsAbstractBlowupSquare.pullback`,
  `AlgebraicGeometry.IsAbstractBlowupSquare.restrict`: abstract blowup squares are stable under
  base change, in particular under restriction to an open of the base.
* `AlgebraicGeometry.IsAbstractBlowupSquare.exists_restrict_comap`: the restriction over an open
  of the base of an abstract blowup square with exceptional divisor `V(J)` is an abstract blowup
  square with exceptional divisor cut out by the restriction of `J`.
* `AlgebraicGeometry.IsAbstractBlowupSquare.of_range_subset`: the condition depends on `Z` only
  through the image of `i`, and the centre `Z` may be enlarged.
* `AlgebraicGeometry.IsAbstractBlowupSquare.mem_range_or_mem_range`: the morphisms `f` and `i` are
  jointly surjective.
* `AlgebraicGeometry.IsAbstractBlowupSquare.isClosedImmersion_of_comp_eq_id`,
  `AlgebraicGeometry.IsAbstractBlowupSquare.isClosedImmersion_of_isPullback`,
  `AlgebraicGeometry.IsAbstractBlowupSquare.mem_range_or_mem_range_of_isPullback`: for any fibre
  product `P` of `f` with itself, every section of the first projection, for instance the
  diagonal `X ⟶ P`, and the base change `P ×_Y Z ⟶ P` of `i` are closed immersions whose images
  cover `P`. By Mathlib's `CategoryTheory.IsPullback.pullback_map`, one may take for the second
  the morphism `E ×_Z E ⟶ X ×_Y X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isAbstractBlowupSquare_blowup`: a proper blowup of a
  scheme along an ideal sheaf, with its centre and its exceptional divisor, is an abstract blowup
  square. This covers ideal sheaves of finite type and all ideal sheaves on locally Noetherian
  schemes. `AlgebraicGeometry.Scheme.IdealSheafData.exists_isAbstractBlowupSquare_blowup` is the
  same statement with the centre given by any closed immersion with this ideal sheaf.

## Implementation notes

The structure asks for a proper morphism `f`. The perfection of an abstract blowup square of
schemes of characteristic `p` is therefore not an abstract blowup square in general, since the
perfection of a morphism of finite type is rarely of finite type. Only separatedness and
universal closedness of `f` are used in this file.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 2.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {E X Z Y : Scheme.{u}} {e : E ⟶ X} {q : E ⟶ Z} {f : X ⟶ Y} {i : Z ⟶ Y}

/-- An *abstract blowup square* is a cartesian square with `i : Z ⟶ Y` a closed immersion and
`f : X ⟶ Y` a proper morphism that is an isomorphism over the complement of the image of `i`.
The last condition says that the centre of `f` is contained in the image of `i`. -/
structure IsAbstractBlowupSquare (e : E ⟶ X) (q : E ⟶ Z) (f : X ⟶ Y) (i : Z ⟶ Y) : Prop where
  /-- The square is cartesian: `E` is the fibre product `X ×_Y Z`. -/
  isPullback : IsPullback e q f i
  /-- The morphism `i` is a closed immersion. -/
  isClosedImmersion : IsClosedImmersion i
  /-- The morphism `f` is proper. -/
  isProper : IsProper f
  /-- The morphism `f` is an isomorphism over the complement of the image of `i`. -/
  centre_subset_range : f.centre ⊆ Set.range i

namespace IsAbstractBlowupSquare

/-- The complement of the image of `i` lies in the iso locus of `f`. -/
theorem compl_range_subset_isoLocus (h : IsAbstractBlowupSquare e q f i) :
    (Set.range i)ᶜ ⊆ f.isoLocus := by
  rw [← f.compl_centre]
  exact Set.compl_subset_compl.mpr h.centre_subset_range

/-- In an abstract blowup square, `f` is an isomorphism over every open that does not meet the
image of `i`. -/
theorem isIso_morphismRestrict (h : IsAbstractBlowupSquare e q f i) {U : Y.Opens}
    (hU : Disjoint (U : Set Y) (Set.range i)) : IsIso (f ∣_ U) :=
  f.disjoint_centre_iff.mp (hU.mono_right h.centre_subset_range)

/-- A cartesian square with `i` a closed immersion and `f` proper is an abstract blowup square as
soon as `f` is an isomorphism over one open containing the complement of the image of `i`. -/
theorem of_isIso_morphismRestrict (hp : IsPullback e q f i) [IsClosedImmersion i] [IsProper f]
    {U : Y.Opens} (hU : (Set.range i)ᶜ ⊆ U) [hf : IsIso (f ∣_ U)] :
    IsAbstractBlowupSquare e q f i where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := by
    rw [f.centre_def]
    exact Set.compl_subset_comm.mp (hU.trans (f.le_isoLocus_iff.mpr hf))

/-- A cartesian square with `i` a closed immersion and `f` an isomorphism is an abstract blowup
square. -/
theorem of_isIso (hp : IsPullback e q f i) [IsClosedImmersion i] [IsIso f] :
    IsAbstractBlowupSquare e q f i where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := by simp [f.centre_eq_empty_iff.mpr inferInstance]

/-- If the centre `Z` of an abstract blowup square is empty, then `f` is an isomorphism. -/
theorem isIso_of_isEmpty (h : IsAbstractBlowupSquare e q f i) [IsEmpty Z] : IsIso f := by
  rw [← f.centre_eq_empty_iff]
  exact Set.subset_empty_iff.mp (h.centre_subset_range.trans (Set.range_eq_empty i).subset)

/-- The morphism `e : E ⟶ X` of an abstract blowup square is a closed immersion. -/
theorem isClosedImmersion_fst (h : IsAbstractBlowupSquare e q f i) : IsClosedImmersion e :=
  MorphismProperty.of_isPullback h.isPullback.flip h.isClosedImmersion

/-- The morphism `q : E ⟶ Z` of an abstract blowup square is proper. -/
theorem isProper_snd (h : IsAbstractBlowupSquare e q f i) : IsProper q :=
  MorphismProperty.of_isPullback h.isPullback h.isProper

/-- **Independence of the scheme structure on the centre.** An abstract blowup square remains
one when `Z` is replaced by a closed subscheme of `Y` with the same or a larger underlying set,
and `E` by the corresponding fibre product. -/
theorem of_range_subset (h : IsAbstractBlowupSquare e q f i) {E' Z' : Scheme.{u}} {e' : E' ⟶ X}
    {q' : E' ⟶ Z'} {i' : Z' ⟶ Y} (hp : IsPullback e' q' f i') [IsClosedImmersion i']
    (hr : Set.range i ⊆ Set.range i') : IsAbstractBlowupSquare e' q' f i' where
  isPullback := hp
  isClosedImmersion := inferInstance
  isProper := h.isProper
  centre_subset_range := h.centre_subset_range.trans hr

section BaseChange

variable {E' X' Z' Y' : Scheme.{u}} {e' : E' ⟶ X'} {q' : E' ⟶ Z'} {f' : X' ⟶ Y'} {i' : Z' ⟶ Y'}

/-- **Abstract blowup squares are stable under base change.** If `f'` and `i'` are the base
changes of `f` and `i` along `p : Y' ⟶ Y`, then every cartesian square on `f'` and `i'` is an
abstract blowup square. -/
theorem of_isPullback (h : IsAbstractBlowupSquare e q f i) {p : Y' ⟶ Y} {pX : X' ⟶ X}
    {pZ : Z' ⟶ Z} (hX : IsPullback pX f' f p) (hZ : IsPullback pZ i' i p)
    (hE : IsPullback e' q' f' i') : IsAbstractBlowupSquare e' q' f' i' where
  isPullback := hE
  isClosedImmersion := MorphismProperty.of_isPullback hZ h.isClosedImmersion
  isProper := MorphismProperty.of_isPullback hX h.isProper
  centre_subset_range := by
    intro y hy
    by_contra hyi
    refine f'.mem_isoLocus_iff_notMem_centre.mp
      (f.preimage_isoLocus_le_of_isPullback hX.flip (h.compl_range_subset_isoLocus ?_)) hy
    rintro ⟨z, hz⟩
    obtain ⟨z', -, hz'⟩ := Scheme.exists_preimage_of_isPullback hZ z y hz
    exact hyi ⟨z', hz'⟩

/-- The base change of an abstract blowup square along a morphism `p : Y' ⟶ Y`, formed with the
chosen fibre products. -/
theorem pullback (h : IsAbstractBlowupSquare e q f i) (p : Y' ⟶ Y) :
    IsAbstractBlowupSquare (pullback.fst (pullback.snd f p) (pullback.snd i p))
      (pullback.snd (pullback.snd f p) (pullback.snd i p)) (pullback.snd f p)
      (pullback.snd i p) :=
  h.of_isPullback (.of_hasPullback f p) (.of_hasPullback i p) (.of_hasPullback _ _)

/-- The restriction of an abstract blowup square to an open of its base. -/
theorem restrict (h : IsAbstractBlowupSquare e q f i) (U : Y.Opens) :
    IsAbstractBlowupSquare (e ∣_ f ⁻¹ᵁ U)
      (q.resLE (i ⁻¹ᵁ U) (e ⁻¹ᵁ f ⁻¹ᵁ U)
        (by rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.isPullback.w]))
      (f ∣_ U) (i ∣_ U) := by
  have he : e ⁻¹ᵁ f ⁻¹ᵁ U = e ⁻¹ᵁ f ⁻¹ᵁ U ⊓ q ⁻¹ᵁ i ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.isPullback.w, inf_idem]
  have hr := Scheme.Hom.isPullback_resLE h.isPullback (US := U) (UT := i ⁻¹ᵁ U)
    (UX := f ⁻¹ᵁ U) le_rfl le_rfl he
  simp only [Scheme.Hom.resLE_eq_morphismRestrict] at hr
  exact h.of_isPullback (isPullback_morphismRestrict f U).flip
    (isPullback_morphismRestrict i U).flip hr

/-- The restriction over an open `V` of the base of an abstract blowup square whose exceptional
divisor is the closed subscheme of an ideal sheaf `J` is an abstract blowup square whose
exceptional divisor is the closed subscheme of the restriction of `J`. Compare
`AlgebraicGeometry.IsAbstractBlowupSquare.restrict`, where the exceptional divisor of the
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

end BaseChange

/-- **The morphisms `f` and `i` of an abstract blowup square are jointly surjective.** -/
theorem mem_range_or_mem_range (h : IsAbstractBlowupSquare e q f i) (y : Y) :
    y ∈ Set.range f ∨ y ∈ Set.range i := by
  by_cases hy : y ∈ Set.range i
  · exact .inr hy
  · obtain ⟨x, hx, -⟩ := f.existsUnique_apply_eq_of_isIso_morphismRestrict f.isoLocus
      (h.compl_range_subset_isoLocus hy)
    exact .inl ⟨x, hx⟩

section Diagonal

variable {P W : Scheme.{u}} {p₁ p₂ : P ⟶ X} {δ : X ⟶ P} {w : W ⟶ P} {z : W ⟶ Z}

/-- For any fibre product `P` of `f` with itself, with first projection `p₁`, every section of
`p₁`, for instance the diagonal `X ⟶ P`, is a closed immersion: `p₁` is separated, as a base
change of `f`. -/
theorem isClosedImmersion_of_comp_eq_id (h : IsAbstractBlowupSquare e q f i)
    (hP : IsPullback p₁ p₂ f f) (h₁ : δ ≫ p₁ = 𝟙 X) : IsClosedImmersion δ := by
  have := h.isProper
  have : IsSeparated p₁ := MorphismProperty.of_isPullback hP.flip inferInstance
  exact δ.isClosedImmersion_of_comp_eq_id h₁

/-- For any morphism `g : P ⟶ Y`, the base change `P ×_Y Z ⟶ P` of the centre of an abstract
blowup square is a closed immersion. -/
theorem isClosedImmersion_of_isPullback (h : IsAbstractBlowupSquare e q f i) {g : P ⟶ Y}
    (hW : IsPullback w z g i) : IsClosedImmersion w :=
  MorphismProperty.of_isPullback hW.flip h.isClosedImmersion

/-- **The fibre product `X ×_Y X` of an abstract blowup square is covered by the diagonal and by
the part over the centre.** For any fibre product `P` of `f` with itself, with projections `p₁`
and `p₂`, every point of `P` lies in the image of a section `δ` of `p₁`, for instance the
diagonal, or in the image of the base change `w : P ×_Y Z ⟶ P` of `i`. -/
theorem mem_range_or_mem_range_of_isPullback (h : IsAbstractBlowupSquare e q f i)
    (hP : IsPullback p₁ p₂ f f) (h₁ : δ ≫ p₁ = 𝟙 X) (hW : IsPullback w z (p₁ ≫ f) i) (c : P) :
    c ∈ Set.range δ ∨ c ∈ Set.range w := by
  by_cases hc : (p₁ ≫ f) c ∈ Set.range i
  · obtain ⟨t, ht⟩ := hc
    obtain ⟨c', hc', -⟩ := Scheme.exists_preimage_of_isPullback hW c t ht.symm
    exact .inr ⟨c', hc'⟩
  · -- over the iso locus of `f` the projection `p₁` is an isomorphism, hence injective
    have hmem (c' : P) (hc' : p₁ c' = p₁ c) : p₁ c' ∈ p₁.isoLocus := by
      rw [hc']
      exact f.preimage_isoLocus_le_of_isPullback hP (h.compl_range_subset_isoLocus hc)
    have hδ : p₁ (δ (p₁ c)) = p₁ c := by
      rw [← Scheme.Hom.comp_apply, h₁]
      rfl
    exact .inl ⟨p₁ c, p₁.injOn_preimage_isoLocus (hmem _ hδ) (hmem c rfl) hδ⟩

end Diagonal

end IsAbstractBlowupSquare

namespace Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **The blowup square is an abstract blowup square.** For an ideal sheaf `I` on a scheme `X`
whose blowup `Bl_I X ⟶ X` is proper, the blowup, the closed immersion `V(I) ⟶ X` and the
exceptional divisor `V(I 𝒪_{Bl_I X})` form an abstract blowup square. The blowup is proper when
`I` is of finite type (`isProper_blowupToBase`), in particular for every ideal sheaf on a locally
Noetherian scheme. -/
theorem isAbstractBlowupSquare_blowup [IsProper I.blowupToBase] :
    IsAbstractBlowupSquare (I.comap I.blowupToBase).subschemeι
      (subschemeMap (I.comap I.blowupToBase) I I.blowupToBase (I.le_map_comap I.blowupToBase))
      I.blowupToBase I.subschemeι where
  isPullback := I.isPullback_comap_subschemeι I.blowupToBase
  isClosedImmersion := inferInstance
  isProper := inferInstance
  centre_subset_range := by
    rw [range_subschemeι, ← Set.disjoint_compl_left_iff_subset]
    exact I.blowupToBase.disjoint_centre_iff.mpr I.isIso_blowupToBase_restrict_compl_support

/-- **The blowup square, for a closed immersion.** Let `j : Z ⟶ X` be a closed immersion with ideal
sheaf `I` whose blowup `Bl_I X ⟶ X` is proper. Then the blowup, `j` and the exceptional divisor
`V(I 𝒪_{Bl_I X})` form an abstract blowup square. -/
theorem exists_isAbstractBlowupSquare_blowup [IsProper I.blowupToBase] {Z : Scheme.{u}}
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
  refine ⟨_, j.ker.isAbstractBlowupSquare_blowup.of_range_subset hE ?_⟩
  rw [← hι, Hom.comp_base, TopCat.coe_comp]
  exact Set.range_comp_subset_range _ _

end Scheme.IdealSheafData

end AlgebraicGeometry
