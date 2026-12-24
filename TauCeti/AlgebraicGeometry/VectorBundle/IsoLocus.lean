/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.LocalTrivialization

/-!
# The isomorphism locus of a map of finite locally free sheaves

Let `σ : M ⟶ N` be a morphism of modules on a scheme `X`. The *isomorphism locus* of `σ`
(`AlgebraicGeometry.Scheme.Modules.Hom.isoLocus`) is the largest open subset of `X` over which `σ`
is an isomorphism. The pullback of `σ` along any morphism of schemes landing in the isomorphism
locus is an isomorphism.

For a morphism `σ : E ⟶ F` of finite locally free sheaves the converse holds, so the isomorphism
locus governs all pullbacks of `σ`: for a morphism of schemes `g : T ⟶ X`, the pullback `g^* σ` is
an isomorphism if and only if `g` maps `T` into the isomorphism locus
(`FiniteLocallyFreeSheaf.isIso_pullback_map_iff_range_subset_isoLocus`). The converse fails for
general modules: on the affine line with coordinate `x`, the quotient map `𝒪 ⟶ 𝒪 / x 𝒪` has empty
isomorphism locus, although its pullback to the origin is an isomorphism.

The proof is by coordinates. Locally on `X` both sheaves are free, so `σ` is given by a matrix `A`
of functions (`FiniteLocallyFreeSheaf.freeMatrixHom_bijective`). If some pullback of `σ` to a
nonempty scheme is an isomorphism, the matrix is square
(`FiniteLocallyFreeSheaf.nonempty_equiv_of_isIso_freeMatrixHom`), and then the pullback of `σ`
along `g` is an isomorphism exactly when `g` lands in the nonvanishing locus of the determinant
of `A` (`FiniteLocallyFreeSheaf.isIso_pullback_map_freeMatrixHom_hom_iff_range_subset`). So a
pullback of `σ` that is an isomorphism at a point forces `σ` to be an isomorphism near the image
of that point (`FiniteLocallyFreeSheaf.exists_opens_isIso_pullback_ι_map`).

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Hom.isoLocus`: the isomorphism locus of a morphism of
  modules;
* `AlgebraicGeometry.Scheme.Modules.Hom.isIso_pullback_map_of_range_subset_isoLocus`: pullbacks
  along morphisms landing in the isomorphism locus are isomorphisms;
* `AlgebraicGeometry.Scheme.Modules.Hom.isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen`:
  for a closed morphism `f : X ⟶ Y`, the points of `Y` whose fibre lies in the isomorphism locus
  form an open subset, and pullbacks along morphisms lying over it are isomorphisms;
* `AlgebraicGeometry.Scheme.Modules.Hom.isoLocus_eq_top_iff`: the isomorphism locus of `σ` is `X`
  if and only if `σ` is an isomorphism;
* `FiniteLocallyFreeSheaf.freeMatrixHom_bijective`: every morphism of finite free sheaves is the
  morphism of a unique matrix;
* `FiniteLocallyFreeSheaf.isIso_freeMatrixHom_iff_isUnit_det`: the morphism of a square matrix is
  an isomorphism if and only if the determinant of the matrix is a unit;
* `FiniteLocallyFreeSheaf.isIso_pullback_map_iff_range_subset_isoLocus`: a pullback of a morphism
  `σ` of finite locally free sheaves is an isomorphism if and only if the morphism pulled back
  along lands in the isomorphism locus of `σ`;
* `FiniteLocallyFreeSheaf.isIso_of_isIso_pullback_map_of_surjective`: a morphism of finite locally
  free sheaves is an isomorphism if its pullback along a surjective morphism is one.
-/

public section

open CategoryTheory Limits Matrix TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- A function on an open subset of a scheme is a unit if and only if it vanishes nowhere on that
open subset. -/
theorem isUnit_iff_basicOpen_eq {X : Scheme.{u}} {U : X.Opens} (s : Γ(X, U)) :
    IsUnit s ↔ X.basicOpen s = U :=
  ⟨X.basicOpen_of_isUnit, fun h ↦ X.toRingedSpace.isUnit_of_isUnit_germ U s fun x hx ↦
    (X.mem_basicOpen s x hx).mp (h.ge hx)⟩

namespace Modules

variable {X Y Z : Scheme.{u}} {M N : X.Modules}

/-- Pulling back a morphism of modules along a composite gives an isomorphism if and only if
pulling it back successively does. -/
theorem isIso_pullback_map_comp_iff (f : Z ⟶ Y) (g : Y ⟶ X) (σ : M ⟶ N) :
    IsIso ((pullback (f ≫ g)).map σ) ↔ IsIso ((pullback f).map ((pullback g).map σ)) :=
  (NatIso.isIso_map_iff (pullbackComp f g) σ).symm

/-- If the pullback of a morphism of modules along `g` is an isomorphism, so is its pullback along
any morphism factoring through `g`. -/
theorem isIso_pullback_map_comp (f : Z ⟶ Y) (g : Y ⟶ X) (σ : M ⟶ N)
    [IsIso ((pullback g).map σ)] : IsIso ((pullback (f ≫ g)).map σ) :=
  (isIso_pullback_map_comp_iff f g σ).mpr inferInstance

namespace Hom

/-- The isomorphism locus of a morphism of modules `σ` on a scheme `X`: the largest open subset
of `X` over which `σ` is an isomorphism. -/
def isoLocus (σ : M ⟶ N) : X.Opens :=
  sSup {U | IsIso ((pullback U.ι).map σ)}

/-- A point lies in the isomorphism locus of `σ` if and only if `σ` is an isomorphism over an
open neighbourhood of it. -/
theorem mem_isoLocus_iff {σ : M ⟶ N} {x : X} :
    x ∈ σ.isoLocus ↔ ∃ U : X.Opens, x ∈ U ∧ IsIso ((pullback U.ι).map σ) :=
  Opens.mem_sSup.trans ⟨fun ⟨U, h, hx⟩ ↦ ⟨U, hx, h⟩, fun ⟨U, hx, h⟩ ↦ ⟨U, h, hx⟩⟩

/-- The pullback of a morphism of modules along a morphism of schemes landing in its isomorphism
locus is an isomorphism. -/
theorem isIso_pullback_map_of_range_subset_isoLocus (σ : M ⟶ N) (g : Y ⟶ X)
    (h : Set.range g ⊆ σ.isoLocus) : IsIso ((pullback g).map σ) := by
  choose U hU hiso using fun y : Y ↦ mem_isoLocus_iff.mp (h ⟨y, rfl⟩)
  refine (isIso_iff_of_isOpenCover (U := fun y ↦ g ⁻¹ᵁ U y)
    (.mk <| top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hU y⟩) _).mpr fun y ↦ ?_
  have := hiso y
  rw [← isIso_pullback_map_comp_iff, ← morphismRestrict_ι]
  exact isIso_pullback_map_comp _ _ σ

/-- For a closed morphism `f : X ⟶ Y` and a morphism of modules `σ` on `X`, the pullback of `σ`
along a morphism lying over the open subset of `Y` of the points whose fibre lies in the
isomorphism locus of `σ` is an isomorphism. -/
theorem isIso_pullback_map_of_range_comp_subset_fiberSubsetOpen (σ : M ⟶ N)
    (f : X ⟶ Y) [UniversallyClosed f] (g : Z ⟶ X)
    (h : Set.range (g ≫ f) ⊆ f.fiberSubsetOpen σ.isoLocus) : IsIso ((pullback g).map σ) :=
  isIso_pullback_map_of_range_subset_isoLocus σ g <| by
    rintro _ ⟨t, rfl⟩
    exact (f.mem_fiberSubsetOpen _ _).mp (h ⟨t, rfl⟩) (g t) rfl

/-- A morphism of modules is an isomorphism over its isomorphism locus. -/
instance isIso_pullback_isoLocus_ι_map (σ : M ⟶ N) : IsIso ((pullback σ.isoLocus.ι).map σ) :=
  isIso_pullback_map_of_range_subset_isoLocus σ _ σ.isoLocus.range_ι.subset

/-- An open subset lies in the isomorphism locus of `σ` if and only if `σ` is an isomorphism
over it. -/
theorem le_isoLocus_iff {σ : M ⟶ N} {U : X.Opens} :
    U ≤ σ.isoLocus ↔ IsIso ((pullback U.ι).map σ) :=
  ⟨fun h ↦ isIso_pullback_map_of_range_subset_isoLocus σ _ (U.range_ι.subset.trans h),
    fun h ↦ le_sSup h⟩

/-- The isomorphism locus of `σ` is the whole scheme if and only if `σ` is an isomorphism. -/
@[simp]
theorem isoLocus_eq_top_iff {σ : M ⟶ N} : σ.isoLocus = ⊤ ↔ IsIso σ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ top_le_iff.mp (le_isoLocus_iff.mpr inferInstance)⟩
  have := isIso_pullback_map_of_range_subset_isoLocus σ (𝟙 X) (h ▸ Set.subset_univ _)
  exact (NatIso.isIso_map_iff (pullbackId X) σ).mp this

end Hom

end Modules

end AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

variable {X : Scheme.{u}}

section Matrix

variable {I J : Type u} [Fintype I] [Fintype J]

/-- Every morphism of finite free sheaves `𝒪_X^I ⟶ 𝒪_X^J` is the morphism of a unique matrix. -/
theorem freeMatrixHom_bijective :
    Function.Bijective (freeMatrixHom : Matrix J I Γ(X, ⊤) → (free X I ⟶ free X J)) := by
  refine ⟨fun A B h ↦ ?_, fun f ↦ ?_⟩
  · ext j i
    exact congrFun ((unitHomFreeEquiv X J).symm.injective ((ιFree_freeMatrixHom A i).symm.trans
      ((congrArg (fun f ↦ SheafOfModules.ιFree i ≫ f.hom) h).trans (ιFree_freeMatrixHom B i)))) j
  · exact ⟨fun j i ↦ unitHomFreeEquiv X J (SheafOfModules.ιFree i ≫ f.hom) j,
      free_hom_ext fun i ↦ (ιFree_freeMatrixHom _ i).trans
        ((unitHomFreeEquiv X J).symm_apply_apply _)⟩

/-- The morphism of free sheaves with matrix `A` is an isomorphism if and only if `A` has a
two-sided inverse. -/
theorem isIso_freeMatrixHom_iff [DecidableEq I] [DecidableEq J] (A : Matrix J I Γ(X, ⊤)) :
    IsIso (freeMatrixHom A) ↔ ∃ B : Matrix I J Γ(X, ⊤), A * B = 1 ∧ B * A = 1 := by
  refine ⟨fun _ ↦ ?_, fun ⟨B, hAB, hBA⟩ ↦ ⟨freeMatrixHom B, ?_, ?_⟩⟩
  · obtain ⟨B, hB⟩ := freeMatrixHom_bijective.2 (inv (freeMatrixHom A))
    refine ⟨B, freeMatrixHom_bijective.1 ?_, freeMatrixHom_bijective.1 ?_⟩
    · rw [freeMatrixHom_mul, hB, IsIso.inv_hom_id, freeMatrixHom_one]
    · rw [freeMatrixHom_mul, hB, IsIso.hom_inv_id, freeMatrixHom_one]
  · rw [← freeMatrixHom_mul, hBA, freeMatrixHom_one]
  · rw [← freeMatrixHom_mul, hAB, freeMatrixHom_one]

/-- For index types identified by `e`, the morphism of free sheaves with matrix `A` is an
isomorphism if and only if the determinant of `A` is a unit. -/
theorem isIso_freeMatrixHom_iff_isUnit_det [DecidableEq J] (A : Matrix J I Γ(X, ⊤))
    (e : J ≃ I) : IsIso (freeMatrixHom A) ↔ IsUnit (A.submatrix id e).det := by
  classical
  obtain ⟨C, rfl⟩ : ∃ C : Matrix J J Γ(X, ⊤), A = C.submatrix id e.symm :=
    ⟨A.submatrix id e, by simp⟩
  have hC : (C.submatrix id e.symm).submatrix id e = C := by simp
  rw [isIso_freeMatrixHom_iff, hC]
  refine ⟨fun ⟨B, hAB, _⟩ ↦ isUnit_det_of_right_inverse (B := B.submatrix e id) ?_,
    fun h ↦ ⟨C⁻¹.submatrix e.symm id, ?_, ?_⟩⟩
  · rw [← hC, submatrix_mul_equiv, hAB, submatrix_id_id]
  · rw [submatrix_mul_equiv, mul_nonsing_inv _ h, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, nonsing_inv_mul _ h,
      submatrix_one_equiv]

/-- On a nonempty scheme, an isomorphism of finite free sheaves `𝒪_X^I ≅ 𝒪_X^J` forces the index
types to have the same cardinality. -/
theorem nonempty_equiv_of_isIso_freeMatrixHom [Nonempty X] (A : Matrix J I Γ(X, ⊤))
    [IsIso (freeMatrixHom A)] : Nonempty (J ≃ I) := by
  classical
  obtain ⟨B, hAB, hBA⟩ := (isIso_freeMatrixHom_iff A).mp inferInstance
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  exact Fintype.card_eq.mp (square_of_invertible A B hAB hBA)

variable {Y : Scheme.{u}}

/-- The pullback of the morphism of free sheaves with matrix `A` along `f` is an isomorphism if
and only if the morphism with the pulled back matrix is. -/
theorem isIso_pullback_map_freeMatrixHom_hom_iff (f : Y ⟶ X) (A : Matrix J I Γ(X, ⊤)) :
    IsIso ((Scheme.Modules.pullback f).map (freeMatrixHom A).hom) ↔
      IsIso (freeMatrixHom (A.map f.appTop)) := by
  rw [← ObjectProperty.isIso_hom_iff]
  exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I)
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom J)
      (pullback_map_freeMatrixHom_comp_pullbackObjFreeIso_hom f A).symm)

/-- **The isomorphism locus of a matrix.** For index types identified by `e`, the pullback along
`f` of the morphism of free sheaves with matrix `A` is an isomorphism if and only if `f` lands in
the nonvanishing locus of the determinant of `A`. -/
theorem isIso_pullback_map_freeMatrixHom_hom_iff_range_subset [DecidableEq J] (f : Y ⟶ X)
    (A : Matrix J I Γ(X, ⊤)) (e : J ≃ I) :
    IsIso ((Scheme.Modules.pullback f).map (freeMatrixHom A).hom) ↔
      Set.range f ⊆ X.basicOpen (A.submatrix id e).det := by
  rw [isIso_pullback_map_freeMatrixHom_hom_iff, isIso_freeMatrixHom_iff_isUnit_det _ e,
    submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Scheme.isUnit_iff_basicOpen_eq,
    ← Scheme.preimage_basicOpen_top, Set.range_subset_iff]
  exact ⟨fun h y ↦ h.ge (Opens.mem_top y), fun h ↦ top_unique fun y _ ↦ h y⟩

end Matrix

section IsoLocus

/-- Two finite locally free sheaves are simultaneously free on an open neighbourhood of any
point. -/
theorem exists_opens_iso_free_and_iso_free (E F : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ (I J : Type u) (_ : Finite I) (_ : Finite J),
      Nonempty ((Scheme.Modules.pullback U.ι).obj E.obj ≅ (free U I).obj) ∧
        Nonempty ((Scheme.Modules.pullback U.ι).obj F.obj ≅ (free U J).obj) := by
  obtain ⟨U₁, -, hx₁, I, hI, ⟨e₁⟩⟩ := exists_isAffineOpen_mem_pullback_iso_free E.property x
  obtain ⟨U₂, -, hx₂, J, hJ, ⟨e₂⟩⟩ := exists_isAffineOpen_mem_pullback_iso_free F.property x
  exact ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, I, J, hI, hJ,
    nonempty_pullback_iso_free_of_range_subset e₁ _
      ((Scheme.Opens.range_ι _).trans_subset inf_le_left),
    nonempty_pullback_iso_free_of_range_subset e₂ _
      ((Scheme.Opens.range_ι _).trans_subset inf_le_right)⟩

variable {T : Scheme.{u}}

/-- If some pullback of a morphism of finite free sheaves is an isomorphism at a point, the
morphism is an isomorphism over an open neighbourhood of the image of that point. -/
private theorem exists_opens_isIso_pullback_ι_map_free {I J : Type u} [Finite I] [Finite J]
    (σ : (free X I).obj ⟶ (free X J).obj) (g : T ⟶ X)
    [IsIso ((Scheme.Modules.pullback g).map σ)] (t : T) :
    ∃ U : X.Opens, g t ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map σ) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  obtain ⟨A, rfl⟩ : ∃ A : Matrix J I Γ(X, ⊤), (freeMatrixHom A).hom = σ :=
    let ⟨A, hA⟩ := freeMatrixHom_bijective.2 (ObjectProperty.homMk σ)
    ⟨A, congrArg (·.hom) hA⟩
  have : Nonempty T := ⟨t⟩
  have := (isIso_pullback_map_freeMatrixHom_hom_iff g A).mp inferInstance
  obtain ⟨e⟩ := nonempty_equiv_of_isIso_freeMatrixHom (A.map g.appTop)
  exact ⟨X.basicOpen (A.submatrix id e).det,
    (isIso_pullback_map_freeMatrixHom_hom_iff_range_subset g A e).mp inferInstance ⟨t, rfl⟩,
    (isIso_pullback_map_freeMatrixHom_hom_iff_range_subset _ A e).mpr
      (Scheme.Opens.range_ι _).subset⟩

variable {E F : FiniteLocallyFreeSheaf X} (σ : E.obj ⟶ F.obj)

/-- If some pullback of a morphism of finite locally free sheaves is an isomorphism at a point,
the morphism is an isomorphism over an open neighbourhood of the image of that point. -/
theorem exists_opens_isIso_pullback_ι_map (g : T ⟶ X)
    [IsIso ((Scheme.Modules.pullback g).map σ)] (t : T) :
    ∃ U : X.Opens, g t ∈ U ∧ IsIso ((Scheme.Modules.pullback U.ι).map σ) := by
  obtain ⟨U, hU, I, J, _, _, ⟨eE⟩, ⟨eF⟩⟩ := exists_opens_iso_free_and_iso_free E F (g t)
  -- In the coordinates `eE` and `eF`, the restriction of `σ` to `U` is a morphism `τ` of free
  -- sheaves, with the same pullbacks up to isomorphism.
  let τ : (free U I).obj ⟶ (free U J).obj :=
    eE.inv ≫ (Scheme.Modules.pullback U.ι).map σ ≫ eF.hom
  have hτ {Z : Scheme.{u}} (j : Z ⟶ U) : IsIso ((Scheme.Modules.pullback j).map τ) ↔
      IsIso ((Scheme.Modules.pullback (j ≫ U.ι)).map σ) := by
    rw [isIso_pullback_map_comp_iff, Functor.map_comp, Functor.map_comp, isIso_comp_left_iff,
      isIso_comp_right_iff]
  have : IsIso ((Scheme.Modules.pullback (g ∣_ U)).map τ) := by
    rw [hτ, morphismRestrict_ι]
    exact isIso_pullback_map_comp _ g σ
  obtain ⟨U', hU', h'⟩ := exists_opens_isIso_pullback_ι_map_free τ (g ∣_ U) ⟨t, hU⟩
  have := (hτ U'.ι).mp h'
  refine ⟨(U'.ι ≫ U.ι).opensRange, ⟨⟨_, hU'⟩, morphismRestrict_base_coe g U ⟨t, hU⟩⟩, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp]
  exact isIso_pullback_map_comp _ _ σ

/-- If the pullback of a morphism `σ` of finite locally free sheaves along `g` is an isomorphism,
then `g` lands in the isomorphism locus of `σ`. -/
theorem range_subset_isoLocus_of_isIso_pullback_map (g : T ⟶ X)
    [IsIso ((Scheme.Modules.pullback g).map σ)] : Set.range g ⊆ σ.isoLocus := by
  rintro _ ⟨t, rfl⟩
  exact Hom.mem_isoLocus_iff.mpr (exists_opens_isIso_pullback_ι_map σ g t)

/-- **The isomorphism locus of a morphism of finite locally free sheaves.** The pullback of a
morphism `σ` of finite locally free sheaves along a morphism of schemes `g` is an isomorphism if
and only if `g` lands in the isomorphism locus of `σ`. -/
theorem isIso_pullback_map_iff_range_subset_isoLocus (g : T ⟶ X) :
    IsIso ((Scheme.Modules.pullback g).map σ) ↔ Set.range g ⊆ σ.isoLocus :=
  ⟨fun _ ↦ range_subset_isoLocus_of_isIso_pullback_map σ g,
    Hom.isIso_pullback_map_of_range_subset_isoLocus σ g⟩

variable {S : Scheme.{u}}

/-- A point of the base whose fibre lies in the image of a morphism along which the pullback of
a morphism `σ` of finite locally free sheaves is an isomorphism, lies in the open subset of the
base of the points whose fibre lies in the isomorphism locus of `σ`. -/
theorem mem_fiberSubsetOpen_isoLocus_of_isIso_pullback_map (f : X ⟶ S) [UniversallyClosed f]
    (g : T ⟶ X) [IsIso ((Scheme.Modules.pullback g).map σ)] {s : S}
    (hs : f ⁻¹' {s} ⊆ Set.range g) : s ∈ f.fiberSubsetOpen σ.isoLocus :=
  (f.mem_fiberSubsetOpen _ s).mpr fun _ hx ↦
    range_subset_isoLocus_of_isIso_pullback_map σ g (hs hx)

/-- A morphism of finite locally free sheaves whose pullback along a surjective morphism is an
isomorphism is an isomorphism. -/
theorem isIso_of_isIso_pullback_map_of_surjective (g : T ⟶ X) [Surjective g]
    [IsIso ((Scheme.Modules.pullback g).map σ)] : IsIso σ := by
  refine Hom.isoLocus_eq_top_iff.mp (top_unique fun x _ ↦ ?_)
  exact range_subset_isoLocus_of_isIso_pullback_map σ g (g.surjective x)

end IsoLocus

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
