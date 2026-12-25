/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.HomGluing

import TauCeti.RingTheory.Perfect.PointModule.Pow

/-!
# Gluing sections of Cartesian modules

Let `M` be a Cartesian module with flat values, for instance a vector bundle, on a functor `F` from
perfect rings in which `p = 0` to types. Let `x i ∈ F(A i)` be points which cover `F` for the
v-topology (`TauCeti.PointModule.IsVCovering`). Then a section of `M` is the same as a family of
elements `s i` of the values `M_{x i}` whose images agree over every perfect field over which the
pullbacks of two of the points `x i` coincide. So the sections of a vector bundle on a Witt vector
affine Schubert variety are glued from sections over a resolution and over a smaller Schubert
variety.

A section of `M` is a morphism from the unit module to `M`, so this is the gluing of morphisms of
`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_isVCovering`.

## Main results

* `TauCeti.PointModule.restrict_restrict_id_eval`: the transition maps on the values of a section of
  a pullback, read at any point which is equal to the image point.
* `TauCeti.PointModule.IsCartesian.existsUnique_section_of_isVCovering`: sections of Cartesian
  modules with flat values are glued along v-covering families of points.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti.PointModule

variable {p : ℕ} {F H : PerfAlg.{u} p ⥤ Type u} {A B : PerfAlg.{u} p}
  {M : PointModule F}

/-- Let `s` be a section of the pullback of `M` along `η : F ⟶ H`, and let `x` be the image of
`c ∈ F(A)`. The image of `s c ∈ M_x` under the transition map along `g : A ⟶ B` is the value of `s`
at the image of `c` in `F(B)`. The points `x` and `y` are variables, because the values of two
sections are compared at points which are equal but not by definition. -/
theorem restrict_restrict_id_eval {M : PointModule H} {η : F ⟶ H}
    (s : ((pullback η).obj M).sections) (g : A ⟶ B) (c : F.obj A) {x : H.obj A} {y : H.obj B}
    (h : H.map (𝟙 A) (η.app A c) = x) (hy : H.map g x = y)
    (h' : H.map (𝟙 B) (η.app B (F.map g c)) = y) :
    M.restrict g hy (M.restrict (𝟙 A) h (eval s c)) = M.restrict (𝟙 B) h' (eval s (F.map g c)) :=
  (M.restrict_restrict_eq_of_comp_eq (by simp) h hy (η.naturality_apply g c).symm h' _).trans
    (congrArg (M.restrict (𝟙 B) h')
      ((restrict_pullback η M g rfl (eval s c)).symm.trans (restrict_eval s g rfl)))

/-- A linear map `φ` from the unit module to `M`, at a point `z` under `x`, extends the map
`1 ↦ s` at `x` if and only if it sends `1` to the image of `s`. -/
private theorem forall_restrict_toSpanSingleton_eq_iff {K : PerfAlg.{u} p} {x : F.obj A}
    {z : F.obj K} (a : A ⟶ K) (h : F.map a x = z) (s : M.value x) (φ : K.obj →ₗ[K.obj] M.value z) :
    (∀ v, φ ((𝟙_ (PointModule F)).restrict a h v) =
      M.restrict a h (LinearMap.toSpanSingleton A.obj (M.value x) s v)) ↔
        φ 1 = M.restrict a h s := by
  have hφ (v : A.obj) : φ ((𝟙_ (PointModule F)).restrict a h v) = a.hom.hom v • φ 1 :=
    (congrArg φ ((restrict_unit a h v).trans (mul_one (a.hom.hom v)).symm)).trans (map_smul φ _ _)
  refine ⟨fun H ↦ ?_, fun H v ↦ (hφ v).trans ?_⟩
  · refine Eq.trans ?_ ((H (1 : A.obj)).trans (congrArg _ (one_smul _ _)))
    exact (congrArg φ ((restrict_unit a h 1).trans (map_one a.hom.hom))).symm
  · exact (congrArg _ H).trans (M.restrict_smul a h v s).symm

/-- **Sections of Cartesian modules glue along v-covering families of points.** Let `M` be a
Cartesian module on `F` with flat values, and let `x i` be a v-covering family of points of `F`.
Elements `s i ∈ M_{x i}` are the values of a unique section of `M`, if their images agree over every
perfect field over which the pullbacks of two of the points coincide. -/
theorem IsCartesian.existsUnique_section_of_isVCovering [Fact p.Prime]
    [∀ (A : PerfAlg.{u} p) (x : F.obj A), Module.Flat A.obj (M.value x)] (hM : M.IsCartesian)
    {ι : Type*} {A : ι → PerfAlg.{u} p} {x : ∀ i, F.obj (A i)} (hx : IsVCovering x)
    (s : ∀ i, M.value (x i))
    (hs : ∀ (i j : ι) (K : PerfAlg.{u} p) (_ : IsField K.obj) (a : A i ⟶ K) (b : A j ⟶ K)
      (z : F.obj K) (ha : F.map a (x i) = z) (hb : F.map b (x j) = z),
      M.restrict a ha (s i) = M.restrict b hb (s j)) :
    ∃! w : M.sections, ∀ i, eval w (x i) = s i := by
  -- The section is the image of `1` under the glued morphism from the unit module.
  obtain ⟨φ, hφ, -⟩ := isCartesian_unit.existsUnique_hom_of_isVCovering hx hM
    (fun i ↦ LinearMap.toSpanSingleton (A i).obj (M.value (x i)) (s i))
    fun i j K hK a b z ha hb φ hφ ↦ (forall_restrict_toSpanSingleton_eq_iff b hb (s j) φ).mpr
      (((forall_restrict_toSpanSingleton_eq_iff a ha (s i) φ).mp hφ).trans
        (hs i j K hK a b z ha hb))
  let one : (𝟙_ (PointModule F)).sections :=
    mkSection (fun A _ ↦ (1 : A.obj)) fun _ _ f _ _ h ↦
      (restrict_unit f h 1).trans (map_one f.hom.hom)
  have hφ' (i : ι) : eval (mapSection φ one) (x i) = s i :=
    (eval_mapSection φ one (x i)).trans <|
      (congrArg (appAt φ (x i)) (eval_mkSection _ _ (x i))).trans <|
        (hφ i (1 : (A i).obj)).trans (one_smul _ _)
  refine ⟨mapSection φ one, hφ', fun w hw ↦ sections_ext fun B y ↦ ?_⟩
  -- On a v-cover of `B`, the values of a section are those over the points `x i`.
  obtain ⟨κ, _, C, f, hf, hC⟩ := isVCovering_iff.mp hx y
  refine (hM.isDescentFamily_of_isVCover y f hf).eq_of_restrict_eq (𝟙 B) (z := y) (by simp)
    fun k L g c z hz e ↦ ?_
  obtain ⟨i, a, ha⟩ := hC k
  have hz' : F.map (a ≫ c) (x i) = z := by
    rw [F.map_comp_apply, ha, ← F.map_comp_apply, ← e, Category.id_comp, hz]
  rw [restrict_eval, restrict_eval, ← restrict_eval _ (a ≫ c) hz', ← restrict_eval _ (a ≫ c) hz',
    hw, hφ']

end TauCeti.PointModule
