/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful
public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.HornThickening.Gluing
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Simplicial nerves of functors that are locally trivial fibrations

Let `F : C ⥤ D` be a simplicial functor all of whose maps of mapping simplicial sets
`C(x, y) ⟶ D(F x, F y)` are trivial fibrations. We show that the map `N(F) : N(C) ⟶ N(D)` of
simplicial nerves has the right lifting property against the inclusions `∂Δ[n + 1] ⟶ Δ[n + 1]`
(`CategoryTheory.SimplicialNerve.exists_lift_boundary`). So `N(F)` is a trivial fibration if and
only if `F` is surjective on objects. If `C` and `D` are locally Kan, then `N(F)` is a fully
faithful functor of quasicategories
(`CategoryTheory.SimplicialNerve.isFullyFaithful_simplicialNerveMap`).

A simplicial functor out of `C[∂Δ^{n+2}]` is glued from its faces, and it differs from one out of
`C[Δ^{n+2}]` only in the mapping simplicial set from the first to the last vertex. So the lifting
problem reduces to one against `C(x, y) ⟶ D(F x, F y)`
(`TauCeti.HornThickening.exists_extension_of_boundary`).

## References

* J. Lurie, *Higher Topos Theory*, §§1.1.5 and 2.2.5, and the proof of Proposition 1.1.5.10.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite Simplicial SSet

universe v u

/-- A map of quasicategories with the right lifting property against the inclusions
`∂Δ[n + 1] ⟶ Δ[n + 1]` is the composite of a trivial fibration and the inclusion of a full
subcategory. So it induces weak homotopy equivalences of mapping spaces. -/
theorem SSet.isWeakHomotopyEquivalence_rightMappingSpace_map_of_forall_boundary_succ
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (ρ : A ⟶ B)
    (hρ : ∀ (n : ℕ) (t : (∂Δ[n + 1] : SSet.{u}) ⟶ A) (b : Δ[n + 1] ⟶ B),
      t ≫ ρ = ∂Δ[n + 1].ι ≫ b → ∃ l : Δ[n + 1] ⟶ A, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ ρ = b)
    (x y : A _⦋0⦌) : IsWeakHomotopyEquivalence (rightMappingSpace.map x y ρ) := by
  let S := B.fullEnhancedSubcategory fun z ↦ ∃ a, ρ.app _ a = z
  let ρ' : A ⟶ (S : SSet) := Subcomplex.lift ρ
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩)
  have hρ' : ρ' ≫ S.ι = ρ := Subcomplex.lift_ι _ _
  have h : (MorphismProperty.monomorphisms SSet).rlp ρ' := by
    refine fun Y Z i hi ↦ ⟨fun {t b} sq ↦ ?_⟩
    have : Mono i := hi
    obtain ⟨l, h₁, h₂, -⟩ := exists_lift_of_forall_boundary_succ ρ (fun _ ↦ True)
      (fun n t b w _ ↦ hρ n t b w) i t (b ≫ S.ι) (by rw [← hρ', ← Category.assoc, sq.w,
        Category.assoc]) (fun _ ↦ trivial) fun z ↦ by
          obtain ⟨a, ha⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (b.app _ z).property
          exact ⟨a, trivial, ha⟩
    exact ⟨⟨⟨l, h₁, by rw [← cancel_mono S.ι, Category.assoc, hρ', h₂]⟩⟩⟩
  have h₁ : IsWeakHomotopyEquivalence (rightMappingSpace.map x y ρ') :=
    (QCat.IsCategoricalEquivalence.of_rlp_monomorphisms (X := ⟨A, ‹_›⟩) (Y := ⟨S, inferInstance⟩)
      (p := ObjectProperty.homMk ρ') h).isWeakHomotopyEquivalence_rightMappingSpace_map x y
  have := rightMappingSpace.isIso_map_fullEnhancedSubcategory_ι (fun z ↦ ∃ a, ρ.app _ a = z)
    (ρ'.app _ x) (ρ'.app _ y)
  have h₂ : IsWeakHomotopyEquivalence
      (rightMappingSpace.map (ρ'.app _ x) (ρ'.app _ y) S.ι) := inferInstance
  have h₃ : IsWeakHomotopyEquivalence (rightMappingSpace.map x y (ρ' ≫ S.ι)) := by
    rw [rightMappingSpace.map_comp]
    infer_instance
  rwa [hρ'] at h₃

/-- A map of quasicategories with the right lifting property against the inclusions
`∂Δ[n + 1] ⟶ Δ[n + 1]` is fully faithful: it is the composite of a trivial fibration and the
inclusion of a full subcategory. -/
theorem SSet.IsFullyFaithful.of_forall_boundary_succ {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] (ρ : A ⟶ B)
    (hρ : ∀ (n : ℕ) (t : (∂Δ[n + 1] : SSet.{u}) ⟶ A) (b : Δ[n + 1] ⟶ B),
      t ≫ ρ = ∂Δ[n + 1].ι ≫ b → ∃ l : Δ[n + 1] ⟶ A, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ ρ = b) :
    IsFullyFaithful ρ := by
  let S := B.fullEnhancedSubcategory fun z ↦ ∃ a, ρ.app _ a = z
  let ρ' : A ⟶ (S : SSet) := Subcomplex.lift ρ
    ((range_le_fullEnhancedSubcategory_iff _ _).2 fun a ↦ ⟨a, rfl⟩)
  have hρ' : ρ' ≫ S.ι = ρ := Subcomplex.lift_ι _ _
  have : IsFullyFaithful ρ' := by
    refine .of_rlp_monomorphisms fun Y Z i hi ↦ ⟨fun {t b} sq ↦ ?_⟩
    have : Mono i := hi
    obtain ⟨l, h₁, h₂, -⟩ := exists_lift_of_forall_boundary_succ ρ (fun _ ↦ True)
      (fun n t b w _ ↦ hρ n t b w) i t (b ≫ S.ι) (by rw [← hρ', ← Category.assoc, sq.w,
        Category.assoc]) (fun _ ↦ trivial) fun z ↦ by
          obtain ⟨a, ha⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (b.app _ z).property
          exact ⟨a, trivial, ha⟩
    exact ⟨⟨⟨l, h₁, by rw [← cancel_mono S.ι, Category.assoc, hρ', h₂]⟩⟩⟩
  rw [← hρ']
  infer_instance

namespace SSet.boundary

variable {X Y : SSet.{u}} {n : ℕ}

/-- The `j`-th face of a map out of a boundary, as a simplex. -/
private noncomputable def faceSimplex (t : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (j : Fin (n + 2)) :
    X _⦋n⦌ :=
  yonedaEquiv (boundary.ι j ≫ t)

private lemma faceSimplex_comp (t : (∂Δ[n + 1] : SSet.{u}) ⟶ X) (f : X ⟶ Y) (j : Fin (n + 2)) :
    faceSimplex (t ≫ f) j = f.app _ (faceSimplex t j) := by
  rw [faceSimplex, ← Category.assoc, yonedaEquiv_comp, faceSimplex]

private lemma yonedaEquiv_δ_comp (f : Δ[n + 1] ⟶ X) (j : Fin (n + 2)) :
    yonedaEquiv (stdSimplex.δ j ≫ f) = X.δ j (yonedaEquiv f) := by
  rw [← yonedaEquiv.symm_apply_apply f, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private lemma faceSimplex_ι_comp (b : Δ[n + 1] ⟶ X) (j : Fin (n + 2)) :
    faceSimplex (∂Δ[n + 1].ι ≫ b) j = X.δ j (yonedaEquiv b) := by
  rw [faceSimplex, boundary.ι_ι_assoc, yonedaEquiv_δ_comp]

private lemma hom_ext_faceSimplex {t t' : (∂Δ[n + 1] : SSet.{u}) ⟶ X}
    (h : ∀ j, faceSimplex t j = faceSimplex t' j) : t = t' :=
  boundary.hom_ext fun j ↦ yonedaEquiv.injective (h j)

private lemma δ_faceSimplex (t : (∂Δ[n + 2] : SSet.{u}) ⟶ X) {j k : Fin (n + 3)} (hjk : j < k) :
    X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (faceSimplex t j) =
      X.δ (j.castPred (Fin.ne_last_of_lt hjk)) (faceSimplex t k) := by
  have := congrArg yonedaEquiv ((boundary.IsCompatible.of_hom t).δ_pred_comp j k hjk)
  rwa [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp] at this

end SSet.boundary

namespace CategoryTheory.SimplicialNerve

open TauCeti SSet.boundary

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
  (hF : ∀ x y, (MorphismProperty.monomorphisms SSet).rlp (F.map x y))

include hF

omit hF in
/-- Morphisms from `x` to `y` lift along a simplicial functor whose map of mapping simplicial sets
from `x` to `y` is a trivial fibration. -/
private lemma exists_eHomEquiv_map_eq {x y : C}
    (hF : (MorphismProperty.monomorphisms SSet).rlp (F.map x y)) (g : F.obj x ⟶ F.obj y) :
    ∃ f : x ⟶ y, (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y) = g := by
  obtain ⟨s, hs⟩ := app_surjective_of_rlp_monomorphisms hF (op ⦋0⦌)
    (unitHomEquiv _ (eHomEquiv SSet g))
  refine ⟨(eHomEquiv SSet).symm ((unitHomEquiv _).symm s), ?_⟩
  rw [Equiv.symm_apply_eq, Equiv.apply_symm_apply]
  apply (unitHomEquiv _).injective
  rw [unitHomEquiv_comp, Equiv.apply_symm_apply, hs]

omit hF in
private lemma vertexEquiv_app_vertex {n : ℕ} (t : (∂Δ[n + 1] : SSet.{max u v}) ⟶ SimplicialNerve C)
    (j : Fin (n + 2)) (k : Fin (n + 1)) :
    vertexEquiv C (t.app _ (boundary.vertex n (j.succAbove k))) = (faceSimplex t j).obj ⟨⟨k⟩⟩ := by
  rw [← boundary.map_const_yonedaEquiv_ι, NatTrans.naturality_apply, ← SSet.yonedaEquiv_comp,
    vertexEquiv_apply, map_apply_obj]
  rfl

omit hF in
private lemma exists_lift_boundary_one {t : (∂Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C}
    {b : Δ[1] ⟶ SimplicialNerve D} (w : t ≫ simplicialNerveMap F = ∂Δ[1].ι ≫ b)
    (hF : (MorphismProperty.monomorphisms SSet).rlp
      (F.map (vertexEquiv C (faceSimplex t 1)) (vertexEquiv C (faceSimplex t 0)))) :
    ∃ l : Δ[1] ⟶ SimplicialNerve C, ∂Δ[1].ι ≫ l = t ∧ l ≫ simplicialNerveMap F = b := by
  obtain ⟨x, hx⟩ := (vertexEquiv C).symm.surjective (faceSimplex t 1)
  obtain ⟨y, hy⟩ := (vertexEquiv C).symm.surjective (faceSimplex t 0)
  rw [← hx, ← hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hF
  obtain ⟨b', rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have key (m : Fin 2) (z : C) (hz : (vertexEquiv C).symm z = faceSimplex t m) :
      (SimplicialNerve D).δ m b' = (vertexEquiv D).symm (F.obj z) := by
    rw [← SSet.yonedaEquiv.apply_symm_apply b', ← faceSimplex_ι_comp, ← w, faceSimplex_comp, ← hz,
      simplicialNerveMap_app_vertexEquiv_symm]
  let e : Edge ((vertexEquiv D).symm (F.obj x)) ((vertexEquiv D).symm (F.obj y)) :=
    Edge.mk b' (key 1 x hx) (key 0 y hy)
  obtain ⟨f, hf⟩ := exists_eHomEquiv_map_eq F hF (homEquiv e)
  refine ⟨SSet.yonedaEquiv.symm (edgeMk f).edge, hom_ext_faceSimplex fun j ↦ ?_, ?_⟩
  · rw [faceSimplex_ι_comp, Equiv.apply_symm_apply]
    fin_cases j
    · exact (edgeMk f).tgt_eq.trans hy
    · exact (edgeMk f).src_eq.trans hx
  · apply SSet.yonedaEquiv.injective
    have h := edgeMk_map_simplicialNerveMap F f
    rw [hf, edgeMk_homEquiv] at h
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Edge.map_edge, h]
    exact Edge.ofEq_edge _ _ _

omit hF in
/-- **Lifting against a boundary, in terms of its end points.** Let `F` be a simplicial functor and
`t : ∂Δ[n + 1] ⟶ N(C)`. If the map of mapping simplicial sets induced by `F` from the first to the
last vertex of `t` is a trivial fibration, then every lifting problem of `∂Δ[n + 1] ⟶ Δ[n + 1]`
against `N(F)` that begins with `t` has a solution. -/
theorem exists_lift_boundary_of_endpoints {n : ℕ}
    {t : (∂Δ[n + 1] : SSet.{max u v}) ⟶ SimplicialNerve C}
    {b : Δ[n + 1] ⟶ SimplicialNerve D} (w : t ≫ simplicialNerveMap F = ∂Δ[n + 1].ι ≫ b)
    (hF : (MorphismProperty.monomorphisms SSet).rlp
      (F.map (vertexEquiv C (t.app _ (boundary.vertex n 0)))
        (vertexEquiv C (t.app _ (boundary.vertex n (Fin.last (n + 1))))))) :
    ∃ l : Δ[n + 1] ⟶ SimplicialNerve C, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ simplicialNerveMap F = b := by
  have h₀ := vertexEquiv_app_vertex t (Fin.last _) 0
  have h₁ := vertexEquiv_app_vertex t 0 (Fin.last _)
  rw [Fin.succAbove_last, Fin.castSucc_zero] at h₀
  rw [Fin.succAbove_zero, Fin.succ_last] at h₁
  rw [h₀, h₁] at hF
  obtain _ | n := n
  · refine exists_lift_boundary_one F w ?_
    rwa [vertexEquiv_apply, vertexEquiv_apply]
  obtain ⟨b', rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  have hfaces (j : Fin (n + 3)) :
      (simplicialNerveMap F).app _ (faceSimplex t j) = (SimplicialNerve D).δ j b' := by
    rw [← SSet.yonedaEquiv.apply_symm_apply b', ← faceSimplex_ι_comp, ← w, faceSimplex_comp]
  obtain ⟨H, hH, hHF⟩ : ∃ H : (SimplicialNerve C) _⦋n + 2⦌,
      (∀ j, (SimplicialNerve C).δ j H = faceSimplex t j) ∧ (simplicialNerveMap F).app _ H = b' := by
    obtain ⟨H, hH, hHF⟩ := HornThickening.exists_extension_of_boundary F (faceSimplex t)
      hF (fun j k hjk ↦ δ_faceSimplex t hjk) b' fun j ↦
        (hfaces j).symm.trans (simplicialNerveMap_app F _ _)
    exact ⟨H, hH, (simplicialNerveMap_app F (op ⦋n + 2⦌) H).trans hHF⟩
  refine ⟨SSet.yonedaEquiv.symm H, hom_ext_faceSimplex fun j ↦ ?_, ?_⟩
  · rw [faceSimplex_ι_comp, Equiv.apply_symm_apply, hH j]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hHF]

/-- **Lifting against boundaries.** If the maps of mapping simplicial sets of a simplicial functor
`F` are trivial fibrations, then the map of simplicial nerves induced by `F` has the right lifting
property against the inclusions `∂Δ[n + 1] ⟶ Δ[n + 1]`. -/
theorem exists_lift_boundary {n : ℕ} {t : (∂Δ[n + 1] : SSet.{max u v}) ⟶ SimplicialNerve C}
    {b : Δ[n + 1] ⟶ SimplicialNerve D} (w : t ≫ simplicialNerveMap F = ∂Δ[n + 1].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ SimplicialNerve C, ∂Δ[n + 1].ι ≫ l = t ∧ l ≫ simplicialNerveMap F = b :=
  exists_lift_boundary_of_endpoints F w (hF _ _)

/-- If the maps of mapping simplicial sets of a simplicial functor `F` are trivial fibrations and
`F` is surjective on objects, then the map of simplicial nerves induced by `F` is a trivial
fibration. -/
theorem rlp_simplicialNerveMap (hobj : Function.Surjective F.obj) :
    (MorphismProperty.monomorphisms SSet).rlp (simplicialNerveMap F) := by
  intro Y Z i hi
  have : Mono i := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  obtain ⟨l, h₁, h₂, -⟩ := exists_lift_of_forall_boundary_succ (simplicialNerveMap F)
    (fun _ ↦ True) (fun n t b w _ ↦ exists_lift_boundary F hF w) i t b sq.w (fun _ ↦ trivial)
    fun z ↦ by
      obtain ⟨x, hx⟩ := hobj (vertexEquiv D (b.app _ z))
      refine ⟨(vertexEquiv C).symm x, trivial, ?_⟩
      rw [simplicialNerveMap_app_vertexEquiv_symm, hx, Equiv.symm_apply_apply]
  exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩

/-- If the maps of mapping simplicial sets of a simplicial functor `F` between locally Kan
simplicial categories are trivial fibrations, then the functor of quasicategories induced by `F` is
fully faithful. -/
theorem isFullyFaithful_simplicialNerveMap [∀ a b : C, SSet.KanComplex (a ⟶[SSet] b)]
    [∀ a b : D, SSet.KanComplex (a ⟶[SSet] b)] : IsFullyFaithful (simplicialNerveMap F) :=
  .of_forall_boundary_succ _ fun _ _ _ w ↦ exists_lift_boundary F hF w

/-- If the maps of mapping simplicial sets of a simplicial functor `F` between locally Kan
simplicial categories are trivial fibrations, then the functor of quasicategories induced by `F`
induces weak homotopy equivalences of mapping spaces. -/
theorem isWeakHomotopyEquivalence_rightMappingSpace_map_simplicialNerveMap
    [∀ a b : C, SSet.KanComplex (a ⟶[SSet] b)] [∀ a b : D, SSet.KanComplex (a ⟶[SSet] b)]
    (x y : (SimplicialNerve C) _⦋0⦌) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (simplicialNerveMap F)) :=
  isWeakHomotopyEquivalence_rightMappingSpace_map_of_forall_boundary_succ _
    (fun _ _ _ w ↦ exists_lift_boundary F hF w) x y

end CategoryTheory.SimplicialNerve
