/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pullback
import TauCeti.CategoryTheory.Subfunctor.Pullback
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Collapsing the first factor of a join with a simplex

The map `SSet.join.leftCollapse K n : K ⋆ Δ[n] ⟶ Δ[n + 1]` collapses `K` to the vertex `0` and
sends `Δ[n]` to the opposite face. The subcomplexes of `K ⋆ Δ[n]` of the form `K ⋆ Y` are the
preimages of the subcomplexes of `Δ[n + 1]` which contain the vertex `0`. We record this for the
boundary of `Δ[n]`, which corresponds to the horn `Λ[n + 1, 0]`, and for the faces of `Δ[n]`. We
also show that the last vertex of the preimage of a face `I` with `0 ∈ I` is right anodyne, as soon
as `I` has a further vertex.

## Main definitions and results

* `SSet.join.leftCollapse`: the map `K ⋆ Δ[n] ⟶ Δ[n + 1]`.
* `SSet.join.preimage_leftCollapse_horn`: the preimage of `Λ[n + 1, 0]` is `K ⋆ ∂Δ[n]`.
* `SSet.join.preimage_leftCollapse_face`: the preimage of a face is the join with a face.
* `SSet.join.exists_rightAnodyneExtensions_const`: the last vertex of the preimage of a face.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite

namespace SSet

/-- The image of the base change of a map along `g` is the preimage under `g` of its image. -/
lemma Subcomplex.range_eq_preimage_of_isPullback {P X Y Z : SSet.{u}} {f' : P ⟶ X} {g' : P ⟶ Y}
    {g : X ⟶ Z} {f : Y ⟶ Z} (sq : IsPullback f' g' g f) :
    Subcomplex.range f' = (Subcomplex.range f).preimage g := by
  ext n x
  have h := (Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n))
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨g'.app n z, (congr($(sq.w).app n z)).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, -⟩ := h.2.2 x y hy.symm
    exact ⟨z, hz⟩

/-- Injective monotone maps induce monomorphisms of standard simplices. -/
lemma stdSimplex.mono_map {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) [Mono g] : Mono (stdSimplex.{u}.map g) := by
  have (d : SimplexCategoryᵒᵖ) : Mono ((stdSimplex.{u}.map g).app d) := by
    obtain ⟨⟨d⟩⟩ := d
    rw [CategoryTheory.mono_iff_injective]
    intro x y hxy
    exact stdSimplex.ext _ _ fun i ↦ SimplexCategory.mono_iff_injective.1 ‹_›
      (congrArg (fun z : Δ[n] _⦋d⦌ ↦ z i) hxy)
  exact NatTrans.mono_of_mono_app _

/-- The image of the map of standard simplices given by `g` is the face on the image of `g`. -/
lemma stdSimplex.range_map_eq_face {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) [Mono g] (I : Finset (Fin (n + 1)))
    (hI : ∀ i, i ∈ I ↔ ∃ j, g.toOrderHom j = i) :
    Subcomplex.range (stdSimplex.{u}.map g) = face I := by
  have hg : StrictMono g.toOrderHom :=
    g.toOrderHom.monotone.strictMono_of_injective (SimplexCategory.mono_iff_injective.1 ‹_›)
  apply le_antisymm
  · rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    rw [mem_face_iff]
    exact fun i ↦ (hI _).2 ⟨x i, rfl⟩
  · rintro ⟨⟨d⟩⟩ x hx
    rw [mem_face_iff] at hx
    choose y hy using fun i ↦ (hI _).1 (hx i)
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨y, fun i j hij ↦ ?_⟩), ?_⟩
    · rw [← hg.le_iff_le, hy, hy]
      exact stdSimplex.monotone_apply x hij
    · exact stdSimplex.ext _ _ hy

namespace join

variable (K : SSet.{u}) (n : ℕ)

/-- The map `K ⋆ Δ[n] ⟶ Δ[n + 1]` which collapses `K` to the vertex `0` and is the inclusion of the
face opposite to `0` on `Δ[n]`. -/
noncomputable def leftCollapse : join K Δ[n] ⟶ Δ[n + 1] :=
  map (stdSimplex.isTerminalObj₀.from K) (𝟙 _) ≫ (coneIso n).hom

@[reassoc]
lemma inr_leftCollapse : inr K Δ[n] ≫ leftCollapse K n = stdSimplex.δ 0 := by
  rw [leftCollapse, inr_map_assoc, Category.id_comp, inr_comp_coneIso_hom]

lemma leftCollapse_app_inr_app (j : Fin (n + 1)) :
    (leftCollapse K n).app _ ((inr K Δ[n]).app _ (stdSimplex.obj₀Equiv.symm j)) =
      stdSimplex.obj₀Equiv.symm j.succ :=
  (congr($(inr_leftCollapse K n).app _ (stdSimplex.obj₀Equiv.symm j))).trans
    (stdSimplex.obj₀Equiv.injective (by simp [stdSimplex.obj₀Equiv]; rfl))

lemma leftCollapse_app_inl_app (x : K _⦋0⦌) :
    (leftCollapse K n).app _ ((inl K Δ[n]).app _ x) = stdSimplex.obj₀Equiv.symm 0 := by
  have h : inl K Δ[n] ≫ leftCollapse K n = const (stdSimplex.obj₀Equiv.symm 0) := by
    rw [leftCollapse, inl_map_assoc, inl_comp_coneIso_hom]
    rfl
  exact (congr(($h).app _ x)).trans (by simp)

/-- A vertex of `K ⋆ Δ[n]` which `leftCollapse` sends to the vertex `j + 1` is the vertex `j` of
`Δ[n]`. -/
lemma eq_inr_app_of_leftCollapse_app_eq (s : (join K Δ[n]) _⦋0⦌) (j : Fin (n + 1))
    (h : (leftCollapse K n).app _ s = stdSimplex.obj₀Equiv.symm j.succ) :
    s = (inr K Δ[n]).app _ (stdSimplex.obj₀Equiv.symm j) := by
  by_cases hs : s ∈ (joinFiber (π K Δ[n]) 0).obj _
  · rw [← range_inl] at hs
    obtain ⟨x, rfl⟩ := hs
    rw [leftCollapse_app_inl_app] at h
    exact absurd (stdSimplex.obj₀Equiv.symm.injective h) (Fin.succ_ne_zero j).symm
  · rw [notMem_joinFiber_zero_iff_mem_one, ← range_inr] at hs
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    rw [leftCollapse_app_inr_app] at h
    rw [Fin.succ_injective _ (stdSimplex.obj₀Equiv.symm.injective h)]

variable {n}

/-- The square expressing `K ⋆ Δ[m] ⟶ K ⋆ Δ[n]` as a base change of `Δ[m + 1] ⟶ Δ[n + 1]`. -/
lemma isPullback_leftCollapse {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    IsPullback (map (𝟙 K) (stdSimplex.map f)) (leftCollapse K m) (leftCollapse K n)
      (stdSimplex.map (SimplexCategory.vertexJoin.map f)) := by
  have h₁ := isPullback_map (IsPullback.id_horiz (stdSimplex.isTerminalObj₀.from K))
    (IsPullback.id_vert (stdSimplex.{u}.map f))
  exact h₁.paste_vert (.of_vert_isIso ⟨map_comp_coneIso_hom f⟩)

/-- The subcomplex `K ⋆ ∂Δ[n]` of `K ⋆ Δ[n]` is the preimage of the horn `Λ[n + 1, 0]`. -/
lemma preimage_leftCollapse_horn :
    (Λ[n + 1, 0] : Subcomplex _).preimage (leftCollapse K n) =
      Subcomplex.range (map (𝟙 K) ∂Δ[n].ι) := by
  rw [Subcomplex.range_eq_preimage_of_isPullback (isPullback_map
    (IsPullback.id_horiz (stdSimplex.isTerminalObj₀.from K)) (IsPullback.id_vert ∂Δ[n].ι)),
    leftCollapse, Subcomplex.preimage_comp]
  congr 1
  have key {a b : ℕ} (h : a = b) : (Λ[b, 0] : Subcomplex _).preimage
      (eqToHom (by rw [h]) : (Δ[a] : SSet.{u}) ⟶ Δ[b]) = Λ[a, 0] := by
    subst h
    simp
  rw [coneIso_hom_eq, Subcomplex.preimage_comp, key (by omega), ← preimage_range_map_id_boundary_ι,
    ← Subcomplex.preimage_comp, Iso.hom_inv_id, Subcomplex.preimage_id]

/-- The preimage of a face with vertices `0` and `f j + 1` is the join with the face on the
image of `f`. -/
lemma preimage_leftCollapse_face {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f] (I : Finset (Fin (n + 2)))
    (h₀ : 0 ∈ I) (hI : ∀ i : Fin (n + 1), i.succ ∈ I ↔ ∃ j, f.toOrderHom j = i) :
    (stdSimplex.face I).preimage (leftCollapse K n) =
      Subcomplex.range (map (𝟙 K) (stdSimplex.map f)) := by
  have hs (j : Fin (m + 1)) : (SimplexCategory.vertexJoin.map f).toOrderHom j.succ =
      (f.toOrderHom j).succ :=
    SimplexCategory.vertexJoin_map_succ f j
  have h0 : (SimplexCategory.vertexJoin.map f).toOrderHom 0 = 0 :=
    SimplexCategory.vertexJoin_map_zero f
  have hf := SimplexCategory.mono_iff_injective.1 ‹Mono f›
  let g : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.vertexJoin.map f
  have : Mono g := by
    rw [SimplexCategory.mono_iff_injective]
    intro i j hij
    change Fin (m + 2) at i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact absurd (h0.symm.trans (hij.trans (hs j))) (Fin.succ_ne_zero _).symm
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd ((hs i).symm.trans (hij.trans h0)) (Fin.succ_ne_zero _)
      | succ j =>
        exact congrArg Fin.succ (hf (Fin.succ_injective _ ((hs i).symm.trans (hij.trans (hs j)))))
  rw [Subcomplex.range_eq_preimage_of_isPullback (isPullback_leftCollapse K f)]
  refine congrArg (Subcomplex.preimage · _)
    (stdSimplex.range_map_eq_face g I fun i ↦ ?_).symm
  induction i using Fin.cases with
  | zero => exact ⟨fun _ ↦ ⟨0, h0⟩, fun _ ↦ h₀⟩
  | succ i =>
    rw [hI]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j.succ, hs j⟩
    · rintro ⟨j, hj⟩
      change Fin (m + 2) at j
      induction j using Fin.cases with
      | zero => exact absurd (h0.symm.trans hj) (Fin.succ_ne_zero _).symm
      | succ j => exact ⟨j, Fin.succ_injective _ ((hs j).symm.trans hj)⟩

/-- The preimage of the vertex `0` of `Δ[n + 1]` is `K`. -/
lemma preimage_leftCollapse_face_zero :
    (stdSimplex.face {0}).preimage (leftCollapse K n) = Subcomplex.range (inl K Δ[n]) := by
  have h : (stdSimplex.face {0} : (Δ[n + 1] : SSet.{u}).Subcomplex) =
      Subcomplex.range (inl Δ[0] Δ[n] ≫ (coneIso n).hom) := by
    have : Mono (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) :=
      SimplexCategory.mono_iff_injective.2 fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j
    rw [inl_comp_coneIso_hom]
    refine (stdSimplex.range_map_eq_face (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) {0} fun i ↦ ?_).symm
    exact ⟨fun hi ↦ ⟨0, (Finset.mem_singleton.1 hi).symm⟩,
      fun ⟨_, hj⟩ ↦ Finset.mem_singleton.2 hj.symm⟩
  have sq : IsPullback (inl K Δ[n]) (stdSimplex.isTerminalObj₀.from K) (leftCollapse K n)
      (inl Δ[0] Δ[n] ≫ (coneIso n).hom) :=
    (isPullback_inl_map (stdSimplex.isTerminalObj₀.from K) (𝟙 Δ[n])).flip.of_iso (Iso.refl _)
      (Iso.refl _) (Iso.refl _) (coneIso n) (by simp) (by simp) (Category.id_comp _).symm
      (Category.id_comp _).symm
  rw [h, Subcomplex.range_eq_preimage_of_isPullback sq]

/-- The inclusion of the simplex `Δ[m]` in `K ⋆ Δ[m]` is right anodyne. -/
lemma rightAnodyneExtensions_inr_stdSimplex (m : ℕ) : rightAnodyneExtensions (inr K Δ[m]) := by
  have := isIso_inr (L := Δ[m]) (Subcomplex.not_nonempty_bot (X := K))
  rw [← Category.id_comp (inr K Δ[m]), ← inr_map (⊥ : K.Subcomplex).ι (𝟙 Δ[m])]
  rw [rightAnodyneExtensions.cancel_left_of_respectsIso]
  exact rightAnodyneExtensions_map_id _
    (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_const_last m))

/-- **The last vertex of `K ⋆ Y` for a face `Y`.** Let `I` be a set of vertices of `Δ[n + 1]` which
contains `0`, and whose largest element is `j + 1`. Then the vertex `j` of `Δ[n]` is right anodyne
in the preimage of the face `I` in `K ⋆ Δ[n]`. -/
lemma exists_rightAnodyneExtensions_const (I : Finset (Fin (n + 2))) (h₀ : 0 ∈ I) (j : Fin (n + 1))
    (hj : j.succ ∈ I) (hj' : ∀ i ∈ I, i ≤ j.succ) :
    ∃ h, rightAnodyneExtensions (const ⟨(inr K Δ[n]).app _ (stdSimplex.obj₀Equiv.symm j), h⟩ :
      Δ[0] ⟶ ((stdSimplex.face I).preimage (leftCollapse K n) : SSet)) := by
  -- Enumerate the vertices of the face of `Δ[n]`.
  let J : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ i.succ ∈ I
  have hJ (i : Fin (n + 1)) : i ∈ J ↔ i.succ ∈ I := by simp [J]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem ((hJ j).2 hj))
  let e := J.orderEmbOfFin hm
  have he (i : Fin (n + 1)) : i.succ ∈ I ↔ ∃ k, e k = i := by
    rw [← hJ, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin J hm]
    rfl
  let f : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk e.toOrderHom
  have : Mono f := SimplexCategory.mono_iff_injective.2 e.injective
  have hlast : e (Fin.last m) = j := by
    obtain ⟨k, hk⟩ := (he j).1 hj
    refine le_antisymm (Fin.succ_le_succ_iff.1 (hj' _ ((he _).2 ⟨_, rfl⟩))) ?_
    rw [← hk]
    exact e.monotone (Fin.le_last k)
  rw [preimage_leftCollapse_face K f I h₀ he]
  -- The vertex `j` is the image of the last vertex of `Δ[m]`.
  let z : (join K Δ[m]) _⦋0⦌ := (inr K Δ[m]).app _ (stdSimplex.obj₀Equiv.symm (Fin.last m))
  have hz : (map (𝟙 K) (stdSimplex.map f)).app _ z =
      (inr K Δ[n]).app _ (stdSimplex.obj₀Equiv.symm j) := by
    refine (congr($(inr_map (𝟙 K) (stdSimplex.map f)).app _
      (stdSimplex.obj₀Equiv.symm (Fin.last m)))).trans (congrArg ((inr K Δ[n]).app _) ?_)
    exact stdSimplex.obj₀Equiv.injective hlast
  have hr : rightAnodyneExtensions (const z : Δ[0] ⟶ join K Δ[m]) := by
    rw [← const_comp]
    exact rightAnodyneExtensions.comp_mem _ _ (rightAnodyneExtensions_const_last m)
      (rightAnodyneExtensions_inr_stdSimplex K m)
  rw [← hz]
  refine ⟨⟨z, rfl⟩, ?_⟩
  have := stdSimplex.mono_map.{u} f
  have := (rightAnodyneExtensions.cancel_right_of_respectsIso _
    (Subcomplex.toRange (map (𝟙 K) (stdSimplex.map f)))).2 hr
  rwa [const_comp] at this

end join

end SSet
