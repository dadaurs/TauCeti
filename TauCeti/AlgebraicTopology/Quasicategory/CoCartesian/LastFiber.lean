/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Slice.Model
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cleavage
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition

/-!
# The fibre of a coCartesian fibration over the last vertex of a simplex

Let `p : E ⟶ Δ[n]` be a coCartesian fibration. The inclusion of the fibre of `p` over the last
vertex of `Δ[n]` has a left adjoint. It sends `x` to the target of a coCartesian edge from `x` to
the last fibre, and this edge is the unit of the adjunction.

## Main results

* `SSet.exists_adjunction_fiber_of_contraction`: the same for a base which contracts to a vertex.
* `SSet.exists_adjunction_fiber_last`: the left adjoint and its unit.
* `SSet.exists_adjunction_fiber_sliceModelVertex`: the case of a slice.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.7.8.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

open HomotopyCategory

variable {E T : SSet.{u}} {n : ℕ}

/-- **The fibre over the centre of a contraction is reflective.** Let `p : E ⟶ T` be a coCartesian
fibration, and suppose that `T` contracts to the vertex `t`, by a homotopy from the identity to the
constant map which fixes `t`. The inclusion of the fibre over `t` has a left adjoint, whose unit is
given by coCartesian edges. -/
theorem exists_adjunction_fiber_of_contraction (p : E ⟶ T) [CoCartesianFibration p]
    [T.Quasicategory] [E.Quasicategory] {t : T _⦋0⦌} (k : T ⊗ Δ[1] ⟶ T)
    (h₀ : ι₀ ≫ k = 𝟙 T) (h₁ : ι₁ ≫ k = const t)
    (ht : ∀ {W : SSet.{u}} (f : W ⟶ Δ[1]), lift (const t) f ≫ k = const t) :
    ∃ (L : (⟨E, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber p t, inferInstance⟩)
      (H : Homotopy (𝟙 E) (L.hom ≫ (fiber p t).ι)),
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (fiber p t).ι)) ∧
        H.h ≫ p = p ▷ _ ≫ k ∧ ∀ x, (H.component x).IsCoCartesian p := by
  obtain ⟨c⟩ := CoCartesianFibration.nonempty_unitalCleavage p
  let D := fiber p t
  have hk₀ : ι₀ ≫ p ▷ Δ[1] ≫ k = 𝟙 E ≫ p := by
    rw [ι₀_comp_assoc, h₀, Category.id_comp, Category.comp_id]
  let H := c.lift (𝟙 E) (p ▷ Δ[1] ≫ k) hk₀
  have hH : H ≫ p = p ▷ Δ[1] ≫ k := c.lift_comp _ _ _
  let F : E ⟶ D := fiber.lift (ι₁ ≫ H) p t (by
    rw [Category.assoc, hH, ι₁_comp_assoc, h₁, comp_const])
  have hF : F ≫ D.ι = ι₁ ≫ H := fiber.lift_ι _ _ _ _
  have hDk : D.ι ▷ Δ[1] ≫ p ▷ Δ[1] ≫ k = fst _ _ ≫ D.ι ≫ p := by
    rw [← comp_whiskerRight_assoc, fiber.ι_comp, comp_const]
    have h : (const t : (D : SSet) ⟶ T) ▷ Δ[1] = lift (const t) (snd _ _) := by
      ext1 <;> simp
    rw [h, ht]
  have hDH : D.ι ▷ Δ[1] ≫ H = fst _ _ ≫ D.ι := by
    have key {W : SSet.{u}} (y : W ⟶ E) (a : W ⊗ Δ[1] ⟶ T) (h : ι₀ ≫ a = y ≫ p)
        (ha : a = fst _ _ ≫ y ≫ p) : c.lift y a h = fst _ _ ≫ y := by
      subst ha
      exact c.lift_fst_comp y
    exact (c.whiskerRight_lift _ _ _ _).trans (key _ _ _ (by rw [hDk, Category.comp_id]))
  have hι : D.ι ≫ F = 𝟙 _ := by
    rw [← cancel_mono D.ι, Category.assoc, hF, ← ι₁_comp_assoc, hDH, ι₁_fst_assoc, Category.id_comp]
  let U : Homotopy (𝟙 E) (F ≫ D.ι) := Homotopy.mk' H (c.ι₀_lift _ _ _) hF.symm
  let V : Homotopy (D.ι ≫ F) (𝟙 (D : SSet)) := Homotopy.mk' (fst _ _)
    (by rw [ι₀_fst, hι]) (ι₁_fst _)
  have hU (x) : (U.component x).IsCoCartesian p :=
    (c.isCoCartesian_lift (𝟙 E) (p ▷ Δ[1] ≫ k) hk₀ x).of_edge_eq
      ((Edge.mk'_edge _).trans (Homotopy.component_edge U x).symm)
  let A : RelativeAdjunction (stdSimplex.isTerminalObj₀.from E)
      (stdSimplex.isTerminalObj₀.from (D : SSet.{u})) := {
    left := F
    right := D.ι
    left_comp := stdSimplex.isTerminalObj₀.hom_ext _ _
    right_comp := stdSimplex.isTerminalObj₀.hom_ext _ _
    unit := U
    counit := V
    unit_comp := stdSimplex.isTerminalObj₀.hom_ext _ _
    counit_comp := stdSimplex.isTerminalObj₀.hom_ext _ _
    triangle := fst _ _ ≫ D.ι
    δ_two_triangle := by simp [U, hDH]
    δ_zero_triangle := by simp [V]
    δ_one_triangle := by simp
    triangle_comp := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  refine ⟨ObjectProperty.homMk F, U, ⟨A.adjunction fun x ↦ ?_⟩, by simpa [U] using hH, hU⟩
  have hV (y) : (V.component y).edge = (Edge.id y).edge := by
    rw [Homotopy.component_edge, Homotopy.mk'_h, lift_fst, Edge.id_edge,
      σ_zero_eq_yonedaEquiv_const]
  have h := Homotopy.homMk_component_naturality U (U.component x)
  obtain ⟨h', hh'⟩ := homMk_surjective (homMk ((U.component x).map (𝟙 E)) ≫
    homMk (U.component ((F ≫ D.ι).app _ x)))
  obtain ⟨c₁⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hh'.symm
  obtain ⟨c₂⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (h.symm.trans hh'.symm)
  have hu : ((U.component x).map (𝟙 E)).IsCoCartesian p := (hU x).of_edge_eq rfl
  have hw := (hU x).right_of_compStruct (hu.of_compStruct (hU _) c₁) c₂
  have hw' : (((U.component x).map F).map D.ι).IsCoCartesian p := hw.of_edge_eq rfl
  have hi := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
    (Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι hw')
  have hV' : (V.component (F.app _ x)).edge = (Edge.id (F.app _ ((F ≫ D.ι).app _ x))).edge := by
    rw [hV]
    exact congrArg (fun y ↦ (Edge.id y).edge)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hι _) (F.app _ x)).symm
  rw [RelativeAdjunction.zigzag_def]
  refine isIso_homMk_comp_homMk_of_edge_eq (e := (U.component x).map F)
    (f := Edge.id _) rfl hV'.symm (by rw [homMk_id, Category.comp_id]; exact hi)

/-- **The last fibre is reflective.** Let `p : E ⟶ Δ[n]` be a coCartesian fibration. The inclusion
of the fibre over the last vertex has a left adjoint, whose unit is given by coCartesian edges. -/
theorem exists_adjunction_fiber_last (p : E ⟶ Δ[n]) [CoCartesianFibration p] [E.Quasicategory] :
    ∃ (L : (⟨E, inferInstance⟩ : QCat.{u}) ⟶
        ⟨fiber p (stdSimplex.obj₀Equiv.symm (Fin.last n)), inferInstance⟩)
      (H : Homotopy (𝟙 E) (L.hom ≫ (fiber p (stdSimplex.obj₀Equiv.symm (Fin.last n))).ι)),
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (fiber p _).ι)) ∧
        H.h ≫ p = p ▷ _ ≫ (stdSimplex.contractionLast n).h ∧
          ∀ x, (H.component x).IsCoCartesian p :=
  exists_adjunction_fiber_of_contraction p _ (stdSimplex.contractionLast n).h₀
    (stdSimplex.contractionLast n).h₁ (stdSimplex.lift_const_last_contractionLast_h n)

/-- **Fibres are reflective over slices.** Let `p : E ⟶ S_{/s}` be a coCartesian fibration. The
inclusion of the fibre over the identity of `s` has a left adjoint. -/
theorem exists_adjunction_fiber_sliceModelVertex {S : SSet.{u}} [S.Quasicategory] {s : S _⦋0⦌}
    (p : E ⟶ sliceModel S s) [CoCartesianFibration p] [E.Quasicategory] :
    ∃ L : (⟨E, inferInstance⟩ : QCat.{u}) ⟶ ⟨fiber p (sliceModelVertex s), inferInstance⟩,
      Nonempty (Bicategory.Adjunction L (ObjectProperty.homMk (fiber p _).ι)) := by
  have := quasicategory_of_innerFibration (sliceModelπ S s)
  obtain ⟨L, -, h, -⟩ := exists_adjunction_fiber_of_contraction p (sliceModelContraction s)
    (ι₀_sliceModelContraction s) (ι₁_sliceModelContraction s)
    (lift_const_sliceModelVertex_sliceModelContraction s)
  exact ⟨L, h⟩

end SSet
