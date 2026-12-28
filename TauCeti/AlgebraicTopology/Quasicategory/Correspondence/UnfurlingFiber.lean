/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.MappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Unfurling
public import TauCeti.AlgebraicTopology.Quasicategory.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedArrowLocalization
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyComponent
import TauCeti.AlgebraicTopology.Quasicategory.Localization.Uniqueness

/-!
# The fibres of an unfurling

Let `p : X ⟶ S` be an inner fibration over a quasicategory, `g : Tw(T) ⟶ S` a map, and `s` a vertex
of `T`. A simplex of the fibre over `s` of the unfurling of `p` along `g` is a diagram of intervals
in the fibre of `p` over the image of the identity of `s`, whose vertical edges are equivalences.
The diagrams which are constant in the vertical direction give a map from the fibre of `p`, and this
map is a categorical equivalence, because the twisted arrows of a simplicial set localize to it at
the vertical edges.

## Main results

* `SSet.unfurling.fiberMap`: the map from the fibre of `p` to the fibre of the unfurling.
* `SSet.unfurling.fiberMapOfEq`: the same map, for a vertex equal to the image of the given one.
* `SSet.unfurling.isCategoricalEquivalence_fiberMap`: it is a categorical equivalence.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

open corr

variable {X S T A B : SSet.{u}} {p : X ⟶ S} {g : twistedArrow.obj T ⟶ S}

namespace corr

/-- The value of `g : Tw(T) ⟶ S` at the identity of the vertex `s` of `T`. -/
@[expose]
def base (g : twistedArrow.obj T ⟶ S) (s : T _⦋0⦌) : S _⦋0⦌ :=
  (diagram g s).app _ (ComposableArrows.mk₀ (interval 0 0 le_rfl))

lemma diagram_eq_const (g : twistedArrow.obj T ⟶ S) (s : T _⦋0⦌) :
    diagram g s = const (base g s) := by
  ext m x
  have hx : x = (shape.obj ⦋0⦌).map (m.unop.const _ 0).op
      (ComposableArrows.mk₀ (interval 0 0 le_rfl)) :=
    ext_interval (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  rw [hx]
  exact (diagram g s).naturality_apply _ _

lemma diagram_const (b : S _⦋0⦌) {n : SimplexCategory} (y : A.obj (op n)) :
    diagram (const b : twistedArrow.obj A ⟶ S) y = const b := by
  simp only [diagram, comp_const]

lemma twistedArrow_map_const_comp (g : twistedArrow.obj T ⟶ S) (s : T _⦋0⦌) :
    twistedArrow.map (const (X := A) s) ≫ g = const (base g s) := by
  refine twistedArrow_hom_ext fun n y ↦ ?_
  rw [diagram_map_comp, diagram_const]
  exact (diagram_map g _ s).trans (by rw [diagram_eq_const, comp_const])

end corr

namespace unfurling

/-- A family of objects of the unfurling over a vertex `s` of `T` is a map from the twisted arrows
to the fibre of `p` which sends the vertical edges to equivalences. This is the family of a map. -/
private lemma twistedArrow_map_comp_toTotal_comp {s : T _⦋0⦌} (f : A ⟶ unfurling p g)
    (hf : f ≫ proj p g = const s) :
    (twistedArrow.map f ≫ toTotal p g) ≫ p = const (base g s) := by
  rw [Category.assoc, toTotal_comp, ← Functor.map_comp_assoc, hf, twistedArrow_map_const_comp]

/-- The diagrams of intervals in a fibre of `p` given by the fibre of the unfurling. -/
private def fiberDiagram (p : X ⟶ S) (g : twistedArrow.obj T ⟶ S) (s : T _⦋0⦌) :
    twistedArrow.obj (fiber (proj p g) s : SSet) ⟶ (fiber p (base g s) : SSet) :=
  fiber.lift _ p _ (twistedArrow_map_comp_toTotal_comp (fiber (proj p g) s).ι (fiber.ι_comp _ _))

private lemma fiberDiagram_ι (s : T _⦋0⦌) : fiberDiagram p g s ≫ (fiber p (base g s)).ι =
    twistedArrow.map (fiber (proj p g) s).ι ≫ toTotal p g :=
  fiber.lift_ι ..

private lemma fiber_hom_ext {s : T _⦋0⦌} {f f' : A ⟶ (fiber (proj p g) s : SSet)}
    (h : twistedArrow.map f ≫ fiberDiagram p g s = twistedArrow.map f' ≫ fiberDiagram p g s) :
    f = f' := by
  rw [← cancel_mono (fiber (proj p g) s).ι]
  refine hom_ext (by simp) ?_
  have := congrArg (· ≫ (fiber p (base g s)).ι) h
  simpa only [Category.assoc, fiberDiagram_ι, Functor.map_comp] using this

variable [Quasicategory S] [InnerFibration p]

private lemma isEquivalence_map_fiberDiagram {s : T _⦋0⦌}
    {w : (twistedArrow.obj (fiber (proj p g) s : SSet)) _⦋1⦌} (hw : w ∈ verticalEdges _) :
    ((Edge.mk' w).map (fiberDiagram p g s)).IsEquivalence := by
  have hw' := (forall_hasCartesianVerticalEdges_iff p _).1
    (fun n y ↦ (diagram_toTotal y).symm ▸ hasCartesianVerticalEdges_shapeMap y) _
    (map_mem_verticalEdges (fiber (proj p g) s).ι hw)
  have he : (((Edge.mk' w).map (fiberDiagram p g s)).map (fiber p (base g s)).ι).edge =
      ((Edge.mk' ((twistedArrow.map (fiber (proj p g) s).ι).app _ w)).map (toTotal p g)).edge :=
    congr($(fiberDiagram_ι (p := p) (g := g) s).app _ w)
  refine Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := p)
    (Edge.IsEquivalence.isCoCartesian ?_ p)
  refine Edge.IsCartesian.isEquivalence_of_app_edge_eq (p := p) (s := base g s)
    (hw'.of_edge_eq he.symm) ?_
  rw [Edge.map_edge, ← NatTrans.comp_app_apply, fiber.ι_comp, const_app_one, Edge.id_edge]

private lemma hasCartesianVerticalEdges_comp_ι {b : S _⦋0⦌}
    (h : twistedArrow.obj A ⟶ (fiber p b : SSet))
    (hh : ∀ w ∈ verticalEdges A, ((Edge.mk' w).map h).IsEquivalence) (n : SimplexCategory)
    (y : A.obj (op n)) : HasCartesianVerticalEdges p (diagram (h ≫ (fiber p b).ι) y) :=
  (forall_hasCartesianVerticalEdges_iff _ _).2 (fun w hw ↦
    (((hh w hw).map (fiber p b).ι).isCartesian p).of_edge_eq rfl) n y

/-- The map to the fibre of the unfurling given by a family of diagrams in the fibre of `p` whose
vertical edges are equivalences. -/
private def fiberLift (s : T _⦋0⦌) (h : twistedArrow.obj A ⟶ (fiber p (base g s) : SSet))
    (hh : ∀ w ∈ verticalEdges A, ((Edge.mk' w).map h).IsEquivalence) :
    A ⟶ (fiber (proj p g) s : SSet) :=
  fiber.lift (lift (const s) (h ≫ (fiber p _).ι)
    (by rw [Category.assoc, fiber.ι_comp, comp_const, twistedArrow_map_const_comp])
    (hasCartesianVerticalEdges_comp_ι h hh)) _ _ (lift_proj ..)

private lemma map_fiberLift_fiberDiagram (s : T _⦋0⦌)
    (h : twistedArrow.obj A ⟶ (fiber p (base g s) : SSet))
    (hh : ∀ w ∈ verticalEdges A, ((Edge.mk' w).map h).IsEquivalence) :
    twistedArrow.map (fiberLift s h hh) ≫ fiberDiagram p g s = h := by
  rw [← cancel_mono (fiber p (base g s)).ι, Category.assoc, fiberDiagram_ι,
    ← Functor.map_comp_assoc, fiberLift, fiber.lift_ι, twistedArrow_map_lift_toTotal]

private lemma isEquivalence_map_twistedArrowFst :
    ∀ w ∈ verticalEdges A, ((Edge.mk' w).map (twistedArrowFst A)).IsEquivalence := by
  intro w hw
  obtain ⟨x, hx⟩ := twistedArrowFst_app_verticalEdges hw
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id x)
  rw [Edge.id_edge, Edge.map_edge, Edge.mk'_edge, hx]

/-- The map from the fibre of `p` to the fibre of the unfurling which is given by the diagrams which
are constant in the vertical direction. -/
def fiberMap (p : X ⟶ S) [InnerFibration p] (g : twistedArrow.obj T ⟶ S) (s : T _⦋0⦌) :
    (fiber p (base g s) : SSet) ⟶ (fiber (proj p g) s : SSet) :=
  fiberLift s (twistedArrowFst _) isEquivalence_map_twistedArrowFst

@[reassoc]
lemma twistedArrow_map_fiberMap_toTotal (s : T _⦋0⦌) :
    twistedArrow.map (fiberMap p g s ≫ (fiber (proj p g) s).ι) ≫ toTotal p g =
      twistedArrowFst _ ≫ (fiber p (base g s)).ι := by
  rw [fiberMap, fiberLift, fiber.lift_ι, twistedArrow_map_lift_toTotal]

@[reassoc]
private lemma twistedArrow_map_fiberMap_fiberDiagram (s : T _⦋0⦌) :
    twistedArrow.map (fiberMap p g s) ≫ fiberDiagram p g s = twistedArrowFst _ :=
  map_fiberLift_fiberDiagram ..

/-- The twisted arrows of a cylinder project to the cylinder on the twisted arrows. -/
private noncomputable def cylinder (A : SSet.{u}) :
    twistedArrow.obj (A ⊗ Δ[1]) ⟶ twistedArrow.obj A ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift (twistedArrow.map (fst _ _))
    (twistedArrow.map (snd _ _) ≫ twistedArrowFst _)

@[reassoc]
private lemma map_ι_cylinder₀ (A : SSet.{u}) : twistedArrow.map (ι₀ : A ⟶ _) ≫ cylinder A = ι₀ := by
  refine (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_).trans
    ((lift_const_zero_eq_comp_ι₀ (𝟙 _)).trans (Category.id_comp _))
  · simp only [cylinder, Category.assoc, lift_fst, ← Functor.map_comp, ι₀_fst,
      CategoryTheory.Functor.map_id]
  · simp only [cylinder, Category.assoc, lift_snd, ← Functor.map_comp_assoc, ι₀_snd]
    rw [twistedArrowFst_naturality, comp_const]

@[reassoc]
private lemma map_ι_cylinder₁ (A : SSet.{u}) : twistedArrow.map (ι₁ : A ⟶ _) ≫ cylinder A = ι₁ := by
  refine (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_).trans
    ((lift_const_one_eq_comp_ι₁ (𝟙 _)).trans (Category.id_comp _))
  · simp only [cylinder, Category.assoc, lift_fst, ← Functor.map_comp, ι₁_fst,
      CategoryTheory.Functor.map_id]
  · simp only [cylinder, Category.assoc, lift_snd, ← Functor.map_comp_assoc, ι₁_snd]
    rw [twistedArrowFst_naturality, comp_const]

private lemma map_lift_const_id_cylinder (a : A _⦋0⦌) : ∃ a' : (twistedArrow.obj A) _⦋0⦌,
    twistedArrow.map (CartesianMonoidalCategory.lift (const a) (𝟙 Δ[1])) ≫ cylinder A =
      twistedArrowFst _ ≫ CartesianMonoidalCategory.lift (const a') (𝟙 Δ[1]) := by
  refine ⟨base (𝟙 _) a, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · simp only [cylinder, Category.assoc, lift_fst, comp_const, ← Functor.map_comp]
    rw [← twistedArrow_map_const_comp, Category.comp_id]
  · simp only [cylinder, Category.assoc, lift_snd, ← Functor.map_comp_assoc]
    simp

/-- Equivalent families of diagrams give equivalent maps to the fibre of the unfurling. -/
private lemma exists_isEquivalence_fiberLift {s : T _⦋0⦌}
    [Quasicategory (fiber (proj p g) s : SSet)]
    {h h' : twistedArrow.obj A ⟶ (fiber p (base g s) : SSet)}
    (α : Edge ((ihomObj₀Equiv _ _).symm h) ((ihomObj₀Equiv _ _).symm h')) (hα : α.IsEquivalence)
    (hh : ∀ w ∈ verticalEdges A, ((Edge.mk' w).map h).IsEquivalence)
    (hh' : ∀ w ∈ verticalEdges A, ((Edge.mk' w).map h').IsEquivalence) :
    ∃ β : Edge ((ihomObj₀Equiv _ _).symm (fiberLift s h hh))
      ((ihomObj₀Equiv _ _).symm (fiberLift s h' hh')), β.IsEquivalence := by
  have : Quasicategory (fiber p (base g s) : SSet) := fiber.quasicategory p _
  obtain ⟨H, hH⟩ := Homotopy.exists_of_isEquivalence α hα
  have hH' : ∀ w ∈ verticalEdges (A ⊗ Δ[1]),
      ((Edge.mk' w).map (cylinder A ≫ H.h)).IsEquivalence := by
    intro w hw
    obtain ⟨x, hx⟩ := twistedArrowFst_app_verticalEdges
      (map_mem_verticalEdges (snd A Δ[1]) hw)
    have hw' := map_mem_verticalEdges (fst A Δ[1]) hw
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have hc : (cylinder A).app _ w = (CartesianMonoidalCategory.lift (𝟙 _)
        (const (stdSimplex.obj₀Equiv.symm i))).app _ ((twistedArrow.map (fst A Δ[1])).app _ w) :=
      Prod.ext rfl (hx.trans
        (const_app_one (W := twistedArrow.obj A) (X := Δ[1]) _ _).symm)
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [lift_const_zero_eq_comp_ι₀, Category.id_comp] at hc
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hh _ hw')
      rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, NatTrans.comp_app_apply, hc]
      exact (congr($(H.h₀).app _ ((twistedArrow.map (fst A Δ[1])).app _ w))).symm
    · rw [lift_const_one_eq_comp_ι₁, Category.id_comp] at hc
      refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (hh' _ hw')
      rw [Edge.map_edge, Edge.map_edge, Edge.mk'_edge, Edge.mk'_edge, NatTrans.comp_app_apply, hc]
      exact (congr($(H.h₁).app _ ((twistedArrow.map (fst A Δ[1])).app _ w))).symm
  let G := fiberLift s (cylinder A ≫ H.h) hH'
  have hG : twistedArrow.map G ≫ fiberDiagram p g s = cylinder A ≫ H.h :=
    map_fiberLift_fiberDiagram ..
  let K : Homotopy (fiberLift s h hh) (fiberLift s h' hh') := .mk' G
    (fiber_hom_ext (by
      rw [Functor.map_comp, Category.assoc, hG, map_fiberLift_fiberDiagram,
        map_ι_cylinder₀_assoc, H.h₀]))
    (fiber_hom_ext (by
      rw [Functor.map_comp, Category.assoc, hG, map_fiberLift_fiberDiagram,
        map_ι_cylinder₁_assoc, H.h₁]))
  refine ⟨(ihomEdgeEquiv _ _).symm K, K.isEquivalence_ihomEdgeEquiv_symm_iff.2 fun a ↦ ?_⟩
  obtain ⟨a', ha'⟩ := map_lift_const_id_cylinder a
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((hH a').map (fiberMap p g s))
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp]
  refine congrArg yonedaEquiv (fiber_hom_ext ?_)
  rw [Functor.map_comp, Category.assoc, twistedArrow_map_fiberMap_fiberDiagram,
    twistedArrowFst_naturality, Functor.map_comp, Category.assoc, Homotopy.mk'_h, hG,
    reassoc_of% ha']

/-- **The fibres of the unfurling** of `p` are equivalent to the fibres of `p`. -/
theorem isCategoricalEquivalence_fiberMap (s : T _⦋0⦌)
    [Quasicategory (fiber p (base g s) : SSet)] [Quasicategory (fiber (proj p g) s : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨(fiber p (base g s) : SSet), inferInstance⟩)
      (Y := ⟨(fiber (proj p g) s : SSet), inferInstance⟩)
      (ObjectProperty.homMk (fiberMap p g s)) := by
  -- The tautological diagrams factor through the localization, by a map `r`.
  obtain ⟨r, α, hα⟩ := (isLocalization_twistedArrowFst _).exists_factorization_up_to_equivalence
    (fiberDiagram p g s) fun w hw ↦ isEquivalence_map_fiberDiagram hw
  have h₁ : twistedArrow.map (fiberMap p g s) ≫ twistedArrowFst _ ≫ r =
      twistedArrowFst _ ≫ fiberMap p g s ≫ r := by
    rw [twistedArrowFst_naturality_assoc]
  have h₂ : twistedArrow.map r ≫ twistedArrowFst (fiber p (base g s) : SSet) =
      twistedArrowFst _ ≫ r := twistedArrowFst_naturality r
  -- `fiberMap` followed by `r` is the identity after restriction to the twisted arrows.
  obtain ⟨β, hβ⟩ := HomotopyCategory.nonempty_iso_mk_iff.1
    (((isLocalization_twistedArrowFst _).nonempty_iso_comp_iff (fiberMap p g s ≫ r) (𝟙 _)).1
      (HomotopyCategory.nonempty_iso_mk_iff.2 ⟨(α.map ((MonoidalClosed.pre
        (twistedArrow.map (fiberMap p g s))).app _)).ofEq
          (by rw [pre_app_app_ihomObj₀Equiv_symm, h₁])
          (by rw [pre_app_app_ihomObj₀Equiv_symm, twistedArrow_map_fiberMap_fiberDiagram,
            Category.comp_id]),
        (Edge.isEquivalence_ofEq_iff _ _).2 (hα.map _)⟩))
  -- `r` followed by `fiberMap` classifies the diagrams obtained from `r`.
  have hr : ∀ w ∈ verticalEdges (fiber (proj p g) s : SSet),
      ((Edge.mk' w).map (twistedArrowFst _ ≫ r)).IsEquivalence := fun w hw ↦
    (Edge.isEquivalence_iff_of_edge_eq rfl).1 ((isEquivalence_map_twistedArrowFst w hw).map r)
  obtain ⟨γ, hγ⟩ := exists_isEquivalence_fiberLift α hα hr
    fun w hw ↦ isEquivalence_map_fiberDiagram hw
  have e₁ : fiberLift s (twistedArrowFst _ ≫ r) hr = r ≫ fiberMap p g s := fiber_hom_ext (by
    rw [map_fiberLift_fiberDiagram, Functor.map_comp, Category.assoc,
      twistedArrow_map_fiberMap_fiberDiagram, h₂])
  have e₂ : fiberLift s (fiberDiagram p g s) (fun w hw ↦ isEquivalence_map_fiberDiagram hw) =
      𝟙 _ := fiber_hom_ext (by
    rw [map_fiberLift_fiberDiagram, CategoryTheory.Functor.map_id, Category.id_comp])
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp (ObjectProperty.homMk r) (α := β) hβ
    (β := γ.ofEq (congrArg _ e₁) (congrArg _ e₂)) ((Edge.isEquivalence_ofEq_iff _ _).2 hγ)

/-- The map `SSet.unfurling.fiberMap`, with the vertex of the base of `p` rewritten along an
equality. -/
def fiberMapOfEq (p : X ⟶ S) [InnerFibration p] (g : twistedArrow.obj T ⟶ S) {s : T _⦋0⦌}
    {c : S _⦋0⦌} (h : base g s = c) :
    (fiber p c : SSet) ⟶ (fiber (proj p g) s : SSet) :=
  (Subcomplex.eqToIso (congrArg (fiber p) h)).inv ≫ fiberMap p g s

@[simp]
lemma fiberMapOfEq_rfl (s : T _⦋0⦌) : fiberMapOfEq p g (rfl : base g s = _) = fiberMap p g s :=
  Category.id_comp _

/-- The diagrams in the total space given by the comparison of the fibres are constant. -/
lemma twistedArrow_map_fiberMapOfEq_toTotal {s : T _⦋0⦌} {c : S _⦋0⦌} (h : base g s = c) :
    twistedArrow.map (fiberMapOfEq p g h ≫ (fiber (proj p g) s).ι) ≫ toTotal p g =
      twistedArrowFst _ ≫ (fiber p c).ι := by
  subst h
  rw [fiberMapOfEq_rfl]
  exact twistedArrow_map_fiberMap_toTotal s

lemma isCategoricalEquivalence_fiberMapOfEq {s : T _⦋0⦌} {c : S _⦋0⦌} (h : base g s = c)
    [Quasicategory (fiber p c : SSet)] [Quasicategory (fiber (proj p g) s : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨(fiber p c : SSet), inferInstance⟩)
      (Y := ⟨(fiber (proj p g) s : SSet), inferInstance⟩)
      (ObjectProperty.homMk (fiberMapOfEq p g h)) := by
  subst h
  rw [fiberMapOfEq_rfl]
  exact isCategoricalEquivalence_fiberMap s

end unfurling

end SSet
