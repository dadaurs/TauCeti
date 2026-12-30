/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtension
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.MarkedFunctorFamily

/-!
# The unit of a free extension of functors

Let `i : L ⟶ P` be a functor with a right adjoint `T : P ⟶ L`, and let `η : G ⟶ i^* M` be a map of
functors on `L` with adjunct `φ : F G ⟶ M`. The value of `η` at `l` is the composite of the maps
`G l ⟶ G (T i l) ⟶ (F G) (i l)`, given by the unit of the adjunction and by coCartesian transport,
and of `φ` at `i l`. We conclude: if the map `G l ⟶ G (T i l)` is coCartesian, then `η` is an
equivalence at `l` if and only if `φ` is an equivalence at `i l`.

## Main results

* `SSet.Coreflection.nonempty_compStruct_left`: the triangle on `L`.
* `SSet.Coreflection.isEquivalence_map_evalAt_iff`: the criterion.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.4.2.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.Coreflection

open HomotopyCategory

variable {X B P L Z : SSet.{u}} {i : L ⟶ P} (R : Coreflection i)

/-- The triangle identity `i l ⟶ i T i l ⟶ i l`. -/
lemma nonempty_compStruct_left (l : L _⦋0⦌) : Nonempty (Edge.CompStruct
    ((R.unit.component l).map i) (R.counit.component (i.app _ l)) (Edge.id (i.app _ l))) := by
  have h (j : Fin 3) : P.δ j (yonedaEquiv (lift (const l) (𝟙 Δ[2]) ≫ R.triangle)) =
      yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ L ◁ stdSimplex.δ j ≫ R.triangle) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, comp_const, Category.comp_id,
      lift_whiskerLeft_assoc, Category.id_comp]
  refine ⟨.mk (yonedaEquiv (lift (const l) (𝟙 Δ[2]) ≫ R.triangle)) ?_ ?_ ?_⟩
  · rw [h, δ_two_triangle, Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
      Category.assoc]
  · rw [h, δ_zero_triangle, Homotopy.component_edge, lift_whiskerRight_assoc, const_comp]
  · rw [h, δ_one_triangle, lift_fst_assoc, const_comp]
    exact (σ_zero_eq_yonedaEquiv_const _).symm

variable {q : X ⟶ B} (c : UnitalCleavage q) (β : P ⊗ Z ⟶ B)

private lemma isEquivalence_of_comp_eq {Y : SSet.{u}} [Y.Quasicategory] {a b d y b' y' : Y _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge b d} {e : Edge a d} (h : homMk e = homMk e₁ ≫ homMk e₂)
    {s₁ : Edge y b'} {s₂ : Edge b' y'} {t : Edge y y'} (σ : Edge.CompStruct s₁ s₂ t)
    (ht : t.IsEquivalence) (h₁ : s₁.edge = e₁.edge) (h₂ : s₂.edge = e₂.edge) :
    e.IsEquivalence := by
  obtain rfl : y = a := by rw [← s₁.src_eq, h₁, e₁.src_eq]
  obtain rfl : b' = b := by rw [← s₁.tgt_eq, h₁, e₁.tgt_eq]
  obtain rfl : y' = d := by rw [← s₂.tgt_eq, h₂, e₂.tgt_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, h, homMk_comp_homMk σ]
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ht

private lemma app_yonedaEquiv_pair {A W Y : SSet.{u}} {n : ℕ} (f : A ⊗ W ⟶ Y) (a : Δ[n] ⟶ A)
    (w : Δ[n] ⟶ W) : f.app _ (yonedaEquiv a, yonedaEquiv w) = yonedaEquiv (lift a w ≫ f) :=
  rfl

private lemma isEquivalence_map_id {Y V W : SSet.{u}} (f : V ⊗ W ⟶ Y) (x : V _⦋0⦌) (y : W _⦋0⦌) :
    (((Edge.id x).tensor (Edge.id y)).map f).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    ((Edge.isEquivalence_id ((x, y) : (V ⊗ W : SSet.{u}) _⦋0⦌)).map f)
  rfl

/-- The value of a map of functors at a vertex. -/
private lemma map_evalAt_edge {K : SSet.{u}} {f : K ⊗ Z ⟶ B} {G G' : (ihomFamily q f) _⦋0⦌}
    (e : Edge G G') (k : K _⦋0⦌) : (e.map (ihomFamily.evalAt q f k)).edge =
      (((Edge.id k).tensor e).map (ihomFamily.ev q f)).edge := by
  rw [Edge.map_edge, ihomFamily.evalAt_eq]
  exact congrArg (fun s ↦ (ihomFamily.ev q f).app _ (s, e.edge)) (const_app_one k e.edge)

/-- The transport homotopy lies over the counit of the coreflection. -/
lemma map_freeHomotopy_component_edge (x : P _⦋0⦌) (G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌) :
    (((R.freeHomotopy c β).component (x, G)).map q).edge =
      (((R.counit.component x).tensor (Edge.id ((ihomFamily.π q _).app _ G))).map β).edge := by
  rw [Edge.map_edge, Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    Category.assoc, freeHomotopy_h_comp, Edge.tensor_edge, Homotopy.component_edge,
    Edge.id_edge, σ_zero_eq_yonedaEquiv_const]
  refine .trans (congrArg yonedaEquiv ?_) (app_yonedaEquiv_pair _ _ _).symm
  rw [← Category.assoc]
  refine congrArg (· ≫ β) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc]
    refine congrArg (· ≫ R.counit.h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, lift_fst_assoc, const_comp]
      rfl
    · simp only [Category.assoc, lift_snd]
  · simp only [Category.assoc, lift_fst_assoc, lift_snd, const_comp]
    rfl

variable [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]

/-- **The unit of a free extension.** Let `φ : F G ⟶ M` be the adjunct of `η : G ⟶ i^* M`. If the
map `G l ⟶ G (T i l)` given by the unit of the coreflection is coCartesian, then `η` is an
equivalence at `l` if and only if `φ` is an equivalence at `i l`. -/
theorem isEquivalence_map_evalAt_iff {G : (ihomFamily q (i ▷ Z ≫ β)) _⦋0⦌}
    {M : (ihomFamily q β) _⦋0⦌} (η : Edge G ((ihomFamily.restr q i rfl).app _ M))
    (φ : Edge ((R.freeFunctor c β).app _ G) M)
    (hφ : homMk φ = homMk (η.map (R.freeFunctor c β)) ≫ homMk ((R.freeCounit c β).component M))
    (l : L _⦋0⦌) (hu : (((R.unit.component l).tensor (Edge.id G)).map
      (ihomFamily.ev q (i ▷ Z ≫ β))).IsCoCartesian q) :
    (η.map (ihomFamily.evalAt q _ l)).IsEquivalence ↔
      (φ.map (ihomFamily.evalAt q β (i.app _ l))).IsEquivalence := by
  have := quasicategory_of_innerFibration q
  obtain ⟨σ⟩ := R.nonempty_compStruct_left l
  let x := i.app _ l
  let evL := ihomFamily.ev q (i ▷ Z ≫ β)
  let evP := ihomFamily.ev q β
  let f₀ := lift (fst P _ ≫ R.right) (snd _ _) ≫ evL
  let N := (ihomFamily.restr q i rfl).app _ M
  let g := ((R.unit.component l).tensor (Edge.id G)).map evL
  let H := (R.freeHomotopy c β).component (x, G)
  let a₁ := ((Edge.id x).tensor η).map f₀
  let a₀ := ((Edge.id l).tensor η).map evL
  let r := ((R.unit.component l).tensor (Edge.id N)).map evL
  let v₀ := ((R.counit.component x).tensor (Edge.id M)).map evP
  have hp (l' : L _⦋0⦌) : evL.app _ (l', N) = evP.app _ (i.app _ l', M) :=
    congrArg (fun f ↦ f.app _ (l', M)) (ihomFamily.whiskerLeft_restr_ev (q := q) (f := β) i rfl)
  let v : Edge (f₀.app _ (x, N)) (evP.app _ (x, M)) :=
    .mk v₀.edge (v₀.src_eq.trans (hp _).symm) v₀.tgt_eq
  let z := ((Edge.id x).tensor φ).map evP
  have h₁ : homMk H ≫ homMk z = homMk a₁ ≫ homMk v :=
    R.homMk_freeHomotopy_component_comp_adjunct c β η φ hφ x v rfl
  have h₂ : homMk g ≫ homMk a₁ = homMk a₀ ≫ homMk r := by
    refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₂ := ((R.unit.component l).tensor η).map evL)
      (((Edge.CompStruct.compId (R.unit.component l)).tensor (.idComp η)).map evL).simplex
        (Edge.CompStruct.d₂ _) ((Edge.CompStruct.d₀ _).trans ?_) (Edge.CompStruct.d₁ _))).trans
      (homMk_comp_homMk (((Edge.CompStruct.idComp (R.unit.component l)).tensor
        (.compId η)).map evL)).symm
    exact congrArg (fun e ↦ evL.app _ (e, η.edge)) (σ_naturality_apply R.right 0 x).symm
  let w : Edge (evL.app _ (l, N)) (evP.app _ (x, M)) :=
    .mk (((Edge.id x).tensor (Edge.id M)).map evP).edge ((Edge.src_eq _).trans (hp _).symm)
      (Edge.tgt_eq _)
  have hw : w.IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (isEquivalence_map_id evP x M)
    rfl
  have h₃ : homMk r ≫ homMk v = homMk w := homMk_comp_homMk (.mk
    ((σ.tensor (.idComp (Edge.id M))).map evP).simplex ((Edge.CompStruct.d₂ _).trans
      (ihomFamily.ev_restr_app_one i rfl M (R.unit.component l).edge).symm)
        (Edge.CompStruct.d₀ _) (Edge.CompStruct.d₁ _))
  obtain ⟨d, hd⟩ := homMk_surjective (homMk g ≫ homMk H)
  have hdc : d.IsCoCartesian q := hu.of_compStruct (R.isCoCartesian_freeHomotopy_component c β _)
    ((homMk_comp_homMk_eq_iff _ _ _).1 hd.symm).some
  have hdq : (d.map q).IsEquivalence := by
    refine isEquivalence_of_comp_eq (e₁ := g.map q) (e₂ := H.map q)
      ((congrArg (mapHomotopyCategory q).map hd).trans (Functor.map_comp _ _ _))
        ((σ.tensor (.idComp (Edge.id ((ihomFamily.π q _).app _ G)))).map β)
          (isEquivalence_map_id _ _ _) ?_ ?_
    · refine .trans ?_ (congrArg (fun f ↦ f.app (Opposite.op ⦋1⦌) (((R.unit.component l).edge,
        (Edge.id G).edge) : (L ⊗ ihomFamily q (i ▷ Z ≫ β) : SSet.{u}) _⦋1⦌))
          (ihomFamily.ev_comp q (i ▷ Z ≫ β))).symm
      exact congrArg (fun e ↦ β.app _ (i.app _ (R.unit.component l).edge, e))
        (σ_naturality_apply (ihomFamily.π q (i ▷ Z ≫ β)) 0 G).symm
    · exact (R.map_freeHomotopy_component_edge c β x G).symm
  have hde := (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map d q).2 ⟨hdc, hdq⟩
  have h : homMk d ≫ homMk z = homMk a₀ ≫ homMk w :=
    (congrArg (· ≫ homMk z) hd).trans ((Category.assoc _ _ _).trans
      ((congrArg (homMk g ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ homMk v) h₂).trans ((Category.assoc _ _ _).trans
          (congrArg (homMk a₀ ≫ ·) h₃))))))
  have hz : (φ.map (ihomFamily.evalAt q β (i.app _ l))).edge = z.edge :=
    map_evalAt_edge φ x
  have ha : (η.map (ihomFamily.evalAt q _ l)).edge = a₀.edge :=
    map_evalAt_edge η l
  rw [Edge.isEquivalence_iff_of_edge_eq hz, Edge.isEquivalence_iff_of_edge_eq ha]
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hde hw ⊢
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  rw [← isIso_comp_right_iff _ (homMk w), ← h, isIso_comp_left_iff]
  exact Iff.rfl


end SSet.Coreflection
