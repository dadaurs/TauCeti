/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.OneTriangle
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Precomposition
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.MappingSpace
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverSimplex
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory.Homotopy
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Bifunctor
import TauCeti.AlgebraicTopology.Quasicategory.Monad.Comparison

/-!
# Adjunctions relative to a base

Let `p : C ⟶ S` and `q : D ⟶ S` be inner fibrations. We consider functors `F : C ⟶ D` and
`G : D ⟶ C` over `S`, with a unit and a counit which are homotopies over `S` and satisfy the
triangle identity for `G` by a homotopy over `S`
(`SSet.RelativeAdjunction`). These data can be pulled back along any map to `S`. If moreover
the composites `F c ⟶ F G F c ⟶ F c` are equivalences then `F` is left adjoint to `G`, also after
every pullback, so that `F` is left adjoint to `G` relative to `S` in the sense of Lurie. The second
triangle identity does not have to be given, as the endomorphism `F ⟶ F G F ⟶ F` is idempotent.

A left adjoint relative to `S` preserves coCartesian edges
(`SSet.RelativeAdjunction.isCoCartesian_map`). This is seen on simplices of `S`, where coCartesian
edges are those which the later vertices see as equivalences.

## Main definitions

* `SSet.RelativeAdjunction p q`: functors over `S` with a unit, a counit and one triangle.
* `SSet.RelativeAdjunction.pullback`: the pullback along a map to `S`.
* `SSet.RelativeAdjunction.adjunction`: the adjunction of quasicategories.

## Main results

* `SSet.RelativeAdjunction.isCoCartesian_map`: relative left adjoints preserve coCartesian edges.

## References

* J. Lurie, *Higher Algebra*, §7.3.2, Definition 7.3.2.2 and Proposition 7.3.2.6.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

open HomotopyCategory

variable {C D S : SSet.{u}}

/-- Functors `left : C ⟶ D` and `right : D ⟶ C` over `S`, with a unit and a counit over `S` and
a homotopy over `S` for the triangle identity `right ⟶ right ∘ left ∘ right ⟶ right`. -/
structure RelativeAdjunction (p : C ⟶ S) (q : D ⟶ S) where
  /-- The left adjoint. -/
  left : C ⟶ D
  /-- The right adjoint. -/
  right : D ⟶ C
  left_comp : left ≫ q = p
  right_comp : right ≫ p = q
  /-- The unit. -/
  unit : Homotopy (𝟙 C) (left ≫ right)
  /-- The counit. -/
  counit : Homotopy (right ≫ left) (𝟙 D)
  unit_comp : unit.h ≫ p = fst _ _ ≫ p
  counit_comp : counit.h ≫ q = fst _ _ ≫ q
  /-- The triangle identity for the right adjoint. -/
  triangle : D ⊗ Δ[2] ⟶ C
  δ_two_triangle : D ◁ stdSimplex.δ 2 ≫ triangle = right ▷ _ ≫ unit.h
  δ_zero_triangle : D ◁ stdSimplex.δ 0 ≫ triangle = counit.h ≫ right
  δ_one_triangle : D ◁ stdSimplex.δ 1 ≫ triangle = fst _ _ ≫ right
  triangle_comp : triangle ≫ p = fst _ _ ≫ q

/-- Whether a composite in the homotopy category is an isomorphism depends only on the underlying
`1`-simplices. -/
lemma isIso_homMk_comp_homMk_of_edge_eq {X : SSet.{u}}
    {x y z x' y' z' : X _⦋0⦌} {e : X.Edge x y} {f : X.Edge y z} {e' : X.Edge x' y'}
    {f' : X.Edge y' z'} (he : e.edge = e'.edge) (hf : f.edge = f'.edge)
    (h : IsIso (homMk e ≫ homMk f)) : IsIso (homMk e' ≫ homMk f') := by
  obtain rfl : x = x' := by rw [← e.src_eq, ← e'.src_eq, he]
  obtain rfl : y = y' := by rw [← e.tgt_eq, ← e'.tgt_eq, he]
  obtain rfl : z = z' := by rw [← f.tgt_eq, ← f'.tgt_eq, hf]
  obtain rfl : e = e' := Edge.ext he
  obtain rfl : f = f' := Edge.ext hf
  exact h

namespace RelativeAdjunction

attribute [reassoc (attr := simp)] left_comp right_comp unit_comp counit_comp δ_two_triangle
  δ_zero_triangle δ_one_triangle triangle_comp

variable {p : C ⟶ S} {q : D ⟶ S} (A : RelativeAdjunction p q)

/-- The composite `F c ⟶ F G F c ⟶ F c` of the unit and the counit, in the homotopy category. -/
noncomputable def zigzag (c : C _⦋0⦌) :
    HomotopyCategory.mk (A.left.app _ c) ⟶ HomotopyCategory.mk (A.left.app _ c) :=
  homMk ((A.unit.component c).map A.left) ≫ homMk (A.counit.component (A.left.app _ c))

lemma zigzag_def (c : C _⦋0⦌) : A.zigzag c =
    homMk ((A.unit.component c).map A.left) ≫ homMk (A.counit.component (A.left.app _ c)) :=
  (rfl)

section Adjunction

variable [C.Quasicategory] [D.Quasicategory]

open Homotopy in
/-- The adjunction given by a relative adjunction, if the composites `F c ⟶ F G F c ⟶ F c` are
equivalences. -/
noncomputable def adjunction (h : ∀ c, IsIso (A.zigzag c)) :
    Bicategory.Adjunction (B := QCat.{u}) (a := ⟨C, inferInstance⟩) (b := ⟨D, inferInstance⟩)
      (ObjectProperty.homMk A.left) (ObjectProperty.homMk A.right) :=
  .ofHomotopiesOfIsIso A.unit A.counit h
    ((homotopyClass₂_comp_eq_id_iff _ _).2 ((homMk_comp_eq_id_iff _ _).2
      ⟨A.triangle, by simp, by simp, by simp⟩))

/-- The unit of the adjunction of homotopy categories given by a relative adjunction. -/
lemma mapHomotopyCategory_adjunction_unit_app (h : ∀ c, IsIso (A.zigzag c)) (c : C _⦋0⦌) :
    (A.adjunction h).mapHomotopyCategory.unit.app (HomotopyCategory.mk c) =
      homMk (A.unit.component c) :=
  (A.adjunction h).mapHomotopyCategory_unit_app_eq_component A.unit
    (Bicategory.Adjunction.ofHomotopiesOfIsIso_unit (C := ⟨C, inferInstance⟩)
      (D := ⟨D, inferInstance⟩) (F := ObjectProperty.homMk A.left)
      (G := ObjectProperty.homMk A.right) A.unit A.counit h _).symm c

/-- The counit of the adjunction of homotopy categories given by a relative adjunction. -/
lemma mapHomotopyCategory_adjunction_counit_app (h : ∀ c, IsIso (A.zigzag c)) (d : D _⦋0⦌) :
    (A.adjunction h).mapHomotopyCategory.counit.app (HomotopyCategory.mk d) =
      homMk (A.counit.component d) :=
  (A.adjunction h).mapHomotopyCategory_counit_app_eq_component A.counit
    (Bicategory.Adjunction.ofHomotopiesOfIsIso_counit (C := ⟨C, inferInstance⟩)
      (D := ⟨D, inferInstance⟩) (F := ObjectProperty.homMk A.left)
      (G := ObjectProperty.homMk A.right) A.unit A.counit h _).symm d

open rightMappingSpace in
/-- A left adjoint `F` sends an edge `e : x ⟶ y` to one which `z` sees as an equivalence if the
image of `z` under the right adjoint sees `e` as an equivalence. -/
lemma isWeakHomotopyEquivalence_precomp_map (h : ∀ c, IsIso (A.zigzag c)) {x y : C _⦋0⦌}
    (e : C.Edge x y) (z : D _⦋0⦌)
    (he : IsWeakHomotopyEquivalence (precomp (A.right.app _ z) e)) :
    IsWeakHomotopyEquivalence (precomp z (e.map A.left)) := by
  have hiso (c : C _⦋0⦌) : IsIso (mapClass (A.left.app _ c) z A.right ≫
      precompClass (A.right.app _ z) (homMk (A.unit.component c))) := by
    rw [mapClass_def, precompClass_homMk, ← SpacesΔ.homotopyClass_comp,
      SpacesΔ.isIso_homotopyClass_iff]
    exact (A.adjunction h).isWeakHomotopyEquivalence_map_comp_precomp c z _
      (A.mapHomotopyCategory_adjunction_unit_app h c)
  rw [← isIso_precompClass_iff] at he ⊢
  have hx := hiso x
  have hy := hiso y
  suffices precompClass z (homMk (e.map A.left)) ≫ mapClass (A.left.app _ x) z A.right ≫
      precompClass (A.right.app _ z) (homMk (A.unit.component x)) =
      (mapClass (A.left.app _ y) z A.right ≫
        precompClass (A.right.app _ z) (homMk (A.unit.component y))) ≫
        precompClass (A.right.app _ z) (homMk e) by
    have : IsIso (precompClass z (homMk (e.map A.left)) ≫ mapClass (A.left.app _ x) z A.right ≫
      precompClass (A.right.app _ z) (homMk (A.unit.component x))) := by
      rw [this]; infer_instance
    exact IsIso.of_isIso_comp_right _ (mapClass (A.left.app _ x) z A.right ≫
      precompClass (A.right.app _ z) (homMk (A.unit.component x)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (mapClass_precompClass z A.right (homMk (e.map A.left))).symm).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine (precompClass_comp _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (precompClass_comp _ _ _))
  exact (Homotopy.homMk_component_naturality A.unit e).symm

end Adjunction

section Pullback

variable {S' C' D' : SSet.{u}} {b : S' ⟶ S} {p' : C' ⟶ S'} {q' : D' ⟶ S'} {s : C' ⟶ C} {t : D' ⟶ D}
  (hp : IsPullback s p' p b) (hq : IsPullback t q' q b)

/-- The base change of a relative adjunction along a map of bases, for given pullback squares. -/
noncomputable def baseChange : RelativeAdjunction p' q' where
  left := hq.lift (s ≫ A.left) p' (by simp [hp.w])
  right := hp.lift (t ≫ A.right) q' (by simp [hq.w])
  left_comp := hq.lift_snd _ _ _
  right_comp := hp.lift_snd _ _ _
  unit := .mk' (hp.lift (s ▷ _ ≫ A.unit.h) (fst _ _ ≫ p') (by simp [hp.w]))
    (hp.hom_ext (by simp [ι₀_comp_assoc]) (by simp)) (hp.hom_ext (by simp) (by simp))
  counit := .mk' (hq.lift (t ▷ _ ≫ A.counit.h) (fst _ _ ≫ q') (by simp [hq.w]))
    (hq.hom_ext (by simp) (by simp)) (hq.hom_ext (by simp) (by simp))
  unit_comp := hp.lift_snd _ _ _
  counit_comp := hq.lift_snd _ _ _
  triangle := hp.lift (t ▷ _ ≫ A.triangle) (fst _ _ ≫ q') (by simp [hq.w])
  δ_two_triangle := by
    refine hp.hom_ext ?_ (by simp)
    rw [Category.assoc, hp.lift_fst, whisker_exchange_assoc, δ_two_triangle, Category.assoc,
      Homotopy.mk'_h, hp.lift_fst, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      hp.lift_fst]
  δ_zero_triangle := hp.hom_ext (by simp [whisker_exchange_assoc]) (by simp)
  δ_one_triangle := hp.hom_ext (by simp [whisker_exchange_assoc]) (by simp)
  triangle_comp := hp.lift_snd _ _ _

@[reassoc (attr := simp)]
lemma baseChange_left_fst : (A.baseChange hp hq).left ≫ t = s ≫ A.left :=
  hq.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma baseChange_right_fst : (A.baseChange hp hq).right ≫ s = t ≫ A.right :=
  hp.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma baseChange_unit_h_fst : (A.baseChange hp hq).unit.h ≫ s = s ▷ _ ≫ A.unit.h :=
  hp.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma baseChange_counit_h_fst : (A.baseChange hp hq).counit.h ≫ t = t ▷ _ ≫ A.counit.h :=
  hq.lift_fst _ _ _

/-- The unit of the base change of a relative adjunction. -/
lemma fst_baseChange_unit_component_edge (c : C' _⦋0⦌) :
    s.app _ ((A.baseChange hp hq).unit.component c).edge =
      (A.unit.component (s.app _ c)).edge := by
  rw [Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
    baseChange_unit_h_fst, lift_whiskerRight_assoc, const_comp]

/-- The counit of the base change of a relative adjunction. -/
lemma fst_baseChange_counit_component_edge (d : D' _⦋0⦌) :
    t.app _ ((A.baseChange hp hq).counit.component d).edge =
      (A.counit.component (t.app _ d)).edge := by
  rw [Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc,
    baseChange_counit_h_fst, lift_whiskerRight_assoc, const_comp]

variable (b) in
/-- The pullback of a relative adjunction along a map of bases. -/
noncomputable def pullback :
    RelativeAdjunction (Limits.pullback.snd p b) (Limits.pullback.snd q b) :=
  A.baseChange (.of_hasPullback p b) (.of_hasPullback q b)

variable (b)

@[reassoc (attr := simp)]
lemma pullback_left_fst : (A.pullback b).left ≫ pullback.fst q b = pullback.fst p b ≫ A.left :=
  A.baseChange_left_fst _ _

@[reassoc (attr := simp)]
lemma pullback_right_fst :
    (A.pullback b).right ≫ pullback.fst p b = pullback.fst q b ≫ A.right :=
  A.baseChange_right_fst _ _

lemma pullback_left : (A.pullback b).left =
    pullback.lift (pullback.fst p b ≫ A.left) (pullback.snd p b) (by simp [pullback.condition]) :=
  pullback.hom_ext (by simp) (by simp)

lemma pullback_right : (A.pullback b).right =
    pullback.lift (pullback.fst q b ≫ A.right) (pullback.snd q b)
      (by simp [pullback.condition]) :=
  pullback.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
lemma pullback_unit_h_fst :
    (A.pullback b).unit.h ≫ pullback.fst p b = pullback.fst p b ▷ _ ≫ A.unit.h :=
  A.baseChange_unit_h_fst _ _

@[reassoc (attr := simp)]
lemma pullback_counit_h_fst :
    (A.pullback b).counit.h ≫ pullback.fst q b = pullback.fst q b ▷ _ ≫ A.counit.h :=
  A.baseChange_counit_h_fst _ _

variable {b}

/-- The components of a homotopy over the base lie over identities. -/
lemma _root_.SSet.Homotopy.isEquivalence_map_component {Y Y' Z : SSet.{u}}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z} {a b : Y' ⟶ Y} (H : Homotopy a b) (hH : H.h ≫ g = fst _ _ ≫ g')
    (y : Y' _⦋0⦌) : ((H.component y).map g).IsEquivalence := by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (g'.app _ y))
  rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, hH,
    lift_fst_assoc, const_comp, yonedaEquiv_const_one]

/-- The composites `F c ⟶ F G F c ⟶ F c` lie over equivalences of the base. -/
lemma isIso_map_zigzag [S.Quasicategory] (c : C _⦋0⦌) :
    IsIso ((mapHomotopyCategory q).map (A.zigzag c)) := by
  have h₁ : IsIso (homMk (((A.unit.component c).map A.left).map q)) := by
    rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (A.unit.isEquivalence_map_component A.unit_comp c)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app A.left_comp _) _).symm
  have h₂ : IsIso (homMk ((A.counit.component (A.left.app _ c)).map q)) := by
    rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    exact A.counit.isEquivalence_map_component A.counit_comp _
  rw [zigzag_def, Functor.map_comp]
  exact IsIso.comp_isIso' h₁ h₂

/-- The composites `F c ⟶ F G F c ⟶ F c` remain equivalences after base change. -/
lemma isIso_zigzag_baseChange [S.Quasicategory] [D.Quasicategory] [InnerFibration q]
    [S'.Quasicategory] (h : ∀ c, IsIso (A.zigzag c)) (c : C' _⦋0⦌) :
    IsIso ((A.baseChange hp hq).zigzag c) := by
  have : InnerFibration q' := .of_isPullback hq
  have := quasicategory_of_innerFibration q'
  obtain ⟨m, hm⟩ := homMk_surjective ((A.baseChange hp hq).zigzag c)
  have hm' : homMk (m.map t) = (mapHomotopyCategory t).map
      ((A.baseChange hp hq).zigzag c) := by rw [← hm]; rfl
  have hfst : IsIso (homMk (m.map t)) := by
    rw [hm', zigzag, Functor.map_comp]
    refine isIso_homMk_comp_homMk_of_edge_eq ?_ ?_ (h (s.app _ c))
    · exact ((ConcreteCategory.congr_hom (NatTrans.congr_app (A.baseChange_left_fst hp hq) _)
        _).trans (congrArg (A.left.app _) (A.fst_baseChange_unit_component_edge hp hq c))).symm
    · refine Eq.trans ?_ (A.fst_baseChange_counit_component_edge hp hq _).symm
      exact congrArg (fun d ↦ (A.counit.component d).edge)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (A.baseChange_left_fst hp hq) _) c).symm
  rw [← hm, ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  rw [← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hfst
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map m q').2
    ⟨.of_isPullback hq (hfst.isCoCartesian q), ?_⟩
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h := (A.baseChange hp hq).isIso_map_zigzag c
  rwa [← hm] at h

variable (b) in
/-- The composites `F c ⟶ F G F c ⟶ F c` remain equivalences after pullback. -/
lemma isIso_zigzag_pullback [S.Quasicategory] [D.Quasicategory] [InnerFibration q]
    [S'.Quasicategory] (h : ∀ c, IsIso (A.zigzag c)) (c : (Limits.pullback p b) _⦋0⦌) :
    IsIso ((A.pullback b).zigzag c) :=
  A.isIso_zigzag_baseChange _ _ h c

end Pullback

/-- **Relative left adjoints preserve coCartesian edges.** -/
theorem isCoCartesian_map [S.Quasicategory] [InnerFibration p] [InnerFibration q]
    [D.Quasicategory] (h : ∀ c, IsIso (A.zigzag c)) {x y : C _⦋0⦌} {e : C.Edge x y}
    (he : e.IsCoCartesian p) : (e.map A.left).IsCoCartesian q := by
  refine Edge.isCoCartesian_of_forall_isWeakHomotopyEquivalence_precomp q _
    fun n τ x' y' z e' h₁ h₂ hz hD ↦ ?_
  have := quasicategory_of_innerFibration p
  have : InnerFibration (pullback.snd p τ) :=
    InnerFibration.of_isPullback (IsPullback.of_hasPullback p τ)
  have : (Limits.pullback p τ).Quasicategory := quasicategory_of_innerFibration (pullback.snd p τ)
  have hw : yonedaEquiv.symm e.edge ≫ p =
      yonedaEquiv.symm (stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _)) ≫ τ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← h₂]
    change _ = (pullback.snd q τ ≫ τ).app _ e'.edge
    rw [← pullback.condition, ← A.left_comp]
    exact (congrArg (q.app _) h₁).symm
  let s := yonedaEquiv (pullback.lift _ _ hw)
  have hs₁ : (pullback.fst p τ).app _ s = e.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hs₂ : (pullback.snd p τ).app _ s = stdSimplex.edge (n + 2) 0 1 (Fin.zero_le _) := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  let e₀ := Edge.mk' s
  have he₀ : (e₀.map (A.pullback τ).left).edge = e'.edge := by
    change (A.pullback τ).left.app _ s = e'.edge
    apply yonedaEquiv.symm.injective
    ext1
    · refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← NatTrans.comp_app_apply, pullback_left_fst, NatTrans.comp_app_apply, hs₁]
      exact h₁.symm
    · refine yonedaEquiv.injective ?_
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        ← NatTrans.comp_app_apply, left_comp, hs₂]
      exact h₂.symm
  have hc : e₀.IsCoCartesian (pullback.snd p τ) :=
    .of_isPullback (IsPullback.of_hasPullback p τ) (he.of_edge_eq hs₁.symm)
  have hr := (A.pullback τ).isWeakHomotopyEquivalence_precomp_map
    (A.isIso_zigzag_pullback τ h) e₀ z (hc.isWeakHomotopyEquivalence_precomp _ (by
      refine (Fin.le_last _).trans_eq ?_
      rw [← NatTrans.comp_app_apply, right_comp, hz, Equiv.apply_symm_apply]))
  obtain rfl := (e₀.map (A.pullback τ).left).src_eq.symm.trans
    ((congrArg ((Limits.pullback q τ).δ 1) he₀).trans e'.src_eq)
  obtain rfl := (e₀.map (A.pullback τ).left).tgt_eq.symm.trans
    ((congrArg ((Limits.pullback q τ).δ 0) he₀).trans e'.tgt_eq)
  obtain rfl : e₀.map (A.pullback τ).left = e' := Edge.ext he₀
  exact hr

end RelativeAdjunction

end SSet
