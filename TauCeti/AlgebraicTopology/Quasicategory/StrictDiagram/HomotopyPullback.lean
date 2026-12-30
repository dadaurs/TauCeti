/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.ModelHomotopy
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible

/-!
# Homotopy pullbacks of levelwise equivalences

Let `a : P ⟶ Y` and `b : Q ⟶ Y` be levelwise equivalences of functors to quasicategories. The
triples of a point `p` of `P`, a point `q` of `Q` and an equivalence `a p ⟶ b q` form a functor with
levelwise equivalences to `P` and `Q`. It follows that levelwise equivalent functors are connected
by a span of levelwise equivalences.

## Main definitions and results

* `SSet.homotopyPullback a b`, `SSet.homotopyPullback.fst`, `SSet.homotopyPullback.snd`.
* `SSet.homotopyPullback.lift`: the map given by a strictly commutative square.
* `SSet.homotopyPullback.isLevelwiseEquivalence_fst`,
  `SSet.homotopyPullback.isLevelwiseEquivalence_snd`.
* `SSet.LevelwiseEquivalent.exists_span`.

## References

* J. Lurie, *Higher Topos Theory*, §A.2.4.
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite TauCeti

namespace SSet

variable {Y Y' Y'' : SSet.{v}}

/-- The map on equivalences induced by a functor. -/
noncomputable def isom.map (f : Y ⟶ Y') : (isom Y : SSet.{v}) ⟶ isom Y' :=
  Subcomplex.lift ((isom Y).ι ≫ (ihom Δ[1]).map f) ((range_le_isom_iff _).2 fun z ↦ by
    have h := ((mem_isom_obj_zero_iff _).1 z.property).map f
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h
    rw [NatTrans.comp_app_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ihomObj₀Equiv_ihom_map_app (K := Δ[1]) f z.val) _) _).symm)

@[reassoc (attr := simp)]
lemma isom.map_ι (f : Y ⟶ Y') : isom.map f ≫ (isom Y').ι = (isom Y).ι ≫ (ihom Δ[1]).map f :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
lemma isom.map_isomSource (f : Y ⟶ Y') : isom.map f ≫ isomSource Y' = isomSource Y ≫ f := by
  rw [isom.map_ι_assoc, ihom_map_evalAt, Category.assoc]

@[reassoc (attr := simp)]
lemma isom.map_isomTarget (f : Y ⟶ Y') : isom.map f ≫ isomTarget Y' = isomTarget Y ≫ f := by
  rw [isom.map_ι_assoc, ihom_map_evalAt, Category.assoc]

@[simp]
lemma isom.map_id : isom.map (𝟙 Y) = 𝟙 _ := by
  rw [← cancel_mono (isom Y).ι]; simp

lemma isom.map_comp (f : Y ⟶ Y') (g : Y' ⟶ Y'') : isom.map (f ≫ g) = isom.map f ≫ isom.map g := by
  rw [← cancel_mono (isom Y'').ι]; simp

/-- The identity equivalences. -/
noncomputable def isom.const (Y : SSet.{v}) : Y ⟶ isom Y :=
  Subcomplex.lift _ (isom.range_constMaps_le (C := Y))

@[reassoc (attr := simp)]
lemma isom.const_isomSource : isom.const Y ≫ isomSource Y = 𝟙 _ := by simp [isom.const]

@[reassoc (attr := simp)]
lemma isom.const_isomTarget : isom.const Y ≫ isomTarget Y = 𝟙 _ := by simp [isom.const]

lemma isom.const_ι : isom.const Y ≫ (isom Y).ι =
    MonoidalClosed.curry (CartesianMonoidalCategory.snd _ _) := by
  rw [isom.const, Subcomplex.lift_ι, constMaps_eq_curry (stdSimplex.obj₀Equiv.symm 0)]

@[reassoc (attr := simp)]
lemma isom.const_map (f : Y ⟶ Y') : isom.const Y ≫ isom.map f = f ≫ isom.const Y' := by
  rw [← cancel_mono (isom Y').ι]
  simp only [isom.const, Category.assoc, isom.map_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  rw [constMaps_eq_curry (stdSimplex.obj₀Equiv.symm 0),
    constMaps_eq_curry (stdSimplex.obj₀Equiv.symm 0), ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd]

/-- The path fibration of a categorical equivalence is a trivial fibration. -/
theorem QCat.IsCategoricalEquivalence.rlp_pathTarget {X Z : QCat.{v}} {f : X ⟶ Z}
    (hf : IsCategoricalEquivalence f) :
    (MorphismProperty.monomorphisms SSet.{v}).rlp (pathTarget f.hom) := by
  refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map _
    (fun x y ↦ isWeakHomotopyEquivalence_map_pathTarget f.hom x y
      (hf.isWeakHomotopyEquivalence_rightMappingSpace_map _ _)) fun y ↦ ?_
  obtain ⟨x, e, he⟩ := hf.exists_isEquivalence y
  obtain ⟨z, -, hz⟩ := exists_pathTarget_app_eq f.hom e he
  exact ⟨z, hz⟩

section object

variable {P Q Y K : SSet.{v}} (a : P ⟶ Y) (b : Q ⟶ Y)

/-- The simplicial set of triples of a point `p` of `P`, a point `q` of `Q` and an equivalence
`a p ⟶ b q`. -/
noncomputable def isoComma : SSet.{v} := pullback (pathTarget a) b

namespace isoComma

/-- The first projection. -/
noncomputable def fst : isoComma a b ⟶ P := pullback.fst (pathTarget a) b ≫ pullback.fst _ _

/-- The equivalence. -/
noncomputable def path : isoComma a b ⟶ isom Y := pullback.fst (pathTarget a) b ≫ pullback.snd _ _

/-- The second projection. -/
noncomputable def snd : isoComma a b ⟶ Q := pullback.snd (pathTarget a) b

@[simp]
lemma path_isomSource : path a b ≫ isomSource Y = fst a b ≫ a :=
  (Category.assoc (pullback.fst (pathTarget a) b) _ _).trans
    ((congrArg (_ ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)

@[simp]
lemma path_isomTarget : path a b ≫ isomTarget Y = snd a b ≫ b :=
  (Category.assoc (pullback.fst (pathTarget a) b) _ _).trans pullback.condition

variable {a b}

/-- The universal property of the simplicial set of triples. -/
noncomputable def lift (p : K ⟶ P) (h : K ⟶ isom Y) (q : K ⟶ Q) (h₀ : h ≫ isomSource Y = p ≫ a)
    (h₁ : h ≫ isomTarget Y = q ≫ b) : K ⟶ isoComma a b :=
  pullback.lift (pullback.lift p h h₀.symm) q (by rw [pullback.lift_snd_assoc, h₁])

@[reassoc (attr := simp)]
lemma lift_fst (p : K ⟶ P) (h : K ⟶ isom Y) (q : K ⟶ Q) (h₀ h₁) :
    lift (a := a) (b := b) p h q h₀ h₁ ≫ fst a b = p :=
  (pullback.lift_fst_assoc (f := pathTarget a) (g := b) _ _ _ _).trans (pullback.lift_fst _ _ _)

@[reassoc (attr := simp)]
lemma lift_path (p : K ⟶ P) (h : K ⟶ isom Y) (q : K ⟶ Q) (h₀ h₁) :
    lift (a := a) (b := b) p h q h₀ h₁ ≫ path a b = h :=
  (pullback.lift_fst_assoc (f := pathTarget a) (g := b) _ _ _ _).trans (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
lemma lift_snd (p : K ⟶ P) (h : K ⟶ isom Y) (q : K ⟶ Q) (h₀ h₁) :
    lift (a := a) (b := b) p h q h₀ h₁ ≫ snd a b = q :=
  pullback.lift_snd (f := pathTarget a) (g := b) _ _ _

lemma hom_ext {f g : K ⟶ isoComma a b} (h : f ≫ fst a b = g ≫ fst a b)
    (h' : f ≫ path a b = g ≫ path a b) (h'' : f ≫ snd a b = g ≫ snd a b) : f = g :=
  pullback.hom_ext (pullback.hom_ext ((Category.assoc _ _ _).trans (h.trans
    (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans (h'.trans
      (Category.assoc _ _ _).symm))) h''

end isoComma

/-- The second projection of the simplicial set of triples is an equivalence if `a` is. -/
theorem isCategoricalEquivalence_isoComma_snd {P Q Y : QCat.{v}} {a : P ⟶ Y} {b : Q ⟶ Y}
    (ha : QCat.IsCategoricalEquivalence a) :
    ∃ _ : Quasicategory (isoComma a.hom b.hom),
      QCat.IsCategoricalEquivalence (X := ⟨isoComma a.hom b.hom, inferInstance⟩) (Y := Q)
        (ObjectProperty.homMk (isoComma.snd a.hom b.hom)) := by
  have h₂ : (MorphismProperty.monomorphisms SSet.{v}).rlp (isoComma.snd a.hom b.hom) :=
    MorphismProperty.pullback_snd _ _ ha.rlp_pathTarget
  have := (CategoricalFibration.of_rlp_monomorphisms h₂).toInnerFibration
  have hE : Quasicategory (isoComma a.hom b.hom) :=
    quasicategory_of_innerFibration (isoComma.snd a.hom b.hom)
  exact ⟨hE, .of_rlp_monomorphisms h₂⟩

/-- The projections of the simplicial set of triples are equivalences. -/
theorem isCategoricalEquivalence_isoComma {P Q Y : QCat.{v}} {a : P ⟶ Y} {b : Q ⟶ Y}
    (ha : QCat.IsCategoricalEquivalence a) (hb : QCat.IsCategoricalEquivalence b) :
    ∃ _ : Quasicategory (isoComma a.hom b.hom),
      QCat.IsCategoricalEquivalence (X := ⟨isoComma a.hom b.hom, inferInstance⟩) (Y := P)
        (ObjectProperty.homMk (isoComma.fst a.hom b.hom)) ∧
      QCat.IsCategoricalEquivalence (X := ⟨isoComma a.hom b.hom, inferInstance⟩) (Y := Q)
        (ObjectProperty.homMk (isoComma.snd a.hom b.hom)) := by
  obtain ⟨hE, h₃⟩ := isCategoricalEquivalence_isoComma_snd (b := b) ha
  refine ⟨hE, ?_, h₃⟩
  have hw : QCat.IsCategoricalEquivalence (X := ⟨isoComma a.hom b.hom, inferInstance⟩)
      (Y := ⟨isom Y.obj, inferInstance⟩) (ObjectProperty.homMk (isoComma.path a.hom b.hom)) := by
    refine .of_comp_right (Z := Y) (g := ObjectProperty.homMk (isomTarget Y.obj))
      (.of_rlp_monomorphisms (X := ⟨isom Y.obj, inferInstance⟩)
        (p := ObjectProperty.homMk (isomTarget Y.obj))
        (isom.rlp_evalAt (C := Y.obj) 1)) ?_
    exact (congrArg QCat.IsCategoricalEquivalence
      (ObjectProperty.hom_ext _ (isoComma.path_isomTarget a.hom b.hom))).mpr (h₃.comp hb)
  refine .of_comp_right ha ?_
  exact (congrArg QCat.IsCategoricalEquivalence
    (ObjectProperty.hom_ext _ (isoComma.path_isomSource a.hom b.hom))).mp
      (hw.comp (.of_rlp_monomorphisms (X := ⟨isom Y.obj, inferInstance⟩) (Y := Y)
        (p := ObjectProperty.homMk (isomSource Y.obj)) (isom.rlp_evalAt (C := Y.obj) 0)))

end object

variable {L : Type u} [Category.{v} L] {P Q Y : L ⥤ SSet.{v}} (a : P ⟶ Y) (b : Q ⟶ Y)

/-- The functor of triples of a point `p` of `P`, a point `q` of `Q` and an equivalence
`a p ⟶ b q`. -/
@[expose, simps]
noncomputable def homotopyPullback : L ⥤ SSet.{v} where
  obj l := isoComma (a.app l) (b.app l)
  map f := isoComma.lift (isoComma.fst _ _ ≫ P.map f) (isoComma.path _ _ ≫ isom.map (Y.map f))
    (isoComma.snd _ _ ≫ Q.map f)
    (by rw [Category.assoc, isom.map_isomSource, ← Category.assoc, isoComma.path_isomSource,
      Category.assoc, Category.assoc, a.naturality])
    (by rw [Category.assoc, isom.map_isomTarget, ← Category.assoc, isoComma.path_isomTarget,
      Category.assoc, Category.assoc, b.naturality])
  map_id l := isoComma.hom_ext (by simp) (by simp) (by simp)
  map_comp f g := by
    apply isoComma.hom_ext
    · simp
    · simp [isom.map_comp]
    · simp

namespace homotopyPullback

/-- The first projection. -/
@[expose]
noncomputable def fst : homotopyPullback a b ⟶ P where
  app _ := isoComma.fst _ _
  naturality _ _ _ := isoComma.lift_fst _ _ _ _ _

/-- The second projection. -/
@[expose]
noncomputable def snd : homotopyPullback a b ⟶ Q where
  app _ := isoComma.snd _ _
  naturality _ _ _ := isoComma.lift_snd _ _ _ _ _

variable {a b} in
/-- The map to the homotopy pullback given by a commutative square. -/
@[expose]
noncomputable def lift {V : L ⥤ SSet.{v}} (p : V ⟶ P) (q : V ⟶ Q) (h : p ≫ a = q ≫ b) :
    V ⟶ homotopyPullback a b where
  app l := isoComma.lift (p.app l) ((p ≫ a).app l ≫ isom.const _) (q.app l)
    (by rw [Category.assoc, isom.const_isomSource, Category.comp_id, NatTrans.comp_app])
    (by rw [Category.assoc, isom.const_isomTarget, Category.comp_id, h, NatTrans.comp_app])
  naturality l l' f := by
    unfold homotopyPullback
    dsimp only
    apply isoComma.hom_ext
    · simp
    · simp
    · simp

variable {a b} in
@[reassoc (attr := simp)]
lemma lift_fst {V : L ⥤ SSet.{v}} (p : V ⟶ P) (q : V ⟶ Q) (h : p ≫ a = q ≫ b) :
    lift p q h ≫ fst a b = p :=
  NatTrans.ext (funext fun l ↦ isoComma.lift_fst (p.app l)
    ((p ≫ a).app l ≫ isom.const _) (q.app l)
      (by rw [Category.assoc, isom.const_isomSource, Category.comp_id, NatTrans.comp_app])
        (by rw [Category.assoc, isom.const_isomTarget, Category.comp_id, h, NatTrans.comp_app]))

variable {a b} in
@[reassoc (attr := simp)]
lemma lift_snd {V : L ⥤ SSet.{v}} (p : V ⟶ P) (q : V ⟶ Q) (h : p ≫ a = q ≫ b) :
    lift p q h ≫ snd a b = q :=
  NatTrans.ext (funext fun l ↦ isoComma.lift_snd (p.app l)
    ((p ≫ a).app l ≫ isom.const _) (q.app l)
      (by rw [Category.assoc, isom.const_isomSource, Category.comp_id, NatTrans.comp_app])
        (by rw [Category.assoc, isom.const_isomTarget, Category.comp_id, h, NatTrans.comp_app]))

/-- The second projection is a levelwise equivalence if `a` is. -/
theorem isLevelwiseEquivalence_snd_of_left {a : P ⟶ Y} (ha : IsLevelwiseEquivalence a)
    [hQ : ∀ l, Quasicategory (Q.obj l)] : IsLevelwiseEquivalence (snd a b) :=
  have := ha.1
  have := ha.2.1
  have h l := isCategoricalEquivalence_isoComma_snd (b := (ObjectProperty.homMk (b.app l) :
    (⟨Q.obj l, inferInstance⟩ : QCat.{v}) ⟶ ⟨Y.obj l, inferInstance⟩)) (ha.2.2 l)
  ⟨fun l ↦ (h l).choose, hQ, fun l ↦ (h l).choose_spec⟩

variable {a b} (ha : IsLevelwiseEquivalence a) (hb : IsLevelwiseEquivalence b)

include ha hb

/-- The first projection is a levelwise equivalence. -/
theorem isLevelwiseEquivalence_fst : IsLevelwiseEquivalence (fst a b) :=
  have h l := isCategoricalEquivalence_isoComma (ha.2.2 l) (hb.2.2 l)
  ⟨fun l ↦ (h l).choose, ha.1, fun l ↦ (h l).choose_spec.1⟩

/-- The second projection is a levelwise equivalence. -/
theorem isLevelwiseEquivalence_snd : IsLevelwiseEquivalence (snd a b) :=
  have h l := isCategoricalEquivalence_isoComma (ha.2.2 l) (hb.2.2 l)
  ⟨fun l ↦ (h l).choose, hb.1, fun l ↦ (h l).choose_spec.2⟩

end homotopyPullback

/-- The composition of levelwise equivalences. -/
lemma IsLevelwiseEquivalence.comp {S S' S'' : L ⥤ SSet.{v}} {θ : S ⟶ S'} {θ' : S' ⟶ S''}
    (h : IsLevelwiseEquivalence θ) (h' : IsLevelwiseEquivalence θ') :
    IsLevelwiseEquivalence (θ ≫ θ') :=
  ⟨h.1, h'.2.1, fun l ↦ (h.2.2 l).comp (h'.2.2 l)⟩

lemma isLevelwiseEquivalence_id (S : L ⥤ SSet.{v}) [h : ∀ l, Quasicategory (S.obj l)] :
    IsLevelwiseEquivalence (𝟙 S) :=
  ⟨h, h, fun _ ↦ .id _⟩

/-- **Levelwise equivalent functors are connected by a span.** -/
theorem LevelwiseEquivalent.exists_span {S S' : L ⥤ SSet.{v}} (h : LevelwiseEquivalent S S')
    [hS : ∀ l, Quasicategory (S.obj l)] :
    ∃ (P : L ⥤ SSet.{v}) (a : P ⟶ S) (b : P ⟶ S'),
      IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b := by
  suffices ((∀ l, Quasicategory (S.obj l)) ↔ ∀ l, Quasicategory (S'.obj l)) ∧
      ((∀ l, Quasicategory (S.obj l)) → ∃ (P : L ⥤ SSet.{v}) (a : P ⟶ S) (b : P ⟶ S'),
        IsLevelwiseEquivalence a ∧ IsLevelwiseEquivalence b) from this.2 hS
  clear hS
  induction h with
  | rel S S' h =>
    obtain ⟨θ, hθ⟩ := h
    exact ⟨⟨fun _ ↦ hθ.2.1, fun _ ↦ hθ.1⟩, fun _ ↦ ⟨S, 𝟙 _, θ, isLevelwiseEquivalence_id S, hθ⟩⟩
  | refl S => exact ⟨.rfl, fun _ ↦ ⟨S, 𝟙 _, 𝟙 _, isLevelwiseEquivalence_id S,
      isLevelwiseEquivalence_id S⟩⟩
  | symm _ _ _ h =>
    refine ⟨h.1.symm, fun h' ↦ ?_⟩
    obtain ⟨P, a, b, ha, hb⟩ := h.2 (h.1.2 h')
    exact ⟨P, b, a, hb, ha⟩
  | trans _ _ _ _ _ h h' =>
    refine ⟨h.1.trans h'.1, fun hS ↦ ?_⟩
    obtain ⟨P, a, b, ha, hb⟩ := h.2 hS
    obtain ⟨P', a', b', ha', hb'⟩ := h'.2 (h.1.1 hS)
    exact ⟨homotopyPullback b a', homotopyPullback.fst b a' ≫ a, homotopyPullback.snd b a' ≫ b',
      (homotopyPullback.isLevelwiseEquivalence_fst hb ha').comp ha,
      (homotopyPullback.isLevelwiseEquivalence_snd hb ha').comp hb'⟩

end SSet

end
