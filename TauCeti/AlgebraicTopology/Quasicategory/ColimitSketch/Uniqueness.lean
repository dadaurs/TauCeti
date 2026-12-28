/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.LocalEquivalence

/-!
# Uniqueness of presented quasicategories

Let `k : X ⟶ T` be a local equivalence from a sketch to a quasicategory with colimits. Restriction
along `k` is a trivial fibration from the colimit preserving functors on `T` to the continuous
functors on `X`. It follows that `T` is determined by `X` up to categorical equivalence, and that it
is invariant under equivalences of sketches.

## Main results

* `SSet.ColimitSketch.IsLocalEquivalence.rlp_restrict`: restriction is a trivial fibration.
* `SSet.ColimitSketch.IsLocalEquivalence.nonempty_iso`: colimit preserving functors on `T` are
  equivalent if their restrictions are.
* `SSet.ColimitSketch.IsLocalEquivalence.exists_isCategoricalEquivalence`: the invariance.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial

namespace SSet.ColimitSketch

open QCat

variable {ι : Type w'} {K : ι → SSet.{u}} {X Y : ColimitSketch K} {k : X.carrier ⟶ Y.carrier}

/-- Restriction of continuous functors along a map which preserves continuity. The two sketches may
have distinguished cocones of different shapes. -/
@[expose]
noncomputable def restrictFunctors {ι' : Type*} {K' : ι' → SSet.{u}} {X : ColimitSketch K}
    {Y : ColimitSketch K'} (k : X.carrier ⟶ Y.carrier) {D : SSet.{u}}
    (hk : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (k ≫ f)) :
    (Y.functors D : SSet) ⟶ (X.functors D : SSet) :=
  fullEnhancedSubcategory.map ((pre k).app D) fun F hF ↦ by
    obtain ⟨f, rfl⟩ := (ihomObj₀Equiv _ _).symm.surjective F
    rw [Equiv.apply_symm_apply] at hF
    rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply]
    exact hk _ hF

lemma restrictFunctors_ι {ι' : Type*} {K' : ι' → SSet.{u}} {X : ColimitSketch K}
    {Y : ColimitSketch K'} (k : X.carrier ⟶ Y.carrier) {D : SSet.{u}}
    (hk : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (k ≫ f)) :
    restrictFunctors k hk ≫ (X.functors D).ι = (Y.functors D).ι ≫ (pre k).app D :=
  fullEnhancedSubcategory.map_ι _ _

/-- Restriction of continuous functors along a local equivalence. -/
noncomputable abbrev IsLocalEquivalence.restrict (hk : IsLocalEquivalence k) {D : SSet.{u}}
    [D.Quasicategory] (hD : HasColimitsOfShapes K D) :
    (Y.functors D : SSet) ⟶ (X.functors D : SSet) :=
  restrictFunctors k fun _ ↦ hk.isContinuous_comp hD

lemma IsLocalEquivalence.restrict_ι (hk : IsLocalEquivalence k) {D : SSet.{u}}
    [D.Quasicategory] (hD : HasColimitsOfShapes K D) :
    hk.restrict hD ≫ (X.functors D).ι = (Y.functors D).ι ≫ (pre k).app D :=
  restrictFunctors_ι _ _

private lemma isContinuous_uncurry {T D : SSet.{u}} (b : T ⟶ (X.functors D : SSet)) (t : T _⦋0⦌) :
    X.IsContinuous (lift (𝟙 _) (const t) ≫ uncurry (b ≫ (X.functors D).ι)) :=
  (congrArg X.IsContinuous (ihomObj₀Equiv_app (b ≫ (X.functors D).ι) t)).mp
    (isContinuous_functors (b.app _ t))

/-- **Restriction along a local equivalence is a trivial fibration.** -/
theorem IsLocalEquivalence.rlp_restrict (hk : IsLocalEquivalence k) {D : SSet.{u}}
    [D.Quasicategory] (hD : HasColimitsOfShapes K D) :
    (MorphismProperty.monomorphisms SSet).rlp (hk.restrict hD) := by
  intro S T j hj
  have : Mono j := hj
  refine ⟨fun {t b} sq ↦ ⟨?_⟩⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := hk.exists_extension hD j (uncurry (b ≫ (X.functors D).ι))
    (uncurry (t ≫ (Y.functors D).ι)) (by
      apply curry_injective
      rw [curry_natural_left, curry_uncurry, ← curry_pre_app, curry_uncurry, Category.assoc,
        ← hk.restrict_ι hD, ← Category.assoc, ← Category.assoc, sq.w])
    (isContinuous_uncurry b) (isContinuous_uncurry t)
  have hl : Subcomplex.range (curry l) ≤ Y.functors D :=
    (range_le_fullEnhancedSubcategory_iff _ _).2 fun x ↦ by
      refine (congrArg Y.IsContinuous (ihomObj₀Equiv_app (curry l) x)).mpr ?_
      rw [uncurry_curry]
      exact hl₃ x
  refine ⟨Subcomplex.lift (curry l) hl, ?_, ?_⟩
  · rw [← cancel_mono (Y.functors D).ι, Category.assoc, Subcomplex.lift_ι, ← curry_natural_left,
      hl₁, curry_uncurry]
  · rw [← cancel_mono (X.functors D).ι, Category.assoc, hk.restrict_ι hD, ← Category.assoc,
      Subcomplex.lift_ι, curry_pre_app, hl₂, curry_uncurry]

/-- Continuous functors to a quasicategory with colimits extend strictly along a local
equivalence. -/
theorem IsLocalEquivalence.exists_comp_eq (hk : IsLocalEquivalence k) {D : SSet.{u}}
    [D.Quasicategory] (hD : HasColimitsOfShapes K D) {f : X.carrier ⟶ D} (hf : X.IsContinuous f) :
    ∃ g : Y.carrier ⟶ D, Y.IsContinuous g ∧ k ≫ g = f := by
  let v : (X.functors D : SSet) _⦋0⦌ := ⟨(ihomObj₀Equiv _ _).symm f,
    (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 (by rwa [Equiv.apply_symm_apply])⟩
  obtain ⟨w, hw⟩ := app_surjective_of_rlp_monomorphisms (hk.rlp_restrict hD) (op ⦋0⦌) v
  refine ⟨ihomObj₀Equiv _ _ w.val, isContinuous_functors w, ?_⟩
  have h : ((pre k).app D).app _ w.val = (ihomObj₀Equiv _ _).symm f :=
    (congrArg (fun q ↦ q.app _ w) (hk.restrict_ι hD)).symm.trans (congrArg Subtype.val hw)
  obtain ⟨g, hg⟩ := (ihomObj₀Equiv _ _).symm.surjective w.val
  rw [← hg, pre_app_app_ihomObj₀Equiv_symm] at h
  rw [← hg, Equiv.apply_symm_apply]
  exact (ihomObj₀Equiv _ _).symm.injective h

/-- An equivalence between continuous functors is an isomorphism in the homotopy category of
continuous functors. -/
lemma nonempty_iso_mk_functors_iff {X : ColimitSketch K} {D : SSet.{u}} [D.Quasicategory]
    (v w : (X.functors D : SSet) _⦋0⦌) :
    Nonempty (HomotopyCategory.mk v ≅ HomotopyCategory.mk w) ↔
      ∃ e : Edge v.val w.val, e.IsEquivalence := by
  rw [HomotopyCategory.nonempty_iso_mk_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e.map (X.functors D).ι, he.map _⟩
  · rintro ⟨e, he⟩
    let e' : Edge v w := e.toSubcomplex (X.functors D)
      ((e.mem_fullEnhancedSubcategory_obj_iff _).2
        ⟨isContinuous_functors v, isContinuous_functors w⟩)
    refine ⟨e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ e').1 ?_⟩
    exact (Edge.isEquivalence_iff_of_edge_eq rfl).2 he

/-- Trivial fibrations reflect equivalence of objects. -/
private lemma nonempty_iso_mk_of_rlp {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {q : A ⟶ B} (hq : (MorphismProperty.monomorphisms SSet).rlp q) {x y : A _⦋0⦌}
    (h : Nonempty (HomotopyCategory.mk (q.app _ x) ≅ HomotopyCategory.mk (q.app _ y))) :
    Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y) := by
  have hq' : IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk q) := .of_rlp_monomorphisms hq
  have : (mapHomotopyCategory q).IsEquivalence := hq'.isEquivalence_mapHomotopyCategory
  exact ⟨(mapHomotopyCategory q).preimageIso h.some⟩

/-- Every continuous functor is a vertex of the quasicategory of continuous functors. -/
lemma exists_functors_vertex {X : ColimitSketch K} {D : SSet.{u}} (f : X.carrier ⟶ D)
    (hf : X.IsContinuous f) :
    ∃ v : (X.functors D : SSet) _⦋0⦌, v.val = (ihomObj₀Equiv _ _).symm f :=
  ⟨⟨(ihomObj₀Equiv _ _).symm f, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2
    ((congrArg X.IsContinuous (Equiv.apply_symm_apply _ _)).mpr hf)⟩, rfl⟩

/-- Restriction of continuous functors on vertices is composition. -/
lemma restrictFunctors_app_val {ι' : Type*} {K' : ι' → SSet.{u}} {X : ColimitSketch K}
    {Y : ColimitSketch K'} {k : X.carrier ⟶ Y.carrier} {D : SSet.{u}}
    (hk : ∀ f : Y.carrier ⟶ D, Y.IsContinuous f → X.IsContinuous (k ≫ f)) {f : Y.carrier ⟶ D}
    {v : (Y.functors D : SSet) _⦋0⦌} (hv : v.val = (ihomObj₀Equiv _ _).symm f) :
    ((restrictFunctors k hk).app _ v).val = (ihomObj₀Equiv _ _).symm (k ≫ f) :=
  (congrArg (fun q ↦ q.app _ v) (restrictFunctors_ι k hk)).trans
    ((congrArg (((MonoidalClosed.pre k).app D).app _) hv).trans
      (pre_app_app_ihomObj₀Equiv_symm _ _))

/-- Colimit preserving functors on a presented quasicategory are equivalent if their restrictions
to the sketch are. -/
theorem IsLocalEquivalence.nonempty_iso {X : ColimitSketch K} [hX : X.carrier.Quasicategory]
    {T D : QCat.{u}} (hD : HasColimitsOfShapes K D.obj) {k : (⟨X.carrier, hX⟩ : QCat) ⟶ T}
    (hk : IsLocalEquivalence (X := X) (Y := .ofSSet K T.obj) k.hom) {f g : T ⟶ D}
    (hf : PreservesColimitsOfShapes K f.hom) (hg : PreservesColimitsOfShapes K g.hom)
    (h : Nonempty (k ≫ f ≅ k ≫ g)) : Nonempty (f ≅ g) := by
  obtain ⟨v, hv⟩ := exists_functors_vertex (X := ofSSet K T.obj) f.hom hf
  obtain ⟨w, hw⟩ := exists_functors_vertex (X := ofSSet K T.obj) g.hom hg
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso h.some
  obtain ⟨e, he⟩ := (nonempty_iso_mk_functors_iff v w).1
    (nonempty_iso_mk_of_rlp (hk.rlp_restrict hD) ((nonempty_iso_mk_functors_iff _ _).2
      ⟨α.ofEq (restrictFunctors_app_val _ hv).symm (restrictFunctors_app_val _ hw).symm,
        (Edge.isEquivalence_ofEq_iff _ _).2 hα⟩))
  exact nonempty_iso_of_isEquivalence (α := e.ofEq hv hw) ((Edge.isEquivalence_ofEq_iff _ _).2 he)

private lemma comp_comp_eq {C : Type*} [Category C] {X Y Z T U V : C} {k : X ⟶ T} {f : T ⟶ U}
    {q : X ⟶ Y} {k' : Y ⟶ U} {g : U ⟶ V} {r : Y ⟶ Z} {k'' : Z ⟶ V} (h : k ≫ f = q ≫ k')
    (h' : k' ≫ g = r ≫ k'') : k ≫ f ≫ g = (q ≫ r) ≫ k'' := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- **Invariance under equivalences of sketches.** Let `q` be a categorical equivalence between the
underlying quasicategories of two sketches which is compatible with the sketches, and has a
quasi-inverse with this property. Then the quasicategories presented by the sketches are
categorically equivalent. -/
theorem IsLocalEquivalence.exists_isCategoricalEquivalence {X X' : ColimitSketch K}
    [hX : X.carrier.Quasicategory] [hX' : X'.carrier.Quasicategory] {T T' : QCat.{u}}
    (hT : HasColimitsOfShapes K T.obj) (hT' : HasColimitsOfShapes K T'.obj)
    {k : (⟨X.carrier, hX⟩ : QCat) ⟶ T}
    (hk : IsLocalEquivalence (X := X) (Y := .ofSSet K T.obj) k.hom)
    {k' : (⟨X'.carrier, hX'⟩ : QCat) ⟶ T'}
    (hk' : IsLocalEquivalence (X := X') (Y := .ofSSet K T'.obj) k'.hom)
    (q : (⟨X.carrier, hX⟩ : QCat) ⟶ ⟨X'.carrier, hX'⟩)
    (r : (⟨X'.carrier, hX'⟩ : QCat) ⟶ ⟨X.carrier, hX⟩)
    (hq : X.IsContinuous (q ≫ k').hom) (hr : X'.IsContinuous (r ≫ k).hom)
    (h : Nonempty (𝟙 _ ≅ q ≫ r)) (h' : Nonempty (r ≫ q ≅ 𝟙 _)) :
    ∃ f : T ⟶ T', IsCategoricalEquivalence f ∧ PreservesColimitsOfShapes K f.hom ∧
      k ≫ f = q ≫ k' := by
  obtain ⟨f, hf, hkf⟩ := hk.exists_comp_eq hT' hq
  obtain ⟨g, hg, hkg⟩ := hk'.exists_comp_eq hT hr
  let f' : T ⟶ T' := ObjectProperty.homMk f
  let g' : T' ⟶ T := ObjectProperty.homMk g
  have hf' : k ≫ f' = q ≫ k' := ObjectProperty.hom_ext _ hkf
  have hg' : k' ≫ g' = r ≫ k := ObjectProperty.hom_ext _ hkg
  have hid (T : QCat.{u}) : PreservesColimitsOfShapes K (𝟙 T : T ⟶ T).hom := fun _ _ hφ ↦ hφ
  have hcomp {A B C : QCat.{u}} {f : A ⟶ B} {g : B ⟶ C} (hf : PreservesColimitsOfShapes K f.hom)
      (hg : PreservesColimitsOfShapes K g.hom) : PreservesColimitsOfShapes K (f ≫ g).hom :=
    fun i φ hφ ↦ hg i _ (hf i φ hφ)
  have hη : Nonempty (𝟙 T ≅ f' ≫ g') := hk.nonempty_iso hT (hid T) (hcomp hf hg) (by
    obtain ⟨h⟩ := h
    have h₁ : k ≫ f' ≫ g' = (q ≫ r) ≫ k := comp_comp_eq hf' hg'
    exact ⟨eqToIso ((Category.comp_id k).trans (Category.id_comp k).symm) ≪≫
      Bicategory.whiskerRightIso h k ≪≫ eqToIso h₁.symm⟩)
  have hε : Nonempty (g' ≫ f' ≅ 𝟙 T') := hk'.nonempty_iso hT' (hcomp hg hf) (hid T') (by
    obtain ⟨h'⟩ := h'
    have h₁ : k' ≫ g' ≫ f' = (r ≫ q) ≫ k' := comp_comp_eq hg' hf'
    exact ⟨eqToIso h₁ ≪≫ Bicategory.whiskerRightIso h' k' ≪≫
      eqToIso ((Category.id_comp k').trans (Category.comp_id k').symm)⟩)
  exact ⟨f', (isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit hη.some hε.some, rfl⟩, hf, hf'⟩

end SSet.ColimitSketch

end
