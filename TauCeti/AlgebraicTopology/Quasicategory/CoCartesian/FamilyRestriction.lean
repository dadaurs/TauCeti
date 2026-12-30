/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Restriction of functors along a monomorphism of shapes

Let `q : X ⟶ B` be a map, `f : K × Z ⟶ B` a family of maps and `j : K' ⟶ K` a monomorphism.
Restriction along `j` is an inner fibration of families of functors if `q` is one, and a categorical
fibration if `q` is a coCartesian fibration and the simplicial sets are quasicategories. The same
holds for the functors which preserve marked edges.

## Main results

* `SSet.ihomFamily.innerFibration_restr`, `SSet.ihomFamily.categoricalFibration_restr`.
* `SSet.markedFamily.innerFibration_restr`, `SSet.markedFamily.categoricalFibration_restr`.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 2.3.2.5 and Proposition 3.1.2.3 (dually).
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Simplicial Opposite

namespace SSet

variable {X B K K' Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {f' : K' ⊗ Z ⟶ B}

namespace ihomFamily

/-- The values of a restriction. -/
@[reassoc]
lemma restr_evalAt (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (k : K' _⦋0⦌) :
    restr q j h ≫ evalAt q f' k = evalAt q f (j.app _ k) := by
  have h₁ : CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ K' ◁ restr q j h =
      CartesianMonoidalCategory.lift (const k) (restr q j h) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [comp_evalAt, ← h₁, Category.assoc, whiskerLeft_restr_ev, lift_whiskerRight_assoc, const_comp,
    evalAt_eq]

/-- A lifting problem for the restriction along a monomorphism is a lifting problem for `q` along
the inclusion of `(K × U) ∪ (K' × V)` in `K × V`. -/
lemma hasLiftingProperty_restr {U V : SSet.{u}} (i : U ⟶ V) (j : K' ⟶ K)
    (h : f' = j ▷ Z ≫ f) (s : (curriedTensor SSet.{u}).PushoutObjObj j i)
    [HasLiftingProperty s.ι q] : HasLiftingProperty i (restr q j h) where
  sq_hasLift {a b} sq := by
    have hw : j ▷ U ≫ K ◁ a ≫ ev q f = K' ◁ i ≫ K' ◁ b ≫ ev q f' := by
      rw [← whisker_exchange_assoc, ← whiskerLeft_restr_ev j h,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, sq.w]
    let g : s.pt ⟶ X := s.isPushout.desc (K ◁ a ≫ ev q f) (K' ◁ b ≫ ev q f') hw
    have hgl : s.inl ≫ g = K ◁ a ≫ ev q f := s.isPushout.inl_desc _ _ _
    have hgr : s.inr ≫ g = K' ◁ b ≫ ev q f' := s.isPushout.inr_desc _ _ _
    have hsl : s.inl ≫ s.ι = K ◁ i := s.inl_ι
    have hsr : s.inr ≫ s.ι = j ▷ V := s.inr_ι
    have sq' : CommSq g s.ι q (K ◁ (b ≫ π q f') ≫ f) := by
      refine ⟨s.isPushout.hom_ext ?_ ?_⟩
      · rw [reassoc_of% hgl, reassoc_of% hsl, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% sq.w, restr_π]
      · rw [reassoc_of% hgr, reassoc_of% hsr, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
          ← whisker_exchange_assoc]
        exact congrArg (K' ◁ (b ≫ π q f') ≫ ·) h
    refine ⟨⟨⟨lift (b ≫ π q f') sq'.lift sq'.fac_right, ?_, ?_⟩⟩⟩
    · refine hom_ext ?_ ?_
      · rw [Category.assoc, lift_π, ← reassoc_of% sq.w, restr_π]
      · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_lift_ev, ← hsl, Category.assoc,
          sq'.fac_left, hgl]
    · refine hom_ext ?_ ?_
      · rw [Category.assoc, restr_π, lift_π]
      · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_restr_ev, whisker_exchange_assoc,
          whiskerLeft_lift_ev, ← hsr, Category.assoc, sq'.fac_left, hgr]

/-- Restriction along a monomorphism is an inner fibration. -/
instance innerFibration_restr [InnerFibration q] (j : K' ⟶ K) [Mono j] (h : f' = j ▷ Z ≫ f) :
    InnerFibration (restr q j h) := by
  refine ⟨fun U V i hi ↦ ?_⟩
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j i
  have := innerAnodyneExtensions_pushoutObjObjι s (le_llp_rlp _ _ hi) q (mem_innerFibrations q)
  exact hasLiftingProperty_restr i j h s

/-- Restriction along a monomorphism is a categorical fibration. -/
instance categoricalFibration_restr [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
    (j : K' ⟶ K) [Mono j] (h : f' = j ▷ Z ≫ f) : CategoricalFibration (restr q j h) where
  exists_isEquivalence_lift G G₁ e he := by
    have := quasicategory_of_innerFibration q
    obtain ⟨G', φ, hφ, hφe⟩ := exists_edge_restr_eq j h e fun k ↦
      (he.map (evalAt q f' k)).isCoCartesian q
    have hπ : (φ.map (π q f)).edge = (e.map (π q f')).edge := by
      rw [Edge.map_edge, Edge.map_edge, ← hφe]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (restr_π (q := q) j h) _) φ.edge).symm
    have hz : (φ.map (π q f)).IsEquivalence := (Edge.isEquivalence_iff_of_edge_eq hπ).2 (he.map _)
    refine ⟨G', φ, (isEquivalence_iff φ).2 ⟨hz, fun k ↦ ?_⟩, hφe⟩
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2 ⟨hφ k, ?_⟩
    have hq : evalAt q f k ≫ q = π q f ≫ CartesianMonoidalCategory.lift (const k) (𝟙 Z) ≫ f := by
      rw [evalAt_eq, Category.assoc, ev_comp, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const,
        Category.id_comp, Category.comp_id]
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (hz.map (CartesianMonoidalCategory.lift (const k) (𝟙 Z) ≫ f))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hq _) φ.edge).symm

end ihomFamily

namespace markedFamily

variable {M : Set (K _⦋1⦌)} {M' : Set (K' _⦋1⦌)}

@[reassoc]
lemma restr_ι (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (hj : ∀ e ∈ M', j.app _ e ∈ M) :
    restr q j h hj ≫ ι q f' M' = ι q f M ≫ ihomFamily.restr q j h :=
  fullEnhancedSubcategory.map_ι _ _

/-- Restriction is functorial in the shape. -/
lemma restr_restr {K'' : SSet.{u}} {f'' : K'' ⊗ Z ⟶ B} {M'' : Set (K'' _⦋1⦌)} (j : K' ⟶ K)
    (j' : K'' ⟶ K') {j'' : K'' ⟶ K} (hj'' : j' ≫ j = j'') (h : f' = j ▷ Z ≫ f)
    (h' : f'' = j' ▷ Z ≫ f') (h'' : f'' = j'' ▷ Z ≫ f) (hj : ∀ e ∈ M', j.app _ e ∈ M)
    (hj' : ∀ e ∈ M'', j'.app _ e ∈ M') (hk : ∀ e ∈ M'', j''.app _ e ∈ M) :
    restr q j h hj ≫ restr q j' h' hj' = restr q j'' h'' hk := by
  subst hj''
  rw [← cancel_mono (ι q f'' M''), Category.assoc, restr_ι, restr_ι_assoc, restr_ι,
    ihomFamily.restr_restr j j' h h' h'']

lemma restr_id (h : f = 𝟙 K ▷ Z ≫ f) (hj : ∀ e ∈ M, (𝟙 K : K ⟶ K).app _ e ∈ M) :
    restr q (𝟙 K) h hj = 𝟙 _ := by
  rw [← cancel_mono (ι q f M), restr_ι, ihomFamily.restr_id, Category.comp_id, Category.id_comp]

/-- The values of a restriction. -/
@[reassoc]
lemma restr_evalAt (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f) (hj : ∀ e ∈ M', j.app _ e ∈ M)
    (k : K' _⦋0⦌) : restr q j h hj ≫ ι q f' M' ≫ ihomFamily.evalAt q f' k =
      ι q f M ≫ ihomFamily.evalAt q f (j.app _ k) := by
  rw [restr_ι_assoc, ihomFamily.restr_evalAt]

/-- Restriction along a monomorphism which preserves the marked edges is an inner fibration. -/
instance innerFibration_restr [InnerFibration q] (j : K' ⟶ K) [Mono j] (h : f' = j ▷ Z ≫ f)
    (hj : ∀ e ∈ M', j.app _ e ∈ M) : InnerFibration (restr q j h hj) := by
  have h₁ : innerFibrations (restr q j h hj ≫ ι q f' M') := by
    rw [restr_ι]
    exact innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations _)
  exact ⟨innerFibrations.of_isPullback (IsPullback.of_id_snd_comp_mono _ (ι q f' M')).flip h₁⟩

/-- Restriction along a monomorphism which preserves the marked edges is a categorical
fibration. -/
instance categoricalFibration_restr [B.Quasicategory] [Z.Quasicategory] [CoCartesianFibration q]
    (j : K' ⟶ K) [Mono j] (h : f' = j ▷ Z ≫ f) (hj : ∀ e ∈ M', j.app _ e ∈ M) :
    CategoricalFibration (restr q j h hj) where
  exists_isEquivalence_lift G G₁ e he := by
    let e' : Edge ((ihomFamily.restr q j h).app _ G.val) G₁.val :=
      Edge.mk (e.map (ι q f' M')).edge ((e.map (ι q f' M')).src_eq.trans
        (fullEnhancedSubcategory.map_app_coe _ _ G)) (e.map (ι q f' M')).tgt_eq
    obtain ⟨G', φ, hφ, hφe⟩ := CategoricalFibration.exists_isEquivalence_lift
      (p := ihomFamily.restr q j h) G.val e'
      ((Edge.isEquivalence_iff_of_edge_eq (e := e.map (ι q f' M')) (e' := e') rfl).1 (he.map _))
    have hG := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 G.property
    have hG' : ihomFamily.PreservesMarked M G' :=
      isClosedUnderEquivalences_iff.1
        (ihomFamily.isClosedUnderEquivalences_preservesMarked M) φ hφ hG
    have hφM : φ.edge ∈
        ((ihomFamily q f).fullEnhancedSubcategory (ihomFamily.PreservesMarked M)).obj _ :=
      (φ.mem_fullEnhancedSubcategory_obj_iff _).2 ⟨hG, hG'⟩
    refine ⟨⟨G', (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hG'⟩, φ.toSubcomplex _ hφM,
      (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ _).1 hφ, Subtype.ext ?_⟩
    exact (fullEnhancedSubcategory.map_app_coe _ _ _).trans hφe

/-- The evaluation of a restriction. -/
lemma whiskerLeft_comp_restr_ev {U : SSet.{u}} (j : K' ⟶ K) (h : f' = j ▷ Z ≫ f)
    (hj : ∀ e ∈ M', j.app _ e ∈ M) (b : U ⟶ markedFamily q f M) :
    K' ◁ (b ≫ restr q j h hj ≫ ι q f' M') ≫ ihomFamily.ev q f' =
      j ▷ U ≫ K ◁ (b ≫ ι q f M) ≫ ihomFamily.ev q f := by
  rw [restr_ι, ← Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc]

/-- The components of the image of an edge under a family of functors. -/
lemma map_map_evalAt_edge {U : SSet.{u}} (b : U ⟶ markedFamily q f M) {x x' : U _⦋0⦌}
    (φ : Edge x x') (k : K _⦋0⦌) : ((φ.map b).map (ι q f M ≫ ihomFamily.evalAt q f k)).edge =
      (K ◁ (b ≫ ι q f M) ≫ ihomFamily.ev q f).app _ ((Edge.id k).edge, φ.edge) := by
  rw [ihomFamily.evalAt_eq]
  exact congrArg ((ihomFamily.ev q f).app _) (lift_const_id_app_one k _)

lemma whiskerLeft_ev_comp {U : SSet.{u}} (b : U ⟶ markedFamily q f M) :
    (K ◁ (b ≫ ι q f M) ≫ ihomFamily.ev q f) ≫ q =
      K ◁ (b ≫ ι q f M ≫ ihomFamily.π q f) ≫ f := by
  rw [Category.assoc, ihomFamily.ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Category.assoc]

/-- A map to a family of functors which preserve marked edges is determined by the parameters and
by the functors. -/
lemma hom_ext {U : SSet.{u}} {b b' : U ⟶ markedFamily q f M}
    (h : b ≫ ι q f M ≫ ihomFamily.π q f = b' ≫ ι q f M ≫ ihomFamily.π q f)
    (h' : K ◁ (b ≫ ι q f M) ≫ ihomFamily.ev q f = K ◁ (b' ≫ ι q f M) ≫ ihomFamily.ev q f) :
    b = b' := by
  rw [← cancel_mono (ι q f M)]
  exact ihomFamily.hom_ext (by simpa only [Category.assoc] using h) h'

end markedFamily

end SSet
