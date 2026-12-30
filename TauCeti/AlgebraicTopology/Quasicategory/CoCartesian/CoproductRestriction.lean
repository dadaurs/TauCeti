/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.HornFilling

/-!
# Restriction of functors to a summand of the shape

Let `q : X ⟶ B` be a coCartesian fibration, `f : K × Z ⟶ B` a family of maps and `K = K₁ ⊔ K₂`. An
edge of the family of functors `K ⟶ X` whose components at the vertices of `K₂` are coCartesian is
coCartesian for the restriction to `K₁`, and every edge of the family of functors on `K₁` has such a
lift.

## Main results

* `SSet.ihomFamily.isCoCartesian_restr_of_isColimit`,
  `SSet.markedFamily.isCoCartesian_restr_of_isColimit`: the criterion for coCartesian edges.
* `SSet.ihomFamily.exists_edge_restr_eq_of_isColimit`,
  `SSet.markedFamily.exists_edge_restr_eq_of_isColimit`: the existence of lifts.
* `SSet.markedFamily.isPullback_restr_of_isColimit`: functors on `K₁ ⊔ K₂` are pairs of functors.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 3.1.2.1 (dually).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- An edge which is coCartesian for a composite `p ≫ m`, where `m` is a monomorphism, is
coCartesian for `p`. -/
lemma Edge.IsCoCartesian.of_comp_mono {X Y S : SSet.{u}} {p : X ⟶ Y} {m : Y ⟶ S} [Mono m]
    {x y : X _⦋0⦌} {e : Edge x y} (he : e.IsCoCartesian (p ≫ m)) : e.IsCoCartesian p := by
  refine isCoCartesian_of_hornFilling_zero e p fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨σ, hσ, hσ'⟩ := he.exists_lift_horn_zero σ₀ hσ₀ (τ ≫ m) (by rw [reassoc_of% hτ])
  exact ⟨σ, hσ, by rwa [← cancel_mono m, Category.assoc]⟩

variable {X B K K₁ K₂ Z : SSet.{u}} {q : X ⟶ B} {f : K ⊗ Z ⟶ B} {j₁ : K₁ ⟶ K} {j₂ : K₂ ⟶ K}
  (hK : IsColimit (BinaryCofan.mk j₁ j₂))

include hK

private lemma exists_desc_whiskerRight {W T : SSet.{u}} (a : K₁ ⊗ W ⟶ T) (b : K₂ ⊗ W ⟶ T) :
    ∃ l : K ⊗ W ⟶ T, j₁ ▷ W ≫ l = a ∧ j₂ ▷ W ≫ l = b := by
  have := (mapIsColimitOfPreservesOfIsColimit (tensorRight W) _ _ hK)
  obtain ⟨l, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' this a b
  exact ⟨l, h₁, h₂⟩

private lemma whiskerRight_hom_ext {W T : SSet.{u}} {a b : K ⊗ W ⟶ T}
    (h₁ : j₁ ▷ W ≫ a = j₁ ▷ W ≫ b) (h₂ : j₂ ▷ W ≫ a = j₂ ▷ W ≫ b) : a = b :=
  BinaryCofan.IsColimit.hom_ext (mapIsColimitOfPreservesOfIsColimit (tensorRight W) _ _ hK) h₁ h₂

namespace ihomFamily

/-- **The coCartesian edges for the restriction to a summand.** Let `K = K₁ ⊔ K₂`. An edge of a
family of functors on `K` is coCartesian for the restriction to `K₁` if its components at the
vertices of `K₂` are coCartesian. -/
theorem isCoCartesian_restr_of_isColimit [InnerFibration q] {G G' : (ihomFamily q f) _⦋0⦌}
    (φ : Edge G G') (hφ : ∀ k : K₂ _⦋0⦌, (φ.map (evalAt q f (j₂.app _ k))).IsCoCartesian q) :
    φ.IsCoCartesian (restr q j₁ (f := f) rfl) := by
  refine Edge.isCoCartesian_of_hornFilling_zero φ _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  have hπ : σ₀ ≫ π q f = Λ[n + 2, 0].ι ≫ τ ≫ π q _ := by
    rw [← reassoc_of% hτ, restr_π]
  obtain ⟨l₂, hl₂, hl₂q⟩ := exists_lift_tensor_horn_zero_of_map q n (j₂ ▷ _ ≫ K ◁ σ₀ ≫ ev q f)
    (j₂ ▷ _ ≫ K ◁ (τ ≫ π q _) ≫ f)
    (by rw [Category.assoc, Category.assoc, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hπ,
      MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc])
    fun k ↦ (hφ k).of_edge_eq (by
      rw [Edge.map_edge, evalAt_eq, ← hσ₀]
      refine (congrArg ((ev q f).app _) (lift_const_id_app_one _ _)).trans ?_
      exact congrArg (fun y ↦ (ev q f).app _ (y, _))
        (ConcreteCategory.congr_hom (j₂.naturality _) k).symm)
  obtain ⟨l, hl₁, hl₂'⟩ := exists_desc_whiskerRight hK (K₁ ◁ τ ≫ ev q _) l₂
  have hlq : l ≫ q = K ◁ (τ ≫ π q _) ≫ f := by
    refine whiskerRight_hom_ext hK ?_ ?_
    · rw [reassoc_of% hl₁, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        whisker_exchange_assoc]
    · rw [reassoc_of% hl₂', hl₂q]
  refine ⟨lift (τ ≫ π q _) l hlq, hom_ext ?_ ?_, hom_ext ?_ ?_⟩
  · rw [Category.assoc, lift_π, hπ]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_lift_ev]
    refine whiskerRight_hom_ext hK ?_ ?_
    · rw [← whisker_exchange_assoc, hl₁, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hτ,
        MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_restr_ev, whisker_exchange_assoc]
    · rw [← whisker_exchange_assoc, hl₂', hl₂]
  · rw [Category.assoc, restr_π, lift_π]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_lift_ev, hl₁]

/-- Maps to the families of functors on the summands over the same parameters glue. -/
private lemma exists_comp_restr_eq {W : SSet.{u}} (a₁ : W ⟶ ihomFamily q (j₁ ▷ Z ≫ f))
    (a₂ : W ⟶ ihomFamily q (j₂ ▷ Z ≫ f)) (h : a₁ ≫ π q _ = a₂ ≫ π q _) :
    ∃ a : W ⟶ ihomFamily q f, a ≫ restr q j₁ (f := f) rfl = a₁ ∧
      a ≫ restr q j₂ (f := f) rfl = a₂ := by
  obtain ⟨l, h₁, h₂⟩ := exists_desc_whiskerRight hK (K₁ ◁ a₁ ≫ ev q _) (K₂ ◁ a₂ ≫ ev q _)
  have hl : l ≫ q = K ◁ (a₁ ≫ π q _) ≫ f := by
    refine whiskerRight_hom_ext hK ?_ ?_
    · rw [reassoc_of% h₁, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
        whisker_exchange_assoc]
    · rw [reassoc_of% h₂, ev_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h,
        whisker_exchange_assoc]
  refine ⟨lift (a₁ ≫ π q _) l hl, hom_ext ?_ ?_, hom_ext ?_ ?_⟩
  · rw [Category.assoc, restr_π, lift_π]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_lift_ev, h₁]
  · rw [Category.assoc, restr_π, lift_π, h]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_restr_ev, whisker_exchange_assoc,
      whiskerLeft_lift_ev, h₂]

private lemma hom_ext_restr {W : SSet.{u}} {a b : W ⟶ ihomFamily q f}
    (h₁ : a ≫ restr q j₁ (f := f) rfl = b ≫ restr q j₁ (f := f) rfl)
    (h₂ : a ≫ restr q j₂ (f := f) rfl = b ≫ restr q j₂ (f := f) rfl) : a = b := by
  refine hom_ext ?_ (whiskerRight_hom_ext hK ?_ ?_)
  · rw [← restr_π (q := q) j₁ (f := f) rfl, reassoc_of% h₁]
  · rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whiskerLeft_restr_ev j₁ (f := f) rfl,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₁]
  · rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whiskerLeft_restr_ev j₂ (f := f) rfl,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h₂]

private lemma app_ext_restr {n : ℕ} {x y : (ihomFamily q f) _⦋n⦌}
    (h₁ : (restr q j₁ (f := f) rfl).app _ x = (restr q j₁ (f := f) rfl).app _ y)
    (h₂ : (restr q j₂ (f := f) rfl).app _ x = (restr q j₂ (f := f) rfl).app _ y) : x = y :=
  yonedaEquiv.symm.injective (hom_ext_restr hK
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₁])
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₂]))

/-- **Lifting along the restriction to a summand.** Let `K = K₁ ⊔ K₂`. An edge out of the
restriction of `G` to `K₁` is the restriction of an edge out of `G` whose components at the vertices
of `K₂` are coCartesian. -/
theorem exists_edge_restr_eq_of_isColimit [CoCartesianFibration q] {G : (ihomFamily q f) _⦋0⦌}
    {G₁ : (ihomFamily q (j₁ ▷ Z ≫ f)) _⦋0⦌} (e : Edge ((restr q j₁ (f := f) rfl).app _ G) G₁) :
    ∃ (G' : (ihomFamily q f) _⦋0⦌) (φ : Edge G G'),
      (∀ k : K₂ _⦋0⦌, (φ.map (evalAt q f (j₂.app _ k))).IsCoCartesian q) ∧
        (restr q j₁ (f := f) rfl).app _ φ.edge = e.edge := by
  have hr₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (restr_π (q := q) j₁ (f := f) rfl) _) G
  have hr₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (restr_π (q := q) j₂ (f := f) rfl) _) G
  let z : Edge ((π q _).app _ ((restr q j₂ (f := f) rfl).app _ G)) ((π q _).app _ G₁) :=
    Edge.mk (e.map (π q _)).edge ((e.map (π q _)).src_eq.trans (hr₁.trans hr₂.symm))
      (Edge.tgt_eq _)
  obtain ⟨G₂, e₂, he₂, hz⟩ := exists_edge_isCoCartesian_evalAt z
  obtain ⟨a, ha₁, ha₂⟩ := exists_comp_restr_eq hK (yonedaEquiv.symm e.edge)
    (yonedaEquiv.symm e₂.edge) (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      exact congrArg _ hz.symm)
  have h₁ : (restr q j₁ (f := f) rfl).app _ (yonedaEquiv a) = e.edge := by
    rw [← yonedaEquiv_comp, ha₁, Equiv.apply_symm_apply]
  have h₂ : (restr q j₂ (f := f) rfl).app _ (yonedaEquiv a) = e₂.edge := by
    rw [← yonedaEquiv_comp, ha₂, Equiv.apply_symm_apply]
  let ψ := Edge.mk' (yonedaEquiv a)
  let φ : Edge G _ := Edge.mk (yonedaEquiv a) (app_ext_restr hK
      (((ψ.map _).src_eq.symm.trans ((congrArg _ h₁).trans e.src_eq)))
      (((ψ.map _).src_eq.symm.trans ((congrArg _ h₂).trans e₂.src_eq)))) rfl
  refine ⟨_, φ, fun k ↦ (he₂ k).of_edge_eq ?_, h₁⟩
  rw [Edge.map_edge, Edge.map_edge, ← h₂, ← restr_evalAt j₂ (f := f) rfl]
  rfl

end ihomFamily

namespace markedFamily

open ihomFamily

variable {M : Set (K _⦋1⦌)} {M₁ : Set (K₁ _⦋1⦌)}

/-- **The coCartesian edges for the restriction to a summand**, for functors which preserve marked
edges. -/
theorem isCoCartesian_restr_of_isColimit [InnerFibration q] {G G' : (markedFamily q f M) _⦋0⦌}
    (φ : Edge G G') {f₁ : K₁ ⊗ Z ⟶ B} (h : f₁ = j₁ ▷ Z ≫ f) (hj : ∀ e ∈ M₁, j₁.app _ e ∈ M)
    (hφ : ∀ k : K₂ _⦋0⦌, (φ.map (ι q f M ≫ ihomFamily.evalAt q f (j₂.app _ k))).IsCoCartesian q) :
    φ.IsCoCartesian (restr q j₁ h hj) := by
  subst h
  refine Edge.IsCoCartesian.of_comp_mono (m := ι q _ M₁) ?_
  rw [restr_ι]
  exact .of_map_fullEnhancedSubcategory_ι
    (ihomFamily.isCoCartesian_restr_of_isColimit hK _ fun k ↦ (hφ k).of_edge_eq rfl)

/-- **Lifting along the restriction to a summand**, for functors which preserve marked edges. The
marked edges of `K = K₁ ⊔ K₂` are supposed to be marked edges of `K₁` or edges of `K₂`. -/
theorem exists_edge_restr_eq_of_isColimit [B.Quasicategory] [CoCartesianFibration q]
    {f₁ : K₁ ⊗ Z ⟶ B} (h : f₁ = j₁ ▷ Z ≫ f) (hj : ∀ e ∈ M₁, j₁.app _ e ∈ M)
    (hM : ∀ e ∈ M, (∃ e₁ ∈ M₁, j₁.app _ e₁ = e) ∨ ∃ e₂, j₂.app _ e₂ = e)
    {G : (markedFamily q f M) _⦋0⦌} {G₁ : (markedFamily q f₁ M₁) _⦋0⦌}
    (e : Edge ((restr q j₁ h hj).app _ G) G₁) :
    ∃ (G' : (markedFamily q f M) _⦋0⦌) (φ : Edge G G'),
      (∀ k : K₂ _⦋0⦌, (φ.map (ι q f M ≫ ihomFamily.evalAt q f (j₂.app _ k))).IsCoCartesian q) ∧
        (restr q j₁ h hj).app _ φ.edge = e.edge := by
  subst h
  have hr {n} (x : (markedFamily q f M) _⦋n⦌) : ((restr q j₁ (f := f) rfl hj).app _ x).val =
      (ihomFamily.restr q j₁ (f := f) rfl).app _ x.val := by
    have := NatTrans.congr_app (restr_ι (q := q) (M := M) j₁ (f := f) rfl hj) (op ⦋n⦌)
    have := ConcreteCategory.congr_hom this x
    exact this
  obtain ⟨G', φ, hφ, hφe⟩ := ihomFamily.exists_edge_restr_eq_of_isColimit hK (G := G.val)
    (G₁ := G₁.val) (Edge.mk e.edge.val ((congrArg Subtype.val e.src_eq).trans (hr G))
      (congrArg Subtype.val e.tgt_eq))
  have hG := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 G.property
  have hG₁ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 G₁.property
  have h₁ : (ihomFamily.restr q j₁ (f := f) rfl).app _ G' = G₁.val := by
    refine (φ.map _).tgt_eq.symm.trans ?_
    exact (congrArg ((ihomFamily q _).δ 0) hφe).trans (congrArg Subtype.val e.tgt_eq)
  have hG' : PreservesMarked M G' := by
    refine preservesMarked_iff.2 fun k k' a ha ↦ ?_
    obtain ⟨a₁, ha₁, haa⟩ | ⟨a₂, haa⟩ := hM _ ha
    · have := (preservesMarked_restr_iff j₁ (f := f) rfl).1 (h₁ ▸ hG₁) (Edge.mk' a₁) ha₁
      exact this.of_edge_eq (congrArg (fun a ↦ (ev q f).app _ (a, _)) haa)
    · have h₂ : PreservesMarked {a | j₂.app _ a ∈ M}
          ((ihomFamily.restr q j₂ (f := f) rfl).app _ G) := hG.restr rfl fun _ h ↦ h
      have := (preservesMarked_restr_iff j₂ (f := f) rfl).1 (h₂.of_edge (φ.map _) fun k ↦
        (hφ k).of_edge_eq (by rw [← ihomFamily.restr_evalAt j₂ (f := f) rfl]; rfl)) (Edge.mk' a₂)
          (haa.symm ▸ ha : j₂.app _ a₂ ∈ M)
      exact this.of_edge_eq (congrArg (fun a ↦ (ev q f).app _ (a, _)) haa)
  have hφM : φ.edge ∈ ((ihomFamily q f).fullEnhancedSubcategory (PreservesMarked M)).obj _ :=
    (φ.mem_fullEnhancedSubcategory_obj_iff (PreservesMarked M)).2 ⟨hG, hG'⟩
  exact ⟨⟨G', (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hG'⟩, φ.toSubcomplex _ hφM,
    fun k ↦ (hφ k).of_edge_eq rfl, Subtype.ext ((hr _).trans hφe)⟩

/-- **Functors on a coproduct.** The functors on `K = K₁ ⊔ K₂` which preserve marked edges are the
pairs of such functors on `K₁` and `K₂` with the same parameter, if the marked edges of `K` are
those of `K₁` and `K₂`. -/
theorem isPullback_restr_of_isColimit {M₂ : Set (K₂ _⦋1⦌)} {f₁ : K₁ ⊗ Z ⟶ B} {f₂ : K₂ ⊗ Z ⟶ B}
    (h₁ : f₁ = j₁ ▷ Z ≫ f) (h₂ : f₂ = j₂ ▷ Z ≫ f) (hj₁ : ∀ e ∈ M₁, j₁.app _ e ∈ M)
    (hj₂ : ∀ e ∈ M₂, j₂.app _ e ∈ M)
    (hM : ∀ e ∈ M, (∃ e₁ ∈ M₁, j₁.app _ e₁ = e) ∨ ∃ e₂ ∈ M₂, j₂.app _ e₂ = e) :
    IsPullback (restr q j₂ h₂ hj₂) (restr q j₁ h₁ hj₁) (ι q f₂ M₂ ≫ π q f₂)
      (ι q f₁ M₁ ≫ π q f₁) := by
  subst h₁ h₂
  have key {W : SSet.{u}} (a₂ : W ⟶ markedFamily q (j₂ ▷ Z ≫ f) M₂)
      (a₁ : W ⟶ markedFamily q (j₁ ▷ Z ≫ f) M₁)
      (h : a₂ ≫ ι q _ M₂ ≫ π q _ = a₁ ≫ ι q _ M₁ ≫ π q _) :
      ∃ a : W ⟶ markedFamily q f M, a ≫ restr q j₂ (f := f) rfl hj₂ = a₂ ∧
        a ≫ restr q j₁ (f := f) rfl hj₁ = a₁ := by
    obtain ⟨a, ha₁, ha₂⟩ := ihomFamily.exists_comp_restr_eq hK (a₁ ≫ ι q _ M₁) (a₂ ≫ ι q _ M₂)
      (by rw [Category.assoc, Category.assoc, h])
    have ha (w : W _⦋0⦌) : PreservesMarked M (a.app _ w) := by
      refine preservesMarked_iff.2 fun k k' e he ↦ ?_
      obtain ⟨e₁, he₁, h'⟩ | ⟨e₂, he₂, h'⟩ := hM _ he
      · have hw : (ihomFamily.restr q j₁ (f := f) rfl).app _ (a.app _ w) = (a₁.app _ w).val :=
          ConcreteCategory.congr_hom (NatTrans.congr_app ha₁ _) w
        have := (preservesMarked_restr_iff j₁ (f := f) rfl).1
          (hw ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (a₁.app _ w).property)
          (Edge.mk' e₁) he₁
        exact this.of_edge_eq (congrArg (fun a ↦ (ev q f).app _ (a, _)) h')
      · have hw : (ihomFamily.restr q j₂ (f := f) rfl).app _ (a.app _ w) = (a₂.app _ w).val :=
          ConcreteCategory.congr_hom (NatTrans.congr_app ha₂ _) w
        have := (preservesMarked_restr_iff j₂ (f := f) rfl).1
          (hw ▸ (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (a₂.app _ w).property)
          (Edge.mk' e₂) he₂
        exact this.of_edge_eq (congrArg (fun a ↦ (ev q f).app _ (a, _)) h')
    refine ⟨Subcomplex.lift a ((range_le_fullEnhancedSubcategory_iff _ _).2 ha), ?_, ?_⟩
    · rw [← cancel_mono (ι q _ M₂), Category.assoc, restr_ι,
        Subcomplex.lift_ι_assoc, ha₂]
    · rw [← cancel_mono (ι q _ M₁), Category.assoc, restr_ι,
        Subcomplex.lift_ι_assoc, ha₁]
  refine ⟨⟨by rw [restr_ι_assoc, restr_ι_assoc, ihomFamily.restr_π, ihomFamily.restr_π]⟩,
    ⟨PullbackCone.isLimitAux' _ fun s ↦ ⟨(key _ _ s.condition).choose,
      (key _ _ s.condition).choose_spec.1, (key _ _ s.condition).choose_spec.2,
      fun {m} hm₂ hm₁ ↦ ?_⟩⟩⟩
  have h := (key _ _ s.condition).choose_spec
  rw [← cancel_mono (ι q f M)]
  refine ihomFamily.hom_ext_restr hK ?_ ?_
  · exact ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) (restr_ι j₁ (f := f) rfl hj₁).symm)).trans
      ((congrArg (· ≫ ι q _ M₁) (hm₁.trans h.2.symm)).trans
        (congrArg (_ ≫ ·) (restr_ι j₁ (f := f) rfl hj₁)))
  · exact ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) (restr_ι j₂ (f := f) rfl hj₂).symm)).trans
      ((congrArg (· ≫ ι q _ M₂) (hm₂.trans h.1.symm)).trans
        (congrArg (_ ≫ ·) (restr_ι j₂ (f := f) rfl hj₂)))

end markedFamily

end SSet
