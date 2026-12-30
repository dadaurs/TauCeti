/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.EssentiallySmall
import TauCeti.AlgebraicTopology.Quasicategory.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.Shrink

/-!
# Small models of diagrams of quasicategories

Let `M : J ⥤ SSet` be a diagram of quasicategories indexed by a small category. If each `M j` is
locally `w`-small with an essentially `w`-small homotopy category, then `M` is equivalent to the
universe lift of a diagram of quasicategories in the universe `w`: there is a natural
transformation from such a diagram to `M` whose components are categorical equivalences.

The diagram is constructed as a subdiagram of `M`. First we replace each `M j` by a full
subcategory on a small set of vertices. Then we close up a small set of simplices of all the `M j`
simultaneously under fillers, under representatives of the homotopy classes of the mapping spaces,
and under the maps of the diagram.

## Main results

* `SSet.exists_small_diagram`

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.4.1.2.
-/

public section

universe w v u

open CategoryTheory Simplicial Opposite

namespace SSet

/-- The disjoint union of a family of simplicial sets. -/
private def total {J : Type u} (C : J → SSet.{u}) : SSet.{u} where
  obj m := Σ j, (C j).obj m
  map f := ↾fun x ↦ ⟨x.1, (C x.1).map f x.2⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((C x.1).map_id m) x.2)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Sigma.mk x.1) (ConcreteCategory.congr_hom ((C x.1).map_comp f g) x.2)

/-- The part of a subcomplex of the disjoint union in one of the members of the family. -/
private def component {J : Type u} {C : J → SSet.{u}} (K : (total C).Subcomplex) (j : J) :
    (C j).Subcomplex where
  obj m := {x | (⟨j, x⟩ : Σ j, (C j).obj m) ∈ K.obj m}
  map f _ hx := K.map f hx

private lemma mem_component_iff {J : Type u} {C : J → SSet.{u}} {K : (total C).Subcomplex} {j : J}
    {n : ℕ} {x : (C j) _⦋n⦌} :
    x ∈ (component K j).obj (op ⦋n⦌) ↔ (⟨j, x⟩ : Σ j, (C j) _⦋n⦌) ∈ K.obj (op ⦋n⦌) := Iff.rfl

/-- The components of a filler closed subcomplex which contains all vertices are filler closed. -/
private lemma isFillerClosed_component {J : Type u} {C : J → SSet.{u}} {K : (total C).Subcomplex}
    (hK : K.IsFillerClosed) {j : J} (h : ∀ x, x ∈ (component K j).obj (op ⦋0⦌)) :
    (component K j).IsFillerClosed := by
  intro n F σ hσ
  rcases F.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
  · exact ⟨(C j).map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op
      ((C j).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op σ), (component K j).map _ (h _), by simp⟩
  · obtain ⟨⟨i, τ⟩, hτ, hτ'⟩ := hK.exists_filler F (⟨j, σ⟩ : Σ j, (C j) _⦋n + 1⦌) hσ
    obtain rfl : i = j := congrArg Sigma.fst (hτ' k hk)
    exact ⟨τ, hτ, fun l hl ↦ eq_of_heq (Sigma.mk.inj_iff.1 (hτ' l hl)).2⟩

section

variable {J : Type u} [Category.{v} J] (M : J ⥤ SSet.{u})

private lemma range_ι_comp_le {K : ∀ j, (M.obj j).Subcomplex}
    (h : ∀ ⦃i j⦄ (f : i ⟶ j) ⦃m⦄, ∀ x ∈ (K i).obj m, (M.map f).app m x ∈ (K j).obj m)
    {i j : J} (f : i ⟶ j) : Subcomplex.range ((K i).ι ≫ M.map f) ≤ K j := by
  rintro m _ ⟨x, rfl⟩
  exact h f _ x.property

/-- The subdiagram given by subcomplexes which the maps of a diagram preserve. -/
private def subdiagram (K : ∀ j, (M.obj j).Subcomplex)
    (h : ∀ ⦃i j⦄ (f : i ⟶ j) ⦃m⦄, ∀ x ∈ (K i).obj m, (M.map f).app m x ∈ (K j).obj m) :
    J ⥤ SSet.{u} where
  obj j := K j
  map {i j} f := Subcomplex.lift ((K i).ι ≫ M.map f) (range_ι_comp_le M h f)
  map_id j := by
    rw [← cancel_mono (K j).ι, Subcomplex.lift_ι, M.map_id, Category.comp_id, Category.id_comp]
  map_comp f g := by
    rw [← cancel_mono (K _).ι, Subcomplex.lift_ι, M.map_comp, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Category.assoc]

/-- The inclusion of a subdiagram. -/
private def subdiagramι (K : ∀ j, (M.obj j).Subcomplex)
    (h : ∀ ⦃i j⦄ (f : i ⟶ j) ⦃m⦄, ∀ x ∈ (K i).obj m, (M.map f).app m x ∈ (K j).obj m) :
    subdiagram M K h ⟶ M where
  app j := (K j).ι
  naturality _ _ f := Subcomplex.lift_ι _ (range_ι_comp_le M h f)

/-- The closure argument for a diagram with small sets of vertices. -/
private lemma exists_small_subdiagram [Small.{w} J] [LocallySmall.{w} J]
    [∀ j, Quasicategory (M.obj j)] [∀ j, IsLocallySmall.{w} (M.obj j)]
    [∀ j, Small.{w} ((M.obj j) _⦋0⦌)] :
    ∃ (K : ∀ j, (M.obj j).Subcomplex) (_ : ∀ j, Quasicategory (K j : SSet.{u})),
      (∀ ⦃i j⦄ (f : i ⟶ j) ⦃m⦄, ∀ x ∈ (K i).obj m, (M.map f).app m x ∈ (K j).obj m) ∧
      (∀ j, Small.{w} (Σ n : ℕ, (K j : SSet.{u}) _⦋n⦌)) ∧
      ∀ j, QCat.IsCategoricalEquivalence (X := ⟨K j, inferInstance⟩)
        (Y := ⟨M.obj j, inferInstance⟩) (ObjectProperty.homMk (K j).ι) := by
  choose S R hS hR hS₀ h using fun j ↦
    exists_small_isCategoricalEquivalence_ι_of_isFillerClosed.{w} (M.obj j)
  let c (j : J) (s : Σ n : ℕ, (M.obj j) _⦋n⦌) : Σ n : ℕ, (total M.obj) _⦋n⦌ := ⟨s.1, ⟨j, s.2⟩⟩
  obtain ⟨K, hs, hK, hK₀, hK₁⟩ := Subcomplex.exists_small_isFillerClosed.{w} (Q := total M.obj)
    (R := fun s ↦ (Set.range fun x : R s.2.1 ⟨s.1, s.2.2⟩ ↦ c s.2.1 x.val) ∪
      Set.range fun f : Σ j : J, s.2.1 ⟶ j ↦ c f.1 ⟨s.1, (M.map f.2).app _ s.2.2⟩)
    (fun _ ↦ inferInstance) (Set.range fun s : Σ j, S j ↦ c s.1 s.2.val)
  have hK₂ (j) (s) (hs : s ∈ S j) : s.2 ∈ (component K j).obj (op ⦋s.1⦌) :=
    hK₀ _ ⟨⟨j, s, hs⟩, rfl⟩
  have hK' (j) : (component K j).IsFillerClosed :=
    isFillerClosed_component hK fun x ↦ hK₂ j _ (hS₀ j x)
  refine ⟨component K, fun j ↦ (hK' j).quasicategory, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rintro i j f ⟨⟨m⟩⟩ x hx
    exact hK₁ _ hx _ (.inr ⟨⟨j, f⟩, rfl⟩)
  · refine small_of_injective (β := Σ n : ℕ, (K : SSet.{u}) _⦋n⦌)
      (f := fun s ↦ ⟨s.1, ⟨⟨j, s.2.val⟩, s.2.property⟩⟩) fun ⟨n, x⟩ ⟨m, y⟩ h ↦ ?_
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have h := Subtype.ext_iff.1 (eq_of_heq h)
    exact congrArg _ (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 h).2))
  · exact h j _ (hK' j) (hK₂ j) fun n x hx s hs ↦ hK₁ _ hx _ (.inl ⟨⟨s, hs⟩, rfl⟩)

end

/-- **Small models of diagrams.** A diagram of quasicategories which are locally `w`-small with
essentially `w`-small homotopy categories, indexed by a `w`-small category, is equivalent to the
universe lift of a diagram of quasicategories in the universe `w`. -/
theorem exists_small_diagram {J : Type (max w u)} [Category.{v} J] [Small.{w} J]
    [LocallySmall.{w} J] (M : J ⥤ SSet.{max w u}) [∀ j, Quasicategory (M.obj j)]
    [∀ j, IsLocallySmall.{w} (M.obj j)] [∀ j, EssentiallySmall.{w} (M.obj j).HomotopyCategory] :
    ∃ (L : J ⥤ SSet.{w}) (_ : ∀ j, Quasicategory (uliftFunctor.{u}.obj (L.obj j)))
      (α : L ⋙ uliftFunctor.{u} ⟶ M), ∀ j, QCat.IsCategoricalEquivalence
        (X := ⟨uliftFunctor.{u}.obj (L.obj j), inferInstance⟩) (Y := ⟨M.obj j, inferInstance⟩)
          (ObjectProperty.homMk (α.app j)) := by
  -- Full subcategories on small sets of vertices.
  choose S hS hS' using fun j ↦ exists_small_representatives.{w} (M.obj j)
  let T (j : J) : Set ((M.obj j) _⦋0⦌) :=
    Set.range fun d : Σ (i : J) (_ : i ⟶ j), S i ↦ (M.map d.2.1).app _ d.2.2.val
  have hT (j) (x) (hx : x ∈ S j) : x ∈ T j :=
    ⟨⟨j, 𝟙 j, x, hx⟩, ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_id j) _) x⟩
  let K₁ (j : J) : (M.obj j).Subcomplex := (M.obj j).fullEnhancedSubcategory (· ∈ T j)
  have hK₁ : ∀ ⦃i j⦄ (f : i ⟶ j) ⦃m⦄, ∀ x ∈ (K₁ i).obj m, (M.map f).app m x ∈ (K₁ j).obj m := by
    intro i j f m x hx
    refine (range_le_fullEnhancedSubcategory_iff (P := (· ∈ T j)) ((K₁ i).ι ≫ M.map f)).2
      (fun y ↦ ?_) _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨⟨k, g, z⟩, hz⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 y.property
    refine ⟨⟨k, g ≫ f, z⟩, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_comp g f) _) z.val).trans ?_
    exact congrArg ((M.map f).app _) hz
  let M₁ := subdiagram M K₁ hK₁
  have hM₁ (j) : Quasicategory (M₁.obj j) :=
    inferInstanceAs (Quasicategory ((M.obj j).fullEnhancedSubcategory (· ∈ T j) : SSet))
  have hM₁' (j) : IsLocallySmall.{w} (M₁.obj j) :=
    inferInstanceAs (IsLocallySmall.{w} ((M.obj j).fullEnhancedSubcategory (· ∈ T j) : SSet))
  have hM₁'' (j) : Small.{w} ((M₁.obj j) _⦋0⦌) :=
    small_of_injective (fullEnhancedSubcategory.verticesEquiv (· ∈ T j)).injective
  -- The closure argument.
  obtain ⟨K₂, _, hK₂, hs, h⟩ := exists_small_subdiagram.{w} M₁
  let M₂ := subdiagram M₁ K₂ hK₂
  choose L e using fun j ↦ exists_iso_uliftFunctor_obj.{w, u} (K₂ j : SSet.{max w u})
  let e' (j) : uliftFunctor.{u}.obj (L j) ≅ M₂.obj j := (e j).some
  let L' : J ⥤ SSet.{w} :=
    { obj := L
      map f := uliftFunctor.{u}.preimage ((e' _).hom ≫ M₂.map f ≫ (e' _).inv)
      map_id j := uliftFunctor.{u}.map_injective (by simp)
      map_comp f g := uliftFunctor.{u}.map_injective (by simp) }
  let β : L' ⋙ uliftFunctor.{u} ⟶ M₂ :=
    { app j := (e' j).hom
      naturality i j f := by simp [L'] }
  have hM₂ (j) : Quasicategory (M₂.obj j) := inferInstanceAs (Quasicategory (K₂ j : SSet))
  have hq (j) : Quasicategory (uliftFunctor.{u}.obj (L j)) := quasicategory_of_iso (e' j)
  refine ⟨L', hq, β ≫ subdiagramι M₁ K₂ hK₂ ≫ subdiagramι M K₁ hK₁, fun j ↦ ?_⟩
  have h₁ := QCat.isCategoricalEquivalence_fullEnhancedSubcategory_ι (· ∈ T j) fun x ↦
    have ⟨y, hy, e⟩ := hS' j x
    ⟨y, hT j y hy, e⟩
  have h₂ := (h j).comp h₁
  exact (QCat.IsCategoricalEquivalence.iff_of_comm_iso
    (X := ⟨uliftFunctor.{u}.obj (L j), inferInstance⟩) (Y := ⟨M.obj j, inferInstance⟩)
    (X' := ⟨M₂.obj j, inferInstance⟩) (Y' := ⟨M.obj j, inferInstance⟩) (e' j) (Iso.refl _)
      (Category.comp_id _)).2 h₂

end SSet
