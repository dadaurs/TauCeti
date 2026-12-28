/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Join
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Adding one vertex to the nerve of a poset

Let `S` be a subset of a partially ordered set and let `y` be an element outside `S`. The nerve
of `S ∪ {y}` is obtained from the nerve of `S` by gluing the chains through `y`, which form the
join of the nerve of the elements of `S` below `y`, a point, and the nerve of the elements of `S`
above `y`. Consequently a diagram on the nerve of `S` is extended to `y` by filling a single join.

## Main declarations

* `CategoryTheory.nerve.setMap`: the inclusion of nerves of subsets.
* `CategoryTheory.nerve.isPushout_insert`: the pushout square.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite CategoryTheory.Limits

/-- A commutative square of monomorphisms of simplicial sets is a pushout if every simplex of the
target lifts to one of the two pieces, and every simplex of one piece which lifts to the other
lifts to their intersection. -/
theorem SSet.isPushout_of_exists_comp {W X Y Z : SSet.{u}} {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z}
    {b : Y ⟶ Z} [Mono t] [Mono r] [Mono b] (w : t ≫ r = l ≫ b)
    (hcover : ∀ (n : ℕ) (s : Δ[n] ⟶ Z), (∃ a, a ≫ r = s) ∨ ∃ a, a ≫ b = s)
    (hinter : ∀ (n : ℕ) (x : Δ[n] ⟶ X) (y : Δ[n] ⟶ Y), x ≫ r = y ≫ b → ∃ a, a ≫ t = x) :
    IsPushout t l r b where
  w := w
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun ⟨⟨n⟩⟩ ↦ by
    have hb : Function.Injective (b.app (op ⦋n⦌)) :=
      (CategoryTheory.mono_iff_injective _).1 inferInstance
    have hw (x) : r.app (op ⦋n⦌) (t.app _ x) = b.app _ (l.app _ x) :=
      congrArg (fun g ↦ g.app (op ⦋n⦌) x) w
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).invFun (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
    · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
      · ext x
        exact hw x
      · intro x x' h
        exact (CategoryTheory.mono_iff_injective (t.app (op ⦋n⦌))).1 inferInstance h.1
      · intro x y h
        obtain ⟨e, he⟩ := hinter n (yonedaEquiv.symm x) (yonedaEquiv.symm y)
          (yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using h))
        have he' : t.app _ (yonedaEquiv e) = x := by
          rw [← yonedaEquiv_comp, he, Equiv.apply_symm_apply]
        exact ⟨yonedaEquiv e, he', hb ((hw _).symm.trans (by rw [he']; exact h))⟩
    · refine Set.eq_univ_of_forall fun s ↦ ?_
      obtain ⟨a, ha⟩ | ⟨a, ha⟩ := hcover n (yonedaEquiv.symm s)
      · exact .inl ⟨yonedaEquiv a, by
          exact (yonedaEquiv_comp _ _).symm.trans (by rw [ha, Equiv.apply_symm_apply])⟩
      · exact .inr ⟨yonedaEquiv a, by
          exact (yonedaEquiv_comp _ _).symm.trans (by rw [ha, Equiv.apply_symm_apply])⟩
    · intro x y _ _ h
      exact hb h)⟩

/-- The value of a constant map of simplicial sets at a vertex. -/
lemma SSet.const_app_zero_apply {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  simp

namespace CategoryTheory.nerve

variable {P : Type u} [PartialOrder P]

/-- The vertex of the nerve of a preorder given by an element. -/
abbrev vert {A : Type u} [Preorder A] (x : A) : (nerve A) _⦋0⦌ := nerveEquiv.symm x

/-- The edge of the nerve of a preorder given by an inequality. -/
abbrev leEdge {A : Type u} [Preorder A] {x y : A} (h : x ≤ y) : (nerve A).Edge (vert x) (vert y) :=
  nerve.edgeMk (homOfLE h)

/-- Edges of the nerve of a preorder are determined by their endpoints. -/
lemma edge_eq_of_eq {A : Type u} [Preorder A] {x y x' y' : (nerve A) _⦋0⦌}
    (e : (nerve A).Edge x y) (e' : (nerve A).Edge x' y') (hx : x = x') (hy : y = y') :
    e.edge = e'.edge := by
  subst hx hy
  exact congrArg SSet.Edge.edge (nerve.homEquiv.injective (Subsingleton.elim _ _))

/-- The inclusion of the nerves of two subsets of a partially ordered set. -/
def setMap {A B : Set P} (h : A ⊆ B) : nerve A ⟶ nerve B :=
  nerveMap (show Monotone (Set.inclusion h) from fun _ _ e ↦ e).functor

section

variable {A B : Set P} (h : A ⊆ B)

@[simp]
lemma nerveEquiv_setMap_app (x : (nerve A) _⦋0⦌) :
    (nerveEquiv ((setMap h).app _ x)).val = (nerveEquiv x).val := rfl

lemma setMap_app_leEdge {x y : A} (e : x ≤ y) :
    (setMap h).app _ (leEdge e).edge =
      (leEdge (show Set.inclusion h x ≤ Set.inclusion h y from e)).edge :=
  edge_eq_of_eq ((leEdge e).map (setMap h)) _ rfl rfl

instance mono_setMap : Mono (setMap h) :=
  mono_nerveMap_of_injective (Set.inclusion_injective h)

@[reassoc (attr := simp)]
lemma setMap_comp {D : Set P} (h' : B ⊆ D) : setMap h ≫ setMap h' = setMap (h.trans h') := rfl

/-- A map to the nerve of a subset whose vertices lie in a smaller subset factors through it. -/
lemma exists_comp_setMap {X : SSet.{u}} (s : X ⟶ nerve B)
    (hs : ∀ x : X _⦋0⦌, (nerveEquiv (s.app _ x)).val ∈ A) :
    ∃ t : X ⟶ nerve A, t ≫ setMap h = s :=
  ⟨homOfVertex (fun x ↦ ⟨_, hs x⟩) (fun _ _ e ↦ le_of_edge s e),
    hom_ext_of_preorder fun x ↦ Subtype.ext (by
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveEquiv_setMap_app,
        nerveEquiv_homOfVertex_app])⟩

end

variable (S : Set P) (y : P)

/-- The elements of a subset strictly below a given element. -/
abbrev below : Set P := {x | x ∈ S ∧ x < y}

/-- The elements of a subset strictly above a given element. -/
abbrev above : Set P := {x | x ∈ S ∧ y < x}

lemma below_subset : below S y ⊆ S := fun _ h ↦ h.1
lemma above_subset : above S y ⊆ S := fun _ h ↦ h.1
lemma below_subset_insert : below S y ⊆ insert y S := fun _ h ↦ .inr h.1
lemma above_subset_insert : above S y ⊆ insert y S := fun _ h ↦ .inr h.1

lemma link_le (k : (nerve (below S y)) _⦋0⦌) (l : (nerve (above S y)) _⦋0⦌) :
    nerveEquiv ((setMap (below_subset S y)).app _ k) ≤
      nerveEquiv ((setMap (above_subset S y)).app _ l) :=
  ((nerveEquiv k).property.2.trans (nerveEquiv l).property.2).le

/-- The chains of `S` whose elements are comparable with `y`. -/
noncomputable def linkMap : join (nerve (below S y)) (nerve (above S y)) ⟶ nerve S :=
  joinDesc (setMap (below_subset S y)) (setMap (above_subset S y))
    (link_le S y)

lemma lowerStar_le (k : (nerve (below S y)) _⦋0⦌) (_l : (Δ[0] : SSet.{u}) _⦋0⦌) :
    nerveEquiv ((setMap (below_subset_insert S y)).app _ k) ≤
      nerveEquiv ((const (nerveEquiv.symm ⟨y, Set.mem_insert y S⟩) :
        Δ[0] ⟶ nerve (insert y S : Set P)).app _ _l) :=
  (nerveEquiv k).property.2.le

/-- The chains of elements of `S` below `y`, possibly ending in `y`. -/
noncomputable def lowerStarMap : join (nerve (below S y)) Δ[0] ⟶ nerve (insert y S : Set P) :=
  joinDesc (setMap (below_subset_insert S y)) (const (nerveEquiv.symm ⟨y, Set.mem_insert y S⟩))
    (lowerStar_le S y)

lemma lowerStarMap_le (k : (join (nerve (below S y)) Δ[0]) _⦋0⦌) :
    (nerveEquiv ((lowerStarMap S y).app _ k)).val ≤ y := by
  unfold lowerStarMap
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := join.vertex_cases k
  · rw [joinDesc_app_inl_app]
    exact (nerveEquiv k).property.2.le
  · rw [joinDesc_app_inr_app]
    exact le_rfl

lemma star_le (k : (join (nerve (below S y)) Δ[0]) _⦋0⦌) (l : (nerve (above S y)) _⦋0⦌) :
    nerveEquiv ((lowerStarMap S y).app _ k) ≤
      nerveEquiv ((setMap (above_subset_insert S y)).app _ l) :=
  (lowerStarMap_le S y k).trans (nerveEquiv l).property.2.le

/-- The chains of `S ∪ {y}` whose elements are comparable with `y`. -/
noncomputable def starMap :
    join (join (nerve (below S y)) Δ[0]) (nerve (above S y)) ⟶ nerve (insert y S : Set P) :=
  joinDesc (lowerStarMap S y) (setMap (above_subset_insert S y))
    (star_le S y)

/-- The value of the star at an element below the new vertex. -/
lemma starMap_app_inl_inl {n : SimplexCategoryᵒᵖ} (k : (nerve (below S y)).obj n) :
    (starMap S y).app n ((join.inl _ _).app n ((join.inl _ _).app n k)) =
      (setMap (below_subset_insert S y)).app n k := by
  rw [starMap, joinDesc_app_inl_app, lowerStarMap, joinDesc_app_inl_app]

/-- The value of the star at the new vertex. -/
lemma starMap_app_inl_inr (k : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (starMap S y).app _ ((join.inl _ _).app _ ((join.inr _ _).app _ k)) =
      vert ⟨y, Set.mem_insert y S⟩ := by
  rw [starMap, joinDesc_app_inl_app, lowerStarMap, joinDesc_app_inr_app]
  exact SSet.const_app_zero_apply _ _

/-- The value of the star at an element above the new vertex. -/
lemma starMap_app_inr {n : SimplexCategoryᵒᵖ} (k : (nerve (above S y)).obj n) :
    (starMap S y).app n ((join.inr _ _).app n k) =
      (setMap (above_subset_insert S y)).app n k := by
  rw [starMap, joinDesc_app_inr_app]

open Classical in
/-- The cut of `S` separating the elements below `y` from the others. -/
noncomputable def cutLT (A : Set P) : A ⥤ Fin 2 :=
  (show Monotone (fun x : A ↦ if x.val < y then (0 : Fin 2) else 1) from fun a b h ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (lt_of_le_of_lt (show a.val ≤ b.val from h) h₂) h₁
    · exact le_rfl).functor

open Classical in
/-- The cut of `S` separating the elements which are at most `y` from the others. -/
noncomputable def cutLE (A : Set P) : A ⥤ Fin 2 :=
  (show Monotone (fun x : A ↦ if x.val ≤ y then (0 : Fin 2) else 1) from fun a b h ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_trans (show a.val ≤ b.val from h) h₂) h₁
    · exact le_rfl).functor

lemma cutLT_obj_eq_zero_iff (A : Set P) (x : A) : (cutLT y A).obj x = 0 ↔ x.val < y := by
  classical
  change (if x.val < y then (0 : Fin 2) else 1) = 0 ↔ _
  split_ifs <;> simp_all

lemma cutLE_obj_eq_zero_iff (A : Set P) (x : A) : (cutLE y A).obj x = 0 ↔ x.val ≤ y := by
  classical
  change (if x.val ≤ y then (0 : Fin 2) else 1) = 0 ↔ _
  split_ifs <;> simp_all

lemma eq_one_of_ne_zero {i : Fin 2} (h : i ≠ 0) : i = 1 := by omega

instance mono_linkMap : Mono (linkMap S y) :=
  mono_joinDesc _ _ _ (cutLT y S) (fun k ↦ (cutLT_obj_eq_zero_iff ..).2 (nerveEquiv k).property.2)
    (fun l ↦ eq_one_of_ne_zero fun e ↦
      ((cutLT_obj_eq_zero_iff ..).1 e).not_gt (nerveEquiv l).property.2)

instance mono_lowerStarMap : Mono (lowerStarMap S y) :=
  have : Mono (const (nerveEquiv.symm ⟨y, Set.mem_insert y S⟩) :
    Δ[0] ⟶ nerve (insert y S : Set P)) := stdSimplex.isTerminalObj₀.mono_from _
  mono_joinDesc _ _ _ (cutLT y _)
    (fun k ↦ (cutLT_obj_eq_zero_iff ..).2 (nerveEquiv k).property.2)
    (fun _ ↦ eq_one_of_ne_zero fun e ↦ ((cutLT_obj_eq_zero_iff ..).1 e).ne rfl)

instance mono_starMap : Mono (starMap S y) :=
  mono_joinDesc _ _ _ (cutLE y _)
    (fun k ↦ (cutLE_obj_eq_zero_iff ..).2 (lowerStarMap_le S y k))
    (fun l ↦ eq_one_of_ne_zero fun e ↦
      ((cutLE_obj_eq_zero_iff ..).1 e).not_gt (nerveEquiv l).property.2)

lemma starMap_comparable (x : (join (join (nerve (below S y)) Δ[0]) (nerve (above S y))) _⦋0⦌) :
    (nerveEquiv ((starMap S y).app _ x)).val ≤ y ∨
      y ≤ (nerveEquiv ((starMap S y).app _ x)).val := by
  obtain ⟨k, rfl⟩ | ⟨l, rfl⟩ := join.vertex_cases x
  · left
    rw [starMap, joinDesc_app_inl_app]
    exact lowerStarMap_le S y k
  · right
    rw [starMap, joinDesc_app_inr_app]
    exact (nerveEquiv l).property.2.le

lemma starMap_comm : linkMap S y ≫ setMap (Set.subset_insert y S) =
    join.map (join.inl _ _) (𝟙 _) ≫ starMap S y :=
  join_hom_ext_of_preorder
    (by simp [linkMap, starMap, lowerStarMap]) (by simp [linkMap, starMap])

lemma exists_comp_linkMap {X : SSet.{u}} (s : X ⟶ nerve S) (hy : y ∉ S)
    (hs : ∀ x : X _⦋0⦌, (nerveEquiv (s.app _ x)).val ≤ y ∨ y ≤ (nerveEquiv (s.app _ x)).val) :
    ∃ t, t ≫ linkMap S y = s := by
  obtain ⟨a, ha⟩ := exists_comp_setMap (below_subset S y)
    (Subcomplex.ι (joinFiber (s ≫ toStdSimplex (cutLT y S)) 0) ≫ s)
    (fun x ↦ ⟨(nerveEquiv (s.app _ x.val)).property, by
      have := (mem_joinFiber_iff _ _ _).1 x.property 0
      exact (cutLT_obj_eq_zero_iff ..).1
        ((toStdSimplex_app_apply (cutLT y S) (s.app _ x.val) 0).symm.trans this)⟩)
  obtain ⟨b, hb⟩ := exists_comp_setMap (above_subset S y)
    (Subcomplex.ι (joinFiber (s ≫ toStdSimplex (cutLT y S)) 1) ≫ s)
    (fun x ↦ ⟨(nerveEquiv (s.app _ x.val)).property, by
      have := (toStdSimplex_app_apply (cutLT y S) (s.app _ x.val) 0).symm.trans
        ((mem_joinFiber_iff _ _ _).1 x.property 0)
      have h₁ : ¬ (nerveEquiv (s.app _ x.val)).val < y := fun h ↦
        absurd (((cutLT_obj_eq_zero_iff y S _).2 h).symm.trans this) (by decide)
      have h₂ : (nerveEquiv (s.app _ x.val)).val ≠ y := fun h ↦
        hy (h ▸ (nerveEquiv (s.app _ x.val)).property)
      exact ((hs x.val).resolve_left fun h ↦ h₁ (lt_of_le_of_ne h h₂)).lt_of_ne h₂.symm⟩)
  exact exists_comp_joinDesc _ _ _ _ s a ha b hb

lemma exists_comp_starMap {X : SSet.{u}} (s : X ⟶ nerve (insert y S : Set P))
    (hs : ∀ x : X _⦋0⦌, (nerveEquiv (s.app _ x)).val ≤ y ∨ y ≤ (nerveEquiv (s.app _ x)).val) :
    ∃ t, t ≫ starMap S y = s := by
  let A : Set P := insert y S
  -- the part below `y`
  let s₀ := Subcomplex.ι (joinFiber (s ≫ toStdSimplex (cutLE y A)) 0) ≫ s
  have h₀ (x : (joinFiber (s ≫ toStdSimplex (cutLE y A)) 0 : SSet) _⦋0⦌) :
      (nerveEquiv (s₀.app _ x)).val ≤ y :=
    (cutLE_obj_eq_zero_iff ..).1
      ((toStdSimplex_app_apply (cutLE y A) (s.app _ x.val) 0).symm.trans
        ((mem_joinFiber_iff _ _ _).1 x.property 0))
  obtain ⟨a, ha⟩ := exists_comp_setMap (below_subset_insert S y)
    (Subcomplex.ι (joinFiber (s₀ ≫ toStdSimplex (cutLT y A)) 0) ≫ s₀)
    (fun x ↦ by
      have := (cutLT_obj_eq_zero_iff ..).1
        ((toStdSimplex_app_apply (cutLT y A) (s₀.app _ x.val) 0).symm.trans
          ((mem_joinFiber_iff _ _ _).1 x.property 0))
      exact ⟨(nerveEquiv (s₀.app _ x.val)).property.resolve_left this.ne, this⟩)
  obtain ⟨c, hc⟩ : ∃ t, t ≫ lowerStarMap S y = s₀ := by
    refine exists_comp_joinDesc _ _ _ (cutLT y A) s₀ a ha (stdSimplex.isTerminalObj₀.from _) ?_
    refine hom_ext_of_preorder fun x ↦ Subtype.ext ?_
    have := (toStdSimplex_app_apply (cutLT y A) (s₀.app _ x.val) 0).symm.trans
      ((mem_joinFiber_iff _ _ _).1 x.property 0)
    by_contra h
    exact absurd (((cutLT_obj_eq_zero_iff y A _).2
      (lt_of_le_of_ne (h₀ x.val) fun e ↦ h e.symm)).symm.trans this) (by decide)
  obtain ⟨b, hb⟩ := exists_comp_setMap (above_subset_insert S y)
    (Subcomplex.ι (joinFiber (s ≫ toStdSimplex (cutLE y A)) 1) ≫ s)
    (fun x ↦ by
      have := (toStdSimplex_app_apply (cutLE y A) (s.app _ x.val) 0).symm.trans
        ((mem_joinFiber_iff _ _ _).1 x.property 0)
      have h₁ : ¬ (nerveEquiv (s.app _ x.val)).val ≤ y := fun h ↦
        absurd (((cutLE_obj_eq_zero_iff y A _).2 h).symm.trans this) (by decide)
      exact ⟨(nerveEquiv (s.app _ x.val)).property.resolve_left fun h ↦ h₁ h.le,
        lt_of_le_not_ge ((hs x.val).resolve_left h₁) h₁⟩)
  exact exists_comp_joinDesc _ _ _ _ s c hc b hb

/-- The vertices of a simplex of the nerve of a partially ordered set are totally ordered. -/
lemma le_total_of_stdSimplex {n : ℕ} (s : Δ[n] ⟶ nerve P) (i j : (Δ[n] : SSet.{u}) _⦋0⦌) :
    nerveEquiv (s.app _ i) ≤ nerveEquiv (s.app _ j) ∨
      nerveEquiv (s.app _ j) ≤ nerveEquiv (s.app _ i) := by
  have key (a b : Fin (n + 1)) (h : a ≤ b) :
      nerveEquiv (s.app _ (stdSimplex.obj₀Equiv.symm a)) ≤
        nerveEquiv (s.app _ (stdSimplex.obj₀Equiv.symm b)) :=
    le_of_edge s (Edge.mk (stdSimplex.edge n a b h) (by ext k; fin_cases k; rfl)
      (by ext k; fin_cases k; rfl))
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  exact (le_total a b).imp (key a b) (key b a)

/-- **Adding a vertex.** The nerve of `S ∪ {y}` is obtained from the nerve of `S` by gluing the
chains through `y`. -/
theorem isPushout_insert (hy : y ∉ S) :
    IsPushout (linkMap S y) (join.map (join.inl _ _) (𝟙 _)) (setMap (Set.subset_insert y S))
      (starMap S y) := by
  refine isPushout_of_exists_comp (starMap_comm S y) (fun n s ↦ ?_)
    (fun n a b h ↦ ?_)
  · by_cases hs : ∃ i : (Δ[n] : SSet.{u}) _⦋0⦌, (nerveEquiv (s.app _ i)).val = y
    · obtain ⟨i, hi⟩ := hs
      exact .inr (exists_comp_starMap S y s fun x ↦
        (le_total_of_stdSimplex s x i).imp (fun h ↦ (show _ ≤ _ from h).trans_eq hi)
          (fun h ↦ hi.symm.trans_le h))
    · exact .inl (exists_comp_setMap _ s fun x ↦
        (nerveEquiv (s.app _ x)).property.resolve_left fun h ↦ hs ⟨x, h⟩)
  · refine exists_comp_linkMap S y a hy fun x ↦ ?_
    have hx := congrArg (fun g ↦ (nerveEquiv (g.app _ x)).val) h
    have hx' : (nerveEquiv (a.app _ x)).val =
      (nerveEquiv ((starMap S y).app _ (b.app _ x))).val := hx
    rw [hx']
    exact starMap_comparable S y _

end CategoryTheory.nerve
