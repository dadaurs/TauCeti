/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Insertion
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Pushout
import Mathlib.Data.Set.Card

/-!
# Limits of diagrams on the nerve of a poset

Let `F` be a diagram on the nerve of a partially ordered set `P`. Its value at an element `a`
maps to its values on every subset `S` whose elements are at least `a`, and we say that `F` has
its limit over `S` at `a` if this cone is a limit cone.

If `F` has at each of finitely many elements `t` its limit over the elements of `S` above `t`,
then adding these elements to `S` does not change the cones over the restriction of `F`. This is
the transitivity of limits along a right Kan extension of finite posets.

## Main declarations

* `CategoryTheory.nerve.IsLimitAt`: the value at an element is the limit over a subset.
* `CategoryTheory.nerve.exists_extension_insert_of_isLimit`: a diagram extends by a limit to one
  more element.
* `CategoryTheory.nerve.rlp_restrictCones`: adding limits to a diagram does not change its cones.
* `CategoryTheory.nerve.isLimitAt_iff_of_subset`: nor does it change its limit.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.3.2.8.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty

namespace SSet.slice

variable {C : SSet.{u}}

/-- Let `g` be a diagram on the join of `B` with the cone on `A`, whose restriction to the cone is
a limit cone. Removing the cone point from the shape does not change the cones over `g`. -/
lemma IsLimit.rlp_map_join_inr {A B : SSet.{u}} (g : join B (join Δ[0] A) ⟶ C)
    {c : (slice (join.inr _ _ ≫ join.inr _ _ ≫ g)) _⦋0⦌}
    (hc : IsLimit _ c) (hg : (objEquiv c).val = join.inr _ _ ≫ g) :
    (monomorphisms SSet.{u}).rlp (map (join.map (𝟙 B) (join.inr Δ[0] A)) (𝟙 C) (by simp) :
      slice g ⟶ slice (join.map (𝟙 B) (join.inr Δ[0] A) ≫ g)) := by
  have h₁ := (rlp_map_iff_of_eq (q' := join.inr _ _ ≫ join.inr _ _ ≫ g) _ _ hg _
    (by rw [Category.comp_id])).1 ((isLimit_iff_rlp_map_inr c).1 hc)
  let q : B ⟶ slice (join.inr B (join Δ[0] A) ≫ g) := homEquiv.symm ⟨g, rfl⟩
  have hq : (homEquiv q).val = g := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₂ := (MorphismProperty.cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _
    (iteratedIso _).hom).2 (rlp_map_of_rlp_monomorphisms q _ h₁ rfl)
  rw [map_map_comp_iteratedIso_hom (q := q) (join.inr Δ[0] A) (𝟙 B) (𝟙 C) _ rfl,
    MorphismProperty.cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp] at h₂
  exact (rlp_map_iff_of_eq _ _ hq _ _).1 h₂

end SSet.slice

namespace CategoryTheory.nerve

variable {C : SSet.{u}} {P : Type u} [PartialOrder P]

/-- The inclusion of the nerve of a subset of a partially ordered set. -/
def incl (S : Set P) : nerve S ⟶ nerve P :=
  nerveMap (show Monotone (Subtype.val : S → P) from fun _ _ e ↦ e).functor

@[simp]
lemma nerveEquiv_incl_app {S : Set P} (x : (nerve S) _⦋0⦌) :
    nerveEquiv ((incl S).app _ x) = (nerveEquiv x).val := rfl

@[reassoc (attr := simp)]
lemma setMap_incl {S T : Set P} (h : S ⊆ T) : setMap h ≫ incl T = incl S := rfl

instance mono_incl (S : Set P) : Mono (incl S) :=
  mono_nerveMap_of_injective Subtype.val_injective

/-- The cone on the nerve of a subset with an element below it as its apex. -/
noncomputable def coneMap {S : Set P} {a : P} (h : a ∈ lowerBounds S) :
    join Δ[0] (nerve S) ⟶ nerve P :=
  joinDesc (const (vert a)) (incl S) fun k l ↦ by
    rw [const_app_zero_apply]
    exact h (nerveEquiv l).property

section

variable {S T : Set P} {a : P}

@[reassoc (attr := simp)]
lemma inl_coneMap (h : a ∈ lowerBounds S) :
    join.inl _ _ ≫ coneMap h = const (vert a) :=
  inl_joinDesc ..

@[reassoc (attr := simp)]
lemma inr_coneMap (h : a ∈ lowerBounds S) : join.inr _ _ ≫ coneMap h = incl S :=
  inr_joinDesc ..

@[reassoc (attr := simp)]
lemma map_coneMap (h : a ∈ lowerBounds T) (hS : S ⊆ T) :
    join.map (𝟙 _) (setMap hS) ≫ coneMap h = coneMap fun _ e ↦ h (hS e) :=
  eq_joinDesc _ (by rw [join.inl_map_assoc, inl_coneMap, Category.id_comp])
    (by rw [join.inr_map_assoc, inr_coneMap, setMap_incl])

variable (F : nerve P ⟶ C)

/-- The cone over the restriction of a diagram to a subset given by its value at a lower bound. -/
noncomputable def coneAt (h : a ∈ lowerBounds S) : (slice (incl S ≫ F)) _⦋0⦌ :=
  slice.objEquiv.symm ⟨coneMap h ≫ F, by rw [inr_coneMap_assoc]⟩

@[simp]
lemma objEquiv_coneAt (h : a ∈ lowerBounds S) :
    (slice.objEquiv (coneAt F h)).val = coneMap h ≫ F :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The value of a diagram at a lower bound of a subset is its limit over the subset. -/
def IsLimitAt (a : P) (S : Set P) : Prop :=
  ∃ h : a ∈ lowerBounds S, slice.IsLimit _ (coneAt F h)

variable {F}

lemma IsLimitAt.isLimit (h : IsLimitAt F a S) (h' : a ∈ lowerBounds S) :
    slice.IsLimit _ (coneAt F h') := h.choose_spec

variable (F) in
/-- Restriction of cones to a smaller subset. -/
noncomputable abbrev restrictCones (h : S ⊆ T) : slice (incl T ≫ F) ⟶ slice (incl S ≫ F) :=
  slice.map (setMap h) (𝟙 C) (by rw [Category.comp_id, setMap_incl_assoc])

lemma restrictCones_coneAt (h : a ∈ lowerBounds T) (hS : S ⊆ T) :
    (restrictCones F hS).app _ (coneAt F h) = coneAt F fun _ e ↦ h (hS e) := by
  refine slice.objEquiv.injective (Subtype.ext ?_)
  rw [slice.objEquiv_map_app_coe, objEquiv_coneAt, Category.comp_id]
  exact (map_coneMap_assoc h hS F).trans (objEquiv_coneAt F _).symm

/-- If restricting cones is a trivial fibration, it detects limits. -/
lemma isLimitAt_iff_of_rlp (hS : S ⊆ T) (ht : (monomorphisms SSet.{u}).rlp (restrictCones F hS))
    (ha : a ∈ lowerBounds T) : IsLimitAt F a S ↔ IsLimitAt F a T := by
  have := isTerminalVertex_iff_of_rlp_monomorphisms ht (coneAt F ha)
  rw [restrictCones_coneAt] at this
  exact ⟨fun h ↦ ⟨ha, (slice.isLimit_iff _).2 (this.1 ((slice.isLimit_iff _).1 (h.isLimit _)))⟩,
    fun h ↦ ⟨_, (slice.isLimit_iff _).2 (this.2 ((slice.isLimit_iff _).1 (h.isLimit _)))⟩⟩

lemma restrictCones_comp {R : Set P} (hR : R ⊆ S) (hS : S ⊆ T) :
    restrictCones F hS ≫ restrictCones F hR = restrictCones F (hR.trans hS) := by
  simp only [slice.map_comp, setMap_comp, Category.comp_id]

/-- The chains through `y` and above it, as part of all chains through `y`. -/
@[reassoc]
lemma starMap_incl {y : P} (hb : y ∈ lowerBounds (above S y)) :
    join.map (join.inr _ _) (𝟙 _) ≫ starMap S y ≫ incl _ = coneMap hb := by
  refine eq_joinDesc _ ?_ ?_
  · rw [join.inl_map_assoc, starMap, inl_joinDesc_assoc, lowerStarMap, inr_joinDesc_assoc]
    rfl
  · rw [join.inr_map_assoc, starMap, inr_joinDesc_assoc, Category.id_comp, setMap_incl]

/-- Let `p` be a diagram on the nerve of `S ∪ {y}` which has at `y` its limit over the elements of
`S` above `y`. Restriction to `S` does not change the cones. -/
theorem rlp_map_setMap_insert {y : P} (hy : y ∉ S) (p : nerve (insert y S : Set P) ⟶ C)
    {c : (slice (setMap (above_subset_insert S y) ≫ p)) _⦋0⦌} (hc : slice.IsLimit _ c)
    (hcp : (slice.objEquiv c).val = join.map (join.inr _ _) (𝟙 _) ≫ starMap S y ≫ p) :
    (monomorphisms SSet.{u}).rlp (slice.map (setMap (Set.subset_insert y S)) (𝟙 C) (by simp) :
      slice p ⟶ slice (setMap (Set.subset_insert y S) ≫ p)) := by
  let e := join.associator (nerve (below S y)) Δ[0] (nerve (above S y))
  let g : join (nerve (below S y)) (join Δ[0] (nerve (above S y))) ⟶ C :=
    e.inv ≫ starMap S y ≫ p
  have hg : join.inr _ _ ≫ g = join.map (join.inr _ _) (𝟙 _) ≫ starMap S y ≫ p := by
    simp only [g, e, join.inr_associator_inv_assoc]
  let d : (slice (join.inr _ _ ≫ join.inr _ _ ≫ g)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨join.inr _ _ ≫ g, rfl⟩
  have hd : (slice.objEquiv d).val = join.inr _ _ ≫ g :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h₁ := (hc.of_val_eq (hcp.trans (hg.symm.trans hd.symm))).rlp_map_join_inr g hd
  have h₂ : (monomorphisms SSet.{u}).rlp (slice.map e.inv (𝟙 C) (by simp [g]) :
      slice (starMap S y ≫ p) ⟶ slice g) :=
    MorphismProperty.rlp_of_isIso _ _
  have h₃ := slice.rlp_map_comp _ _ h₂ h₁
  have he : join.map (𝟙 _) (join.inr _ _) ≫ e.inv = join.map (join.inl _ _) (𝟙 _) := by
    rw [Iso.comp_inv_eq]
    exact (join.map_inl_id_associator_hom _ _ _).symm
  have hs : join.map (join.inl _ _) (𝟙 _) ≫ starMap S y ≫ p =
      linkMap S y ≫ setMap (Set.subset_insert y S) ≫ p :=
    ((Category.assoc _ _ _).symm.trans ((starMap_comm S y).symm =≫ p)).trans
      (Category.assoc _ _ _)
  have sq := slice.isPullback_map_of_isPushout (isPushout_insert S y hy)
    (p := p) (pB := setMap (Set.subset_insert y S) ≫ p) (pD := starMap S y ≫ p)
    (pA := linkMap S y ≫ setMap (Set.subset_insert y S) ≫ p) (by simp) (by simp) (by simp) (by
      rw [Category.comp_id, hs])
  refine MorphismProperty.of_isPullback sq.flip ?_
  revert h₃
  generalize_proofs a b
  revert a b
  rw [he]
  have hg' : join.map (𝟙 _) (join.inr _ _) ≫ g =
      linkMap S y ≫ setMap (Set.subset_insert y S) ≫ p := by
    simp only [g, reassoc_of% he, hs]
  rw [hg']
  exact fun _ _ h ↦ h

/-- Adding an element at which the diagram has its limit over the elements above it does not
change the cones. -/
lemma IsLimitAt.rlp_restrictCones_insert {y : P} (hy : y ∉ S) (h : IsLimitAt F y (above S y)) :
    (monomorphisms SSet.{u}).rlp (restrictCones F (Set.subset_insert y S)) := by
  have hb : y ∈ lowerBounds (above S y) := fun _ e ↦ e.2.le
  exact rlp_map_setMap_insert hy (incl _ ≫ F) (h.isLimit hb)
    ((objEquiv_coneAt F hb).trans (starMap_incl_assoc hb F).symm)

/-- **Adding a limit.** Let `F` be a diagram on the nerve of `S` whose restriction to the elements
above `y ∉ S` has a limit. Then `F` extends to `S ∪ {y}` without changing its cones. -/
theorem exists_extension_insert_of_isLimit {y : P} (hy : y ∉ S) (F : nerve S ⟶ C)
    {c : (slice (setMap (above_subset S y) ≫ F)) _⦋0⦌} (hc : slice.IsLimit _ c) :
    ∃ (p : nerve (insert y S : Set P) ⟶ C) (h : setMap (Set.subset_insert y S) ≫ p = F),
      (monomorphisms SSet.{u}).rlp (slice.map (setMap (Set.subset_insert y S)) (𝟙 C)
        (by rw [Category.comp_id, h]) : slice p ⟶ slice F) := by
  let r := setMap (above_subset S y) ≫ F
  let a : nerve (below S y) ⟶ slice r := slice.homEquiv.symm ⟨linkMap S y ≫ F, by
    rw [← Category.assoc]
    exact congrArg (· ≫ F) (inr_joinDesc ..)⟩
  have ha : (slice.homEquiv a).val = linkMap S y ≫ F :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  obtain ⟨b, hb₁, hb₂⟩ : ∃ b : join (nerve (below S y)) Δ[0] ⟶ slice r,
      join.inl _ _ ≫ b = a ∧ join.inr _ _ ≫ b = SSet.yonedaEquiv.symm c := by
    have := isSplitEpi_of_rlp_monomorphisms
      ((isTerminalVertex_iff_rlp_monomorphisms_π c).1 ((slice.isLimit_iff c).1 hc))
    let a' := a ≫ section_ (slice.π (SSet.yonedaEquiv.symm c))
    exact ⟨(slice.homEquiv a').val,
      (slice.comp_π a').symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (IsSplitEpi.id _)).trans (Category.comp_id _))),
      (slice.homEquiv a').property⟩
  let g := (slice.homEquiv b).val
  have hg : linkMap S y ≫ F = join.map (join.inl _ _) (𝟙 _) ≫ g := by
    rw [← slice.homEquiv_comp_coe, hb₁]
    exact ha.symm
  have sq := isPushout_insert S y hy
  let G := sq.desc F g hg
  have hG₁ : setMap (Set.subset_insert y S) ≫ G = F := sq.inl_desc _ _ _
  have hG₂ : starMap S y ≫ G = g := sq.inr_desc _ _ _
  refine ⟨G, hG₁, ?_⟩
  have hr : setMap (above_subset_insert S y) ≫ G = r := by
    rw [← setMap_comp (above_subset S y) (Set.subset_insert y S), Category.assoc, hG₁]
  let c' : (slice (setMap (above_subset_insert S y) ≫ G)) _⦋0⦌ :=
    slice.objEquiv.symm ⟨(slice.objEquiv c).val, (slice.objEquiv c).property.trans hr.symm⟩
  have hc' : (slice.objEquiv c').val = (slice.objEquiv c).val :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have := rlp_map_setMap_insert hy G (hc.of_val_eq hc'.symm) (by
    rw [hc', hG₂, ← slice.homEquiv_comp_coe, hb₂, slice.objEquiv_apply])
  exact (slice.rlp_map_iff_of_eq _ _ rfl _ _).1 this

/-- **Limits do not change under adding limits.** If the diagram has, at each of finitely many
elements, its limit over the elements of `S` above it, then adding these elements to `S` does not
change the cones over the diagram. -/
theorem rlp_restrictCones {S T : Set P} (hS : S ⊆ T) (hfin : (T \ S).Finite)
    (h : ∀ y ∈ T, y ∉ S → IsLimitAt F y (above S y)) :
    (monomorphisms SSet.{u}).rlp (restrictCones F hS) := by
  obtain ⟨n, hn⟩ : ∃ n, (T \ S).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S T with
  | ind n ih =>
    by_cases he : T ⊆ S
    · obtain rfl := hS.antisymm he
      have : IsIso (setMap hS) := inferInstanceAs (IsIso (𝟙 (nerve S)))
      exact MorphismProperty.rlp_of_isIso _ _
    obtain ⟨y, hyT, hyS⟩ := Set.not_subset.1 he
    have hy : y ∈ T \ S := ⟨hyT, hyS⟩
    let T' := T \ {y}
    have hT' : S ⊆ T' := fun x hx ↦ ⟨hS hx, fun e ↦ hyS (e ▸ hx)⟩
    have hT : insert y T' = T := Set.insert_sdiff_self_of_mem hyT
    have hlt : ∀ {A B : Set P}, B \ A ⊆ (T \ S) \ {y} → (B \ A).ncard < n := fun hA ↦
      hn ▸ Set.ncard_lt_ncard ((hA.trans_ssubset (Set.sdiff_singleton_ssubset.2 hy))) hfin
    have h₁ := ih _ (hlt (A := S) (B := T') fun x hx ↦ ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩) hT'
      (hfin.subset fun x hx ↦ ⟨hx.1.1, hx.2⟩) (fun x hx ↦ h x hx.1) rfl
    have hab : above S y ⊆ above T' y := fun x hx ↦ ⟨hT' hx.1, hx.2⟩
    have hsub : above T' y \ above S y ⊆ (T \ S) \ {y} := fun x hx ↦
      ⟨⟨hx.1.1.1, fun e ↦ hx.2 ⟨e, hx.1.2⟩⟩, hx.1.1.2⟩
    have h₂ := ih _ (hlt hsub) hab (hfin.subset fun x hx ↦ (hsub hx).1) (fun x hx hx' ↦ by
      have : above (above S y) x = above S x := Set.ext fun z ↦
        ⟨fun hz ↦ ⟨hz.1.1, hz.2⟩, fun hz ↦ ⟨⟨hz.1, hx.2.trans hz.2⟩, hz.2⟩⟩
      rw [this]
      exact h x hx.1.1 fun e ↦ hx' ⟨e, hx.2⟩) rfl
    have h₃ := (isLimitAt_iff_of_rlp hab h₂ (a := y) fun _ e ↦ e.2.le).1 (h y hyT hyS)
    have h₄ := h₃.rlp_restrictCones_insert (fun e : y ∈ T' ↦ e.2 rfl)
    have h₅ := (monomorphisms SSet.{u}).rlp.comp_mem _ _ h₄ h₁
    rw [restrictCones_comp] at h₅
    revert h₅
    generalize_proofs a
    revert a
    rw [hT]
    exact fun _ h ↦ h

/-- Under the hypotheses of `rlp_restrictCones`, the limits over the two subsets agree. -/
theorem isLimitAt_iff_of_subset {S T : Set P} (hS : S ⊆ T) (hfin : (T \ S).Finite)
    (h : ∀ y ∈ T, y ∉ S → IsLimitAt F y (above S y)) (ha : a ∈ lowerBounds T) :
    IsLimitAt F a S ↔ IsLimitAt F a T :=
  isLimitAt_iff_of_rlp hS (rlp_restrictCones hS hfin h) ha

end

end CategoryTheory.nerve
