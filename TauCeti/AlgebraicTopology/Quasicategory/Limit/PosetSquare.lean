/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.PosetLimit
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Square
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ConeExtension
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Pullback squares and right Kan extensions on a lattice

Let `F` be a diagram on the nerve of a finite lattice and let `G` be a set of elements which are
prime with respect to meets. We say that `F` is extended from `G` at an element `x` if its value
at `x` is the limit of its values at the elements of `G` above `x`. If `F` is extended from `G` at
`u`, `v` and `u ⊔ v`, then it is so at `u ⊓ v` if and only if `F` sends the square formed by these
four elements to a pullback square.

## Main declarations

* `CategoryTheory.nerve.isPullbackSquare_square_iff`: the limit over a set retracting onto a cospan
  is a pullback.
* `CategoryTheory.nerve.IsExtendedAt`: the value at an element is the limit over the generators.
* `CategoryTheory.nerve.isExtendedAt_inf_iff`: the criterion for a meet.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Lemma 5.18.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty MonoidalCategory
  CartesianMonoidalCategory

/-- The cospan of the image of a square. -/
lemma SSet.square.cospan_comp {C D : SSet.{u}} (σ : Δ[1] ⊗ Δ[1] ⟶ D) (φ : D ⟶ C) :
    cospan (σ ≫ φ) = cospan σ ≫ φ := by
  rw [cospan_def, cospan_def, Category.assoc, Category.assoc]

namespace CategoryTheory.nerve

variable {C : SSet.{u}}

section

variable {P : Type u} [Preorder P] {a b c d : P} (hda : d ≤ a) (hdb : d ≤ b) (hac : a ≤ c)
  (hbc : b ≤ c)

@[simp]
lemma cospan_square : square.cospan (square hda hdb hac hbc) = cospan hac hbc := by
  refine horn₂₂.isPushout.hom_ext ?_ ?_
  · refine (square.ι_one_comp_cospan _).trans (SSet.yonedaEquiv.injective ?_)
    rw [ι₀₂_cospan, Equiv.apply_symm_apply, ← edgeSnd_square_one hda hdb hac hbc,
      square.edgeSnd_edge]
  · refine (square.ι_zero_comp_cospan _).trans (SSet.yonedaEquiv.injective ?_)
    rw [ι₁₂_cospan, Equiv.apply_symm_apply, ← edgeFst_square_one hda hdb hac hbc,
      square.edgeFst_edge]

lemma inl_coneIso_square : join.inl Δ[0] (Λ[2, 2] : SSet.{u}) ≫ square.coneIso.hom ≫
    square hda hdb hac hbc = const (vert d) := by
  rw [square.inl_comp_coneIso_hom_assoc]
  apply SSet.yonedaEquiv.injective
  refine nerveEquiv.injective ((congrArg nerveEquiv
    (square.vertex_def (square hda hdb hac hbc) 0 0)).symm.trans ?_)
  rw [nerveEquiv_vertex_square, SSet.yonedaEquiv_const]
  rfl

variable [Quasicategory C] (F : nerve P ⟶ C)

/-- A square two of whose opposite sides are identities is a pullback square. -/
lemma isPullbackSquare_square_self {a b : P} (h : a ≤ b) :
    IsPullbackSquare (square le_rfl h h le_rfl ≫ F) := by
  have e : square le_rfl h h le_rfl = snd _ _ ≫ SSet.yonedaEquiv.symm (leEdge h).edge := by
    have hv (i j : Fin 2) : square.vertex (snd _ _ ≫ SSet.yonedaEquiv.symm (leEdge h).edge) i j =
        (nerve P).δ j.rev (leEdge h).edge := by
      rw [square.vertex_def, lift_snd_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
        Equiv.apply_symm_apply]
    refine (eq_square _ _ _ _ ?_ ?_ ?_ ?_).symm <;> rw [hv]
    exacts [congrArg nerveEquiv (leEdge h).src_eq, congrArg nerveEquiv (leEdge h).src_eq,
      congrArg nerveEquiv (leEdge h).tgt_eq, congrArg nerveEquiv (leEdge h).tgt_eq]
  rw [e, Category.assoc]
  exact square.isPullbackSquare_snd_comp _

omit [Quasicategory C] in
/-- The image of a square is a pullback square if and only if that of the transposed one is. -/
lemma isPullbackSquare_square_comm :
    IsPullbackSquare (square hda hdb hac hbc ≫ F) ↔
      IsPullbackSquare (square hdb hda hbc hac ≫ F) := by
  rw [← braiding_square hda hdb hac hbc, Category.assoc]
  exact (square.isPullbackSquare_flip_iff _).symm

end

/-- Let `u` and `v` be incomparable elements of a set `T`, which contains `u ⊔ v` and all of whose
elements are above `u` or above `v`. The cospan `u ⟶ u ⊔ v ⟵ v` is left anodyne in the nerve of
`T`. -/
lemma leftAnodyneExtensions_cospan_sup {L : Type u} [SemilatticeSup L] {T : Set L} {u v : L}
    (hu : u ∈ T) (hv : v ∈ T) (huv : u ⊔ v ∈ T) (hT : ∀ w ∈ T, u ≤ w ∨ v ≤ w) (h₁ : ¬ u ≤ v)
    (h₂ : ¬ v ≤ u) : leftAnodyneExtensions
      (cospan (a := (⟨u, hu⟩ : T)) (b := ⟨v, hv⟩) (c := ⟨u ⊔ v, huv⟩)
        le_sup_left le_sup_right) := by
  classical
  let χ : T →o Fin 3 := ⟨fun w ↦ if u ⊔ v ≤ w.val then 2 else if u ≤ w.val then 0 else 1, by
    intro w w' h
    have h : w.val ≤ w'.val := h
    dsimp only
    split_ifs with a a' b b' c c' d'
    all_goals first
      | exact le_rfl
      | exact Fin.zero_le _
      | exact Fin.le_last _
      | exact (a' (a.trans h)).elim
      | exact (d' (sup_le ‹_› (((hT w w.property).resolve_left b').trans h))).elim⟩
  have hχ (w : T) : χ w = if u ⊔ v ≤ w.val then 2 else if u ≤ w.val then 0 else 1 := rfl
  have h2 (w : T) : χ w = 2 ↔ u ⊔ v ≤ w.val := by
    rw [hχ]; split_ifs with a b
    exacts [iff_of_true rfl a, iff_of_false (by decide) a, iff_of_false (by decide) a]
  have h0 (w : T) : χ w = 0 ↔ u ≤ w.val ∧ ¬ v ≤ w.val := by
    rw [hχ]; split_ifs with a b
    · exact iff_of_false (by decide) fun h ↦ h.2 (le_sup_right.trans a)
    · exact iff_of_true rfl ⟨b, fun h ↦ a (sup_le b h)⟩
    · exact iff_of_false (by decide) fun h ↦ b h.1
  have h1 (w : T) : χ w = 1 ↔ ¬ u ≤ w.val := by
    rw [hχ]; split_ifs with a b
    · exact iff_of_false (by decide) fun h ↦ h (le_sup_left.trans a)
    · exact iff_of_false (by decide) fun h ↦ h b
    · exact iff_of_true rfl b
  exact leftAnodyneExtensions_cospan _ _ χ ((h0 _).2 ⟨le_rfl, h₂⟩) ((h1 _).2 h₁)
    ((h2 _).2 le_rfl) (fun w hw ↦ ((h0 w).1 hw).1)
    (fun w hw ↦ (hT w w.property).resolve_left ((h1 w).1 hw)) (fun w hw ↦ (h2 w).1 hw)
    fun w w' hw hw' h ↦ (h1 w').1 hw' (((h0 w).1 hw).1.trans h)

variable [Quasicategory C] {P : Type u} [PartialOrder P] {F : nerve P ⟶ C}

/-- **Limits over a poset with a cospan as a deformation retract.** If the inclusion of a cospan
`a ⟶ c ⟵ b` in a subset `S` is left anodyne, a diagram has its limit over `S` at `d` if and only
if it sends the square with vertices `d`, `a`, `b` and `c` to a pullback square. -/
theorem isPullbackSquare_square_iff {S : Set P} {a b c : S} {d : P} (hd : d ∈ lowerBounds S)
    (hac : a ≤ c) (hbc : b ≤ c) (h : leftAnodyneExtensions (cospan hac hbc)) :
    IsPullbackSquare (square (hd a.property) (hd b.property) hac hbc ≫ F) ↔ IsLimitAt F d S := by
  let j : (Λ[2, 2] : SSet.{u}) ⟶ nerve S := cospan hac hbc
  have hj : j ≫ incl S = cospan (P := P) hac hbc := horn₂₂.isPushout.hom_ext
    (by simp only [j, ι₀₂_cospan_assoc, ι₀₂_cospan, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (edge_eq_of_eq ((leEdge hac).map (incl S)) _ rfl rfl))
    (by simp only [j, ι₁₂_cospan_assoc, ι₁₂_cospan, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (edge_eq_of_eq ((leEdge hbc).map (incl S)) _ rfl rfl))
  have hq : square.cospan (square (hd a.property) (hd b.property) hac hbc ≫ F) =
      j ≫ incl S ≫ F := by
    rw [square.cospan_comp, cospan_square, reassoc_of% hj]
  have hcone : square.coneIso.hom ≫ square (hd a.property) (hd b.property) hac hbc =
      join.map (𝟙 _) j ≫ coneMap hd := by
    refine join_hom_ext_of_preorder ?_ ?_
    · rw [inl_coneIso_square, join.inl_map_assoc, inl_coneMap, Category.id_comp]
    · rw [← square.cospan_def, cospan_square, join.inr_map_assoc, inr_coneMap, hj]
  have hrlp := slice.rlp_map_of_leftAnodyneExtensions (incl S ≫ F) h
  have ht := isTerminalVertex_iff_of_rlp_monomorphisms hrlp (coneAt F hd)
  rw [isPullbackSquare_iff_isLimit hq]
  refine Iff.trans (slice.isLimit_iff_of_val_eq (q := j ≫ incl S ≫ F)
    (d := (slice.map j (𝟙 C) (by simp)).app _ (coneAt F hd)) ?_) ?_
  · refine (congrArg Subtype.val (Equiv.apply_symm_apply _ _)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (hcone =≫ F)).trans ?_
    rw [slice.objEquiv_map_app_coe, objEquiv_coneAt, Category.comp_id, Category.assoc]
  · rw [slice.isLimit_iff, ht, ← slice.isLimit_iff]
    exact ⟨fun h ↦ ⟨hd, h⟩, fun h ↦ h.isLimit hd⟩

section Lattice

variable (F) (G : Set P)

/-- A diagram is extended from a set of elements at a given one if its value there is the limit
of the values at the elements of the set above the given one. -/
def IsExtendedAt (x : P) : Prop := IsLimitAt F x (G ∩ Set.Ici x)

variable {F G}

lemma mem_lowerBounds_inter_Ici (x : P) : x ∈ lowerBounds (G ∩ Set.Ici x) := fun _ h ↦ h.2

variable {L : Type u} [Lattice L] [Finite L] {F : nerve L ⟶ C} {G : Set L}

/-- **Limits at a meet.** Let `G` be a set of elements of a finite lattice and let `u`, `v` be
elements such that every element of `G` above `u ⊓ v` is above `u` or above `v`. If a diagram is
extended from `G` at `u`, `v` and `u ⊔ v`, then it is extended at `u ⊓ v` exactly when it sends
the square formed by these elements to a pullback square. -/
theorem isExtendedAt_inf_iff {u v : L} (hG : ∀ g ∈ G, u ⊓ v ≤ g → u ≤ g ∨ v ≤ g)
    (hu : IsExtendedAt F G u) (hv : IsExtendedAt F G v) (huv : IsExtendedAt F G (u ⊔ v)) :
    IsExtendedAt F G (u ⊓ v) ↔ IsPullbackSquare
      (square (inf_le_left : u ⊓ v ≤ u) (inf_le_right : u ⊓ v ≤ v) le_sup_left le_sup_right
        ≫ F) := by
  by_cases h₁ : u ≤ v
  · have := isPullbackSquare_square_self F h₁
    have e : ∀ {d c : L} (_ : d = u) (_ : c = v) (hda : d ≤ u) (hdb : d ≤ v) (hac : u ≤ c)
        (hbc : v ≤ c), IsExtendedAt F G d ↔ IsPullbackSquare (square hda hdb hac hbc ≫ F) := by
      rintro _ _ rfl rfl _ _ _ _
      exact iff_of_true hu this
    exact e (inf_eq_left.2 h₁) (sup_eq_right.2 h₁) _ _ _ _
  by_cases h₂ : v ≤ u
  · have := (isPullbackSquare_square_comm _ _ _ _ F).1 (isPullbackSquare_square_self F h₂)
    have e : ∀ {d c : L} (_ : d = v) (_ : c = u) (hda : d ≤ u) (hdb : d ≤ v) (hac : u ≤ c)
        (hbc : v ≤ c), IsExtendedAt F G d ↔ IsPullbackSquare (square hda hdb hac hbc ≫ F) := by
      rintro _ _ rfl rfl _ _ _ _
      exact iff_of_true hv this
    exact e (inf_eq_right.2 h₂) (sup_eq_left.2 h₂) _ _ _ _
  let S : Set L := G ∩ Set.Ici (u ⊓ v)
  let T : Set L := S ∪ {u, v, u ⊔ v}
  have hT : ∀ w ∈ T, u ≤ w ∨ v ≤ w := by
    rintro w (hw | rfl | rfl | rfl)
    exacts [hG w hw.1 hw.2, .inl le_rfl, .inr le_rfl, .inl le_sup_left]
  have hd : u ⊓ v ∈ lowerBounds T := fun w hw ↦
    (hT w hw).elim inf_le_left.trans inf_le_right.trans
  have hS : S ⊆ T := Set.subset_union_left
  have habove : ∀ x, u ⊓ v ≤ x → x ∉ S → above S x = G ∩ Set.Ici x := fun x hx hxS ↦
    Set.ext fun z ↦ ⟨fun hz ↦ ⟨hz.1.1, hz.2.le⟩, fun hz ↦ ⟨⟨hz.1, hx.trans hz.2⟩,
      lt_of_le_of_ne hz.2 fun e ↦ hxS ⟨e ▸ hz.1, hx⟩⟩⟩
  have h₃ := isLimitAt_iff_of_subset (F := F) hS (Set.toFinite _) (fun y hy hyS ↦ by
    rw [habove y (hd hy) hyS]
    rcases hy with hy | rfl | rfl | rfl
    exacts [(hyS hy).elim, hu, hv, huv]) hd
  refine h₃.trans ?_
  exact (isPullbackSquare_square_iff (S := T) (a := ⟨u, .inr (.inl rfl)⟩)
    (b := ⟨v, .inr (.inr (.inl rfl))⟩) (c := ⟨u ⊔ v, .inr (.inr (.inr rfl))⟩) hd le_sup_left
    le_sup_right (leftAnodyneExtensions_cospan_sup _ _ _ hT h₁ h₂)).symm

end Lattice

end CategoryTheory.nerve
