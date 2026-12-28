/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Poset
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup
public import TauCeti.CategoryTheory.Cartesianization.Shape
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Basic

/-!
# Exact diagrams on the lattice of upper sets

A diagram on the nerve of a lattice is exact if it sends the square formed by `u ⊓ v`, `u`, `v` and
`u ⊔ v` to a pullback square, for all `u` and `v`. Let `S` be a finite partially ordered set with a
greatest element. We show that a diagram on the lattice of nonempty upper sets of `S`, ordered by
reverse inclusion, is exact if and only if its value at every upper set is the limit of its values
at the principal upper sets contained in it.

Suppose moreover that `S` is a product of two finite linear orders. A diagram on `S` whose maps in
the first direction have pullbacks extends to an exact diagram, and the exact diagrams which extend
it form a contractible Kan complex.

## Main declarations

* `CategoryTheory.nerve.IsExact`: exact diagrams on a lattice.
* `CategoryTheory.nerve.isExact_iff_forall_isExtendedAt`: exact diagrams on the lattice of upper
  sets are extended by limits from the principal upper sets.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite MorphismProperty MonoidalCategory MonoidalClosed
  CategoryTheory.Cartesianization

namespace CategoryTheory.nerve

variable {C : SSet.{u}}

/-- The restriction of a diagram on a subset to the elements above a given one. -/
abbrev restrictIci {Q : Type u} [PartialOrder Q] {G : Set Q} (f : nerve G ⟶ C) (x : Q) :
    nerve (G ∩ Set.Ici x : Set Q) ⟶ C :=
  setMap Set.inter_subset_left ≫ f

/-- A map restricted along an inclusion of subsets has the same values on edges. -/
private lemma setMap_comp_app_leEdge {Q : Type u} [PartialOrder Q] {A B : Set Q} (h : A ⊆ B)
    (f : nerve B ⟶ C) {x y : A} (e : x ≤ y) : (setMap h ≫ f).app _ (leEdge e).edge =
      f.app _ (leEdge (show Set.inclusion h x ≤ Set.inclusion h y from e)).edge := by
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, setMap_app_leEdge]

section Lattice

variable {L : Type u} [Lattice L]

/-- A diagram on a lattice is exact if it sends the squares formed by two elements, their meet and
their join to pullback squares. -/
def IsExact (F : nerve L ⟶ C) : Prop :=
  ∀ u v : L, IsPullbackSquare
    (square (inf_le_left : u ⊓ v ≤ u) (inf_le_right : u ⊓ v ≤ v) le_sup_left le_sup_right ≫ F)

/-- The image of a square in the nerve of a preorder under a monotone map. -/
lemma square_comp_nerveMap {A B : Type u} [Preorder A] [Preorder B] {f : A → B} (hf : Monotone f)
    {a b c d : A} (hda : d ≤ a) (hdb : d ≤ b) (hac : a ≤ c) (hbc : b ≤ c) :
    square hda hdb hac hbc ≫ nerveMap hf.functor =
      square (hf hda) (hf hdb) (hf hac) (hf hbc) := by
  have h (i j : Fin 2) : nerveEquiv (square.vertex (square hda hdb hac hbc ≫
      nerveMap hf.functor) i j) = f (![![d, b], ![a, c]] i j) := by
    rw [square.vertex_comp]
    exact congrArg f (nerveEquiv_vertex_square ..)
  exact eq_square _ _ _ _ (h 0 0) (h 1 0) (h 0 1) (h 1 1)

/-- The restriction of an exact diagram along a morphism of lattices is exact. -/
lemma IsExact.nerveMap_comp {L' : Type u} [Lattice L'] {F : nerve L' ⟶ C} (hF : IsExact F)
    {f : L → L'} (hf : Monotone f) (hinf : ∀ u v, f (u ⊓ v) = f u ⊓ f v)
    (hsup : ∀ u v, f (u ⊔ v) = f u ⊔ f v) : IsExact (nerveMap hf.functor ≫ F) := fun u v ↦ by
  have key : ∀ (d c : L') (_ : d = f u ⊓ f v) (_ : c = f u ⊔ f v) (hda : d ≤ f u) (hdb : d ≤ f v)
      (hac : f u ≤ c) (hbc : f v ≤ c), IsPullbackSquare (square hda hdb hac hbc ≫ F) := by
    rintro _ _ rfl rfl _ _ _ _
    exact hF _ _
  rw [← Category.assoc, square_comp_nerveMap]
  exact key _ _ (hinf u v) (hsup u v) _ _ _ _

variable [Quasicategory C]

/-- Let `T` contain `u`, `v` and `u ⊔ v` and consist of elements above `u` or above `v`. A diagram
on `T` has a limit if the cospan of its values at these three elements has a pullback. -/
private lemma exists_isLimit_of_sup {T : Set L} (p : nerve T ⟶ C) {u v : L}
    (hu : u ∈ T) (hv : v ∈ T) (huv : u ⊔ v ∈ T) (hT : ∀ w ∈ T, u ≤ w ∨ v ≤ w) (h₁ : ¬ u ≤ v)
    (h₂ : ¬ v ≤ u)
    (hp : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ q) =
      p.app _ (leEdge (show (⟨v, hv⟩ : T) ≤ ⟨u ⊔ v, huv⟩ from le_sup_right)).edge →
        ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ) :
    ∃ c, slice.IsLimit p c := by
  have ha := leftAnodyneExtensions_cospan_sup hu hv huv hT h₁ h₂
  let j := cospan (a := (⟨u, hu⟩ : T)) (b := ⟨v, hv⟩) (c := ⟨u ⊔ v, huv⟩) le_sup_left le_sup_right
  obtain ⟨σ, hσ, hσ'⟩ := hp (j ≫ p) (by
    rw [ι₁₂_cospan_assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply])
  have hrlp := slice.rlp_map_of_leftAnodyneExtensions p ha
  obtain ⟨c, hc⟩ : ∃ c, slice.IsLimit (j ≫ p) c := by
    rw [← hσ]
    exact ⟨_, (isPullbackSquare_iff σ).1 hσ'⟩
  obtain ⟨c', rfl⟩ := app_surjective_of_rlp_monomorphisms hrlp _ c
  exact ⟨c', (slice.isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hrlp c').1
    ((slice.isLimit_iff _).1 hc))⟩

/-- **Limits over the generators above a meet.** Let `G` contain `v` and `u ⊔ v`, and suppose that
its elements above `u ⊓ v` are above `u` or above `v`. If a diagram on `G` has a limit over the
elements above `u`, and the edge from `v` to `u ⊔ v` has pullbacks, then the diagram has a limit
over the elements above `u ⊓ v`. -/
lemma exists_isLimit_restrictIci_inf {G : Set L} (f : nerve G ⟶ C) {u v : L}
    (hG : ∀ g ∈ G, u ⊓ v ≤ g → u ≤ g ∨ v ≤ g) (hv : v ∈ G) (huv : u ⊔ v ∈ G) (h₁ : ¬ u ≤ v)
    (h₂ : ¬ v ≤ u)
    (hp : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ q) =
      f.app _ (leEdge (show (⟨v, hv⟩ : G) ≤ ⟨u ⊔ v, huv⟩ from le_sup_right)).edge →
        ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ)
    (hu : u ∉ G → ∃ c, slice.IsLimit (restrictIci f u) c) :
    ∃ c, slice.IsLimit (restrictIci f (u ⊓ v)) c := by
  let S : Set L := G ∩ Set.Ici (u ⊓ v)
  have hvS : v ∈ S := ⟨hv, inf_le_right⟩
  have huvS : u ⊔ v ∈ S := ⟨huv, inf_le_left.trans le_sup_left⟩
  have hS : ∀ w ∈ S, u ≤ w ∨ v ≤ w := fun w hw ↦ hG w hw.1 hw.2
  by_cases huG : u ∈ G
  · exact exists_isLimit_of_sup _ (T := S) ⟨huG, inf_le_left⟩ hvS huvS hS h₁ h₂
      fun q hq ↦ hp q (hq.trans (setMap_comp_app_leEdge _ f _))
  have huS : u ∉ S := fun h ↦ huG h.1
  have he : above S u = G ∩ Set.Ici u := Set.ext fun w ↦ ⟨fun h ↦ ⟨h.1.1, h.2.le⟩, fun h ↦
    ⟨⟨h.1, inf_le_left.trans h.2⟩, lt_of_le_of_ne h.2 fun e ↦ huG (e ▸ h.1)⟩⟩
  have : ∀ (A : Set L) (_ : A = G ∩ Set.Ici u) (hA : A ⊆ G),
      ∃ c, slice.IsLimit (setMap hA ≫ f) c := by
    rintro _ rfl _
    exact hu huG
  obtain ⟨c, hc⟩ := this _ he ((above_subset S u).trans Set.inter_subset_left)
  obtain ⟨p, hp', hrlp⟩ := exists_extension_insert_of_isLimit huS (restrictIci f (u ⊓ v)) hc
  obtain ⟨d, hd⟩ := exists_isLimit_of_sup p (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hvS)
    (Set.mem_insert_of_mem _ huvS) (by
      rintro w (rfl | hw)
      exacts [.inl le_rfl, hS w hw]) h₁ h₂ fun q hq ↦ hp q (hq.trans (by
        have h := setMap_comp_app_leEdge (Set.subset_insert u S) p
          (show (⟨v, hvS⟩ : S) ≤ ⟨u ⊔ v, huvS⟩ from le_sup_right)
        rw [hp', setMap_comp_app_leEdge] at h
        exact h.symm))
  exact ⟨_, (slice.isLimit_iff _).2 ((isTerminalVertex_iff_of_rlp_monomorphisms hrlp d).2
    ((slice.isLimit_iff _).1 hd))⟩

end Lattice

/-- At an element of a subset every diagram is extended from the subset. -/
lemma isExtendedAt_of_mem [Quasicategory C] {Q : Type u} [PartialOrder Q] (F : nerve Q ⟶ C)
    {G : Set Q} {x : Q} (hx : x ∈ G) : IsExtendedAt F G x :=
  (isLimit_pointwiseCone_iff G F x).1 (isLimit_pointwiseCone_fullEnhancedSubcategory_ι F hx)

section Shape

variable (S : Type) [PartialOrder S] [OrderTop S]

/-- The principal upper sets. -/
def principals : Set (ULift.{u} (Shape S)) := Set.range fun x ↦ ⟨Shape.principal S x⟩

variable {S}

lemma le_or_le_of_mem_principals {U V W : ULift.{u} (Shape S)} (hW : W ∈ principals S)
    (h : U ⊓ V ≤ W) : U ≤ W ∨ V ≤ W := by
  obtain ⟨x, rfl⟩ := hW
  have h : x ∈ (U.down ⊓ V.down).val := Shape.le_principal_iff.1 h
  exact h.imp Shape.le_principal_iff.2 Shape.le_principal_iff.2

/-- A diagram on the lattice of nonempty upper sets is exact if and only if its value at every
upper set is the limit of the values at the principal upper sets contained in it. -/
theorem isExact_iff_forall_isExtendedAt [Quasicategory C] [Finite S]
    (F : nerve (ULift.{u} (Shape S)) ⟶ C) :
    IsExact F ↔ ∀ U, IsExtendedAt F (principals S) U := by
  refine ⟨fun h ⟨U⟩ ↦ ?_, fun h U V ↦ ?_⟩
  · have step (U V : ULift.{u} (Shape S)) (hU : IsExtendedAt F (principals S) U)
        (hV : IsExtendedAt F (principals S) V) (hUV : IsExtendedAt F (principals S) (U ⊔ V)) :
        IsExtendedAt F (principals S) (U ⊓ V) :=
      (isExtendedAt_inf_iff (fun g hg ↦ le_or_le_of_mem_principals hg) hU hV hUV).2 (h U V)
    exact Shape.induction (M := fun U ↦ IsExtendedAt F (principals S) ⟨U⟩)
      (fun x ↦ isExtendedAt_of_mem F ⟨x, rfl⟩) (fun U V ↦ step ⟨U⟩ ⟨V⟩) U
  · exact (isExtendedAt_inf_iff (fun g hg ↦ le_or_le_of_mem_principals hg)
      (h U) (h V) (h _)).1 (h _)

/-- Split off the principal upper set of the smallest element in the first column which meets a
nonempty upper set of a product of two linear orders. -/
private lemma exists_decomposition {P R : Type} [LinearOrder P] [OrderTop P] [Finite P]
    [LinearOrder R] [OrderTop R] [Finite R] (U : Shape (P × R))
    (hU : ∀ x, U ≠ Shape.principal _ x) : ∃ (V : Shape (P × R)) (x y : P × R),
      x ≤ y ∧ x.2 = y.2 ∧ V ⊓ Shape.principal _ x = U ∧ V ⊔ Shape.principal _ x =
        Shape.principal _ y ∧ ¬ V ≤ Shape.principal _ x ∧ ¬ Shape.principal _ x ≤ V := by
  obtain ⟨a, ⟨b', hb'⟩, ha⟩ := exists_minimal_of_wellFoundedLT (fun a ↦ ∃ b, (a, b) ∈ U.val)
    ⟨⊤, ⊤, Shape.top_mem U⟩
  obtain ⟨b, hb, hbm⟩ := exists_minimal_of_wellFoundedLT (fun b ↦ (a, b) ∈ U.val) ⟨b', hb'⟩
  have ha' {t : P × R} (ht : t ∈ U.val) : a ≤ t.1 :=
    (le_total a t.1).elim id fun h ↦ ha ⟨t.2, ht⟩ h
  have hb' {r : R} (hr : (a, r) ∈ U.val) : b ≤ r := (le_total b r).elim id fun h ↦ hbm hr h
  have hUx {t : P × R} (ht : t ∈ U.val) (h : t.1 = a) : (a, b) ≤ t :=
    ⟨h.ge, hb' (h ▸ ht)⟩
  have hat : a ≠ ⊤ := by
    rintro rfl
    exact hU (⊤, b) (le_antisymm (Shape.le_principal_iff.2 hb) fun t ht ↦
      hUx ht (top_le_iff.1 (ha' ht)))
  obtain ⟨a', haa'⟩ := exists_covBy_of_wellFoundedLT (mt isMax_iff_eq_top.1 hat)
  let V : Shape (P × R) := ⟨⟨{t | t ∈ U.val ∧ a < t.1},
    fun s t hst hs ↦ ⟨U.val.upper hst hs.1, hs.2.trans_le hst.1⟩⟩,
    UpperSet.le_Ici.2 ⟨Shape.top_mem U, lt_top_iff_ne_top.2 hat⟩⟩
  have hV {t : P × R} : t ∈ V.val ↔ t ∈ U.val ∧ a < t.1 := Iff.rfl
  have hx {t x : P × R} : t ∈ (Shape.principal _ x).val ↔ x ≤ t := Iff.rfl
  refine ⟨V, (a, b), (a', b), ⟨haa'.le, le_rfl⟩, rfl, ?_, ?_, ?_, ?_⟩
  · refine Subtype.ext (SetLike.ext fun t ↦ ⟨?_, fun ht ↦ ?_⟩)
    · rintro (h | h)
      exacts [(hV.1 h).1, U.val.upper h hb]
    · by_cases h : t.1 = a
      · exact Or.inr (hUx ht h)
      · exact Or.inl (hV.2 ⟨ht, lt_of_le_of_ne (ha' ht) (Ne.symm h)⟩)
  · refine Subtype.ext (SetLike.ext fun t ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    · exact ⟨haa'.ge_of_gt (hV.1 h.1).2, (hx.1 h.2).2⟩
    · have h' : (a, b) ≤ t := ⟨haa'.le.trans h.1, h.2⟩
      exact ⟨hV.2 ⟨U.val.upper h' hb, haa'.lt.trans_le h.1⟩, h'⟩
  · exact fun h ↦ lt_irrefl _ (hV.1 (Shape.le_principal_iff.1 h)).2
  · intro h
    refine hU (a, b) (le_antisymm (Shape.le_principal_iff.2 hb) fun t ht ↦ ?_)
    by_cases hta : t.1 = a
    · exact hUx ht hta
    · exact h (hV.2 ⟨ht, lt_of_le_of_ne (ha' ht) (Ne.symm hta)⟩)

variable {P R : Type} [LinearOrder P] [OrderTop P] [Finite P] [LinearOrder R] [OrderTop R]
  [Finite R]

/-- **Limits over upper sets by pullbacks.** Consider a diagram on the principal upper sets of a
product of two finite linear orders, whose maps in the first direction have pullbacks. Its values
at the principal upper sets contained in a given upper set have a limit. -/
theorem exists_isLimit_restrictIci_of_exists_isPullbackSquare [Quasicategory C]
    (f : nerve (principals.{u} (P × R)) ⟶ C)
    (hf : ∀ (x y : P × R) (h : x ≤ y), x.2 = y.2 → ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C,
      SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ q) = f.app _
        (leEdge (show (⟨⟨Shape.principal _ x⟩, x, rfl⟩ : principals.{u} (P × R)) ≤
          ⟨⟨Shape.principal _ y⟩, y, rfl⟩ from (Shape.principal _).monotone h)).edge →
        ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ)
    (U : ULift.{u} (Shape (P × R))) (hU : U ∉ principals (P × R)) :
    ∃ c, slice.IsLimit (restrictIci f U) c := by
  have hf' : ∀ (a b : principals.{u} (P × R)) (h : a ≤ b) (x y : P × R), x ≤ y → x.2 = y.2 →
      a.val.down = Shape.principal _ x → b.val.down = Shape.principal _ y →
      ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, SSet.yonedaEquiv (horn₂₂.ι₁₂ ≫ q) = f.app _ (leEdge h).edge →
        ∃ σ : Δ[1] ⊗ Δ[1] ⟶ C, square.cospan σ = q ∧ IsPullbackSquare σ := by
    rintro ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _⟩ _ x y hxy h rfl rfl
    exact hf x y hxy h
  obtain ⟨U⟩ := U
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    obtain ⟨V, x, y, hxy, hxy', hU', hy, h₁, h₂⟩ :=
      exists_decomposition U fun x hx ↦ hU ⟨x, congrArg ULift.up hx.symm⟩
    subst hU'
    have hy' : (⟨V⟩ ⊔ ⟨Shape.principal _ x⟩ : ULift.{u} (Shape (P × R))) ∈ principals (P × R) :=
      ⟨y, congrArg ULift.up hy.symm⟩
    exact exists_isLimit_restrictIci_inf (u := ⟨V⟩) (v := ⟨Shape.principal _ x⟩) f
      (fun g hg ↦ le_or_le_of_mem_principals hg) ⟨x, rfl⟩ hy' h₁ h₂
      (hf' _ _ _ x y hxy hxy' rfl hy) fun hV ↦
        ih V (lt_of_le_of_ne inf_le_left fun h ↦ h₁ (inf_eq_left.1 h)) hV

end Shape

end CategoryTheory.nerve
