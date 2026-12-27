/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.ExactDiagram
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.SquareComparison
public import TauCeti.CategoryTheory.Cartesianization.Relation

/-!
# The maps of an exact diagram which belong to a class

A class `E` of edges of a quasicategory and a diagram on the lattice of upper sets of a partially
ordered set determine a relation on the lattice: two comparable upper sets are related if the
diagram sends the inclusion to a member of `E`. If `E` contains the equivalences and is closed under
composition and base change, then for an exact diagram this relation is reflexive, transitive and
stable under base change. Hence it holds as soon as it holds between the principal upper set of
every omitted point and its strict part.

## Main declarations

* `CategoryTheory.nerve.edgeRel`: the relation.
* `CategoryTheory.nerve.IsExact.edgeRel_of_generators`: reduction to the omitted points.
* `CategoryTheory.nerve.IsExact.hasComparisonIn_square_iff`: the comparison maps of the squares of
  an exact diagram.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory SSet Simplicial Opposite CategoryTheory.Cartesianization MonoidalCategory

namespace CategoryTheory.nerve

variable {C : SSet.{u}} {S : Type} [PartialOrder S] [OrderTop S]
  (F : nerve (ULift.{u} (Shape S)) ⟶ C) (E : Set (C _⦋1⦌))

/-- The relation on upper sets that a diagram sends the inclusion to a member of `E`. -/
def edgeRel (U V : Shape S) : Prop :=
  ∀ h : U ≤ V, F.app _ (leEdge (show (⟨U⟩ : ULift.{u} (Shape S)) ≤ ⟨V⟩ from h)).edge ∈ E

variable {F E}

lemma edgeRel_iff {U V : Shape S} (h : U ≤ V) : edgeRel F E U V ↔
    F.app _ (leEdge (show (⟨U⟩ : ULift.{u} (Shape S)) ≤ ⟨V⟩ from h)).edge ∈ E :=
  ⟨fun H ↦ H h, fun H _ ↦ H⟩

lemma edgeRel_inter {E' : Set (C _⦋1⦌)} {U V : Shape S} :
    edgeRel F (E ∩ E') U V ↔ edgeRel F E U V ∧ edgeRel F E' U V :=
  ⟨fun h ↦ ⟨fun e ↦ (h e).1, fun e ↦ (h e).2⟩, fun h e ↦ ⟨h.1 e, h.2 e⟩⟩

lemma edgeRel_mono {E' : Set (C _⦋1⦌)} (hE : E ⊆ E') {U V : Shape S} (h : edgeRel F E U V) :
    edgeRel F E' U V :=
  fun e ↦ hE (h e)

lemma edgeRel_refl (hE : IsBaseChangeStable E) (U : Shape S) : edgeRel F E U U :=
  fun h ↦ hE.app_leEdge_mem_of_eq F h rfl

lemma edgeRel_trans (hE : IsBaseChangeStable E) {U V W : Shape S} (h : U ≤ V) (h' : V ≤ W)
    (H : edgeRel F E U V) (H' : edgeRel F E V W) : edgeRel F E U W :=
  fun _ ↦ hE.app_leEdge_mem_of_le F _ _ (H h) (H' h')

variable [Quasicategory C]

/-- For a geometric setup the relation has the usual cancellation property. -/
lemma isCancellative_edgeRel (hE : IsGeometricSetup C E) : IsCancellative (edgeRel F E) where
  refl := edgeRel_refl hE.isBaseChangeStable
  trans := edgeRel_trans hE.isBaseChangeStable
  cancel {U V W} h h' H H' _ := by
    obtain ⟨k⟩ := (nerve.nonempty_compStruct_iff
      (homOfLE (show (⟨U⟩ : ULift.{u} (Shape S)) ≤ ⟨V⟩ from h))
      (homOfLE (show (⟨V⟩ : ULift.{u} (Shape S)) ≤ ⟨W⟩ from h')) (homOfLE (h.trans h'))).2 rfl
    exact hE.mem_of_postcomp (k.map F) (H h') (H' (h.trans h'))

omit [Quasicategory C] in
/-- For an exact diagram the relation is stable under base change. -/
lemma IsExact.isStableUnderBaseChangeAgainst_edgeRel (hF : IsExact F) (hE : IsBaseChangeStable E)
    (T : Shape S → Shape S → Prop) : IsStableUnderBaseChangeAgainst (edgeRel F E) T := by
  intro U V hU _ _
  have h := hE.edgeSnd_mem_of_isPullbackSquare (hF ⟨U⟩ ⟨V⟩)
    (by rw [square.edgeSnd_comp_edge, edgeSnd_square_one]; exact hU le_sup_left)
  rwa [square.edgeSnd_comp_edge, edgeSnd_square_zero] at h

omit [Quasicategory C] in
/-- **Reduction to generators.** The relation holds between two upper sets if it holds between the
principal upper set of every omitted point and its strict part. -/
theorem IsExact.edgeRel_of_generators [Finite S] (hF : IsExact F) (hE : IsBaseChangeStable E)
    {U V : Shape S} (hUV : U ≤ V) (h : ∀ x, x ∈ U.val → x ∉ V.val → ∀ hx : x ≠ ⊤,
      edgeRel F E (Shape.principal S x) (Shape.strict x hx)) : edgeRel F E U V :=
  rel_of_generators (edgeRel_refl hE) (edgeRel_trans hE)
    (hF.isStableUnderBaseChangeAgainst_edgeRel hE _) hUV h

/-- In an exact diagram the comparison map of the square with vertices `T`, `U`, `V` and `U ⊔ V` is
the value at `T ≤ U ⊓ V`. -/
theorem IsExact.hasComparisonIn_square_iff (hF : IsExact F) (hE : IsBaseChangeStable E)
    {T U V W : Shape S} (hU : T ≤ U) (hV : T ≤ V) (hUW : U ≤ W) (hVW : V ≤ W) (hW : W = U ⊔ V) :
    HasComparisonIn E (square (show (⟨T⟩ : ULift.{u} (Shape S)) ≤ ⟨U⟩ from hU)
      (show (⟨T⟩ : ULift.{u} (Shape S)) ≤ ⟨V⟩ from hV)
      (show (⟨U⟩ : ULift.{u} (Shape S)) ≤ ⟨W⟩ from hUW)
      (show (⟨V⟩ : ULift.{u} (Shape S)) ≤ ⟨W⟩ from hVW) ≫ F) ↔ edgeRel F E T (U ⊓ V) := by
  subst hW
  rw [edgeRel_iff (le_inf hU hV)]
  exact nerve.hasComparisonIn_square_iff hE F (d := ⟨T⟩) (e := ⟨U⟩ ⊓ ⟨V⟩) (a := ⟨U⟩) (b := ⟨V⟩)
    (c := ⟨U⟩ ⊔ ⟨V⟩) (le_inf hU hV) inf_le_left inf_le_right le_sup_left le_sup_right
    (hF ⟨U⟩ ⟨V⟩)

section Principal

variable {f : nerve (ULift.{u} S) ⟶ C}
  (hf : nerveMap (show Monotone fun x : ULift.{u} S ↦
    (⟨Shape.principal S x.down⟩ : ULift.{u} (Shape S)) from
      fun _ _ h ↦ (Shape.principal S).monotone h).functor ≫ F = f)
include hf

omit [Quasicategory C] in
/-- Between principal upper sets the relation is determined by the diagram on the points. -/
lemma edgeRel_principal_iff {x y : S} (h : x ≤ y) :
    edgeRel F E (Shape.principal S x) (Shape.principal S y) ↔
      f.app _ (leEdge (show (⟨x⟩ : ULift.{u} S) ≤ ⟨y⟩ from h)).edge ∈ E := by
  subst hf
  refine (edgeRel_iff ((Shape.principal S).monotone h)).trans (iff_of_eq ?_)
  refine congrArg (fun e ↦ F.app _ e ∈ E) ?_
  exact edge_eq_of_eq _ ((leEdge (show (⟨x⟩ : ULift.{u} S) ≤ ⟨y⟩ from h)).map (nerveMap _)) rfl rfl

/-- The comparison map of a square of points whose upper vertices have join `w`. -/
lemma IsExact.hasComparisonIn_square_principal_iff (hF : IsExact F) (hE : IsBaseChangeStable E)
    {t x y w : S} (hx : t ≤ x) (hy : t ≤ y) (hxw : x ≤ w) (hyw : y ≤ w)
    (hw : ∀ z, x ≤ z → y ≤ z → w ≤ z) :
    HasComparisonIn E (square (show (⟨t⟩ : ULift.{u} S) ≤ ⟨x⟩ from hx)
      (show (⟨t⟩ : ULift.{u} S) ≤ ⟨y⟩ from hy) (show (⟨x⟩ : ULift.{u} S) ≤ ⟨w⟩ from hxw)
      (show (⟨y⟩ : ULift.{u} S) ≤ ⟨w⟩ from hyw) ≫ f) ↔
        edgeRel F E (Shape.principal S t) (Shape.principal S x ⊓ Shape.principal S y) := by
  subst hf
  rw [← hF.hasComparisonIn_square_iff hE ((Shape.principal S).monotone hx)
    ((Shape.principal S).monotone hy) ((Shape.principal S).monotone hxw)
    ((Shape.principal S).monotone hyw) (le_antisymm (fun z hz ↦ hw z hz.1 hz.2)
      (sup_le ((Shape.principal S).monotone hxw) ((Shape.principal S).monotone hyw))),
    ← Category.assoc, square_comp_nerveMap]

end Principal

end CategoryTheory.nerve
