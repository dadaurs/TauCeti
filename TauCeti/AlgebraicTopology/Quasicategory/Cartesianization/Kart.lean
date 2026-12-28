/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Cartesianization.Limits
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.FullImage
public import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Product
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.OrderComma
import TauCeti.AlgebraicTopology.Quasicategory.Product

/-!
# The space of cartesianizations

Let `P` be a poset with top and let `D` be a quasicategory of parameters. A cartesianization
of a diagram on `nerve P ⊗ D` is a right Kan extension along the product of the principal
upper set embedding with the identity of `D`. We use the strict simplicial fiber of
restriction, including all higher simplices. This fiber is empty or a contractible Kan
complex. If `P` is finite, pullbacks alone in the target ensure that the fiber is always
contractible, and even that the entire restriction map is a trivial fibration.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, Definition 5.21 and Remark 5.22.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Cartesianization MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed MorphismProperty Simplicial

namespace SSet

/-- A product of an order embedding with an identity has full image on nerves. -/
lemma range_nerveMap_whiskerRight_orderEmbedding {P Q : Type u} [Preorder P] [Preorder Q]
    (f : P ↪o Q) (D : SSet.{u}) :
    Subcomplex.range (nerveMap f.monotone.functor ▷ D) =
      (nerve Q ⊗ D : SSet).fullEnhancedSubcategory
        (fun v ↦ nerveEquiv v.1 ∈ Set.range f) := by
  ext ⟨⟨n⟩⟩ ⟨s, t⟩
  rw [mem_fullEnhancedSubcategory_obj_iff_forall_fin]
  change (∃ x : (nerve P ⊗ D : SSet) _⦋n⦌,
    ((nerveMap f.monotone.functor).app _ x.1, x.2) = (s, t)) ↔
      ∀ j, s.obj j ∈ Set.range f
  rw [← nerve.mem_range_nerveMap_app_iff]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1, congrArg Prod.fst h⟩, fun ⟨y, h⟩ ↦ ⟨(y, t), Prod.ext h rfl⟩⟩

namespace Cartesianization

variable (P : Type u) [PartialOrder P] [OrderTop P] (C D : SSet.{u})

/-- The map denoted by `ς` in Liu–Zheng. -/
def principal : nerve P ⟶ nerve (Shape P) :=
  nerveMap (Shape.principal P).monotone.functor

instance : Mono (principal P) :=
  nerve.mono_nerveMap_orderEmbedding (Shape.principal P)

instance : Mono (principal P ▷ D) where
  right_cancellation {X} g h e := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (principal P), Category.assoc, Category.assoc,
        ← whiskerRight_fst, ← Category.assoc, e, Category.assoc]
    · rw [← whiskerRight_snd (principal P) D, ← Category.assoc, e, Category.assoc]

/-- Restrict right Kan extensions to the original diagram shape. -/
noncomputable def restriction :
    (rightKanExtensions C (principal P ▷ D) : SSet) ⟶ (ihom (nerve P ⊗ D)).obj C :=
  (rightKanExtensions C (principal P ▷ D)).ι ≫ (pre (principal P ▷ D)).app C

variable {P C D}

/-- The simplicial set of cartesianizations of a diagram with parameters. -/
noncomputable def kart (F : nerve P ⊗ D ⟶ C) : SSet.{u} :=
  fiber (restriction P C D) ((ihomObj₀Equiv _ _).symm F)

variable [Quasicategory C] [Quasicategory D]

/-- Nonemptiness of the strict space is equivalent to existence of a right Kan extension
in the sense of a homotopy with the pointwise universal property. -/
theorem kart_nonempty_iff (F : nerve P ⊗ D ⟶ C) :
    (kart F).Nonempty ↔ ∃ (G : nerve (Shape P) ⊗ D ⟶ C)
      (α : Homotopy (principal P ▷ D ≫ G) F), IsRightKanExtension (principal P ▷ D) α := by
  unfold kart restriction
  exact rightKanExtensions.nonempty_fiber_ι_pre_iff_exists_isRightKanExtension
    (i := principal P ▷ D) (range_nerveMap_whiskerRight_orderEmbedding (Shape.principal P) D) F

/-- Any nonempty space of cartesianizations is a contractible Kan complex. -/
theorem kanComplex_and_isWeaklyContractible_of_nonempty {F : nerve P ⊗ D ⟶ C}
    (hF : (kart F).Nonempty) : KanComplex (kart F) ∧ IsWeaklyContractible (kart F) := by
  unfold kart restriction
  exact rightKanExtensions.kanComplex_and_isWeaklyContractible_fiber_ι_pre
    (i := principal P ▷ D) (range_nerveMap_whiskerRight_orderEmbedding (Shape.principal P) D)
    (mem_rightKanExtendable_iff.1
      (mem_rightKanExtendable_iff_exists_isRightKanExtension.2 ((kart_nonempty_iff F).1 hF)))

variable (hpull : ∀ q : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, slice.IsLimit q c) [Finite P]

include hpull in
/-- The comma shape at an upper set has a greatest element, so pullbacks give the needed
pointwise limit. -/
theorem exists_isLimit_comma (F : nerve P ⟶ C) (b : (nerve (Shape P)) _⦋0⦌) :
    ∃ c, slice.IsLimit (comma.π (principal P) b ≫ F) c := by
  let f := (Shape.principal P).toOrderHom
  let : OrderTop {x : P // nerveEquiv b ≤ f x} :=
    { top := ⟨⊤, Shape.le_principal_iff.2 (Shape.top_mem _)⟩
      le_top := fun _ ↦ le_top (a := (_ : P)) }
  let e := nerve.orderCommaIso f b
  let p := comma.π (nerveMap f.monotone.functor) b ≫ F
  change ∃ c, slice.IsLimit p c
  refine (slice.exists_isLimit_iff_of_isIso (p := p) (q := e.hom ≫ p) e.hom
    (𝟙 C) (by rw [Category.comp_id])).1 ?_
  exact slice.exists_isLimit_nerve_of_orderTop hpull _

include hpull in
/-- Comma limits for the product embedding reduce to the unparameterized comma limits at
the identity of the parameter. -/
theorem exists_isLimit_comma_whiskerRight (F : nerve P ⊗ D ⟶ C)
    (b : (nerve (Shape P) ⊗ D : SSet) _⦋0⦌) :
    ∃ c, slice.IsLimit (comma.π (principal P ▷ D) b ≫ F) c := by
  obtain ⟨b, d⟩ := b
  apply (slice.exists_isLimit_iff_of_leftAnodyneExtensions
    (comma.leftAnodyneExtensions_atParameter (principal P) b d) _).1
  rw [comma.atParameter_π_assoc]
  have h := exists_isLimit_comma hpull (lift (𝟙 _) (const d) ≫ F) b
  rw [comp_lift_assoc, Category.comp_id, comp_const] at h
  exact h

include hpull in
/-- Restriction of cartesianizations of a finite poset with top is a trivial fibration. -/
theorem rlp_restriction (P : Type u) [PartialOrder P] [OrderTop P] [Finite P]
    (D : SSet.{u}) [Quasicategory D] :
    (monomorphisms SSet.{u}).rlp (restriction P C D) :=
  rightKanExtensions.rlp_ι_pre_of_range_eq_fullEnhancedSubcategory
    (i := principal P ▷ D) (range_nerveMap_whiskerRight_orderEmbedding (Shape.principal P) D)
      (exists_isLimit_comma_whiskerRight hpull)

include hpull in
/-- **Contractibility of cartesianizations** for a finite poset with top and arbitrary
quasicategory of parameters. -/
theorem kanComplex_and_isWeaklyContractible (F : nerve P ⊗ D ⟶ C) :
    KanComplex (kart F) ∧ IsWeaklyContractible (kart F) := by
  unfold kart restriction
  exact rightKanExtensions.kanComplex_and_isWeaklyContractible_fiber_ι_pre
    (i := principal P ▷ D) (range_nerveMap_whiskerRight_orderEmbedding (Shape.principal P) D)
      (exists_isLimit_comma_whiskerRight hpull F)

end Cartesianization

end SSet
