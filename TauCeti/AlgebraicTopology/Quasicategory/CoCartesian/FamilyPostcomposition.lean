/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeFullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FunctorFibration
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Postcomposition in families of functor categories

Let `q : X ⟶ B` and `q' : X' ⟶ B` be maps of simplicial sets and let `f : K × Z ⟶ B` be a family of
maps. A map `t : X ⟶ X'` over `B` sends the functors `K ⟶ X` over the family to functors
`K ⟶ X'` over the family. A relative adjunction between `X` and `X'` over `B` induces a relative
adjunction between the families over `Z`, and a trivial Kan fibration `t` induces a trivial Kan
fibration.

For `K = N(Fin_*)` these statements are used to compare commutative algebras in two symmetric
monoidal quasicategories.

## Main definitions

* `SSet.ihomFamily.postcomp`, `SSet.markedFamily.postcomp`: postcomposition.
* `SSet.RelativeAdjunction.ihomFamily`, `SSet.RelativeAdjunction.markedFamily`: the relative
  adjunction given by postcomposition.

## Main results

* `SSet.ihomFamily.rlp_postcomp`, `SSet.markedFamily.rlp_postcomp`: postcomposition with a trivial
  Kan fibration is a trivial Kan fibration.
* `SSet.RelativeAdjunction.isIso_zigzag_ihomFamily`,
  `SSet.RelativeAdjunction.isIso_zigzag_markedFamily`: the second triangle identity holds up to
  equivalence, if it does so for the given relative adjunction.

## References

* J. Lurie, *Higher Algebra*, §7.3.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet

variable {X X' X'' B K Z T T' : SSet.{u}} {q : X ⟶ B} {q' : X' ⟶ B} {q'' : X'' ⟶ B}

namespace ihomFamily

@[reassoc]
private lemma associator_inv_comp_fst (U V W : SSet.{u}) :
    (α_ U V W).inv ≫ fst (U ⊗ V) W = U ◁ fst V W := by
  ext1 <;> simp

@[reassoc]
private lemma whiskerLeft_ι₀_comp_associator_inv (U V : SSet.{u}) :
    U ◁ (ι₀ : V ⟶ _) ≫ (α_ U V Δ[1]).inv = ι₀ := by
  rw [Iso.comp_inv_eq]; rfl

@[reassoc]
private lemma whiskerLeft_ι₁_comp_associator_inv (U V : SSet.{u}) :
    U ◁ (ι₁ : V ⟶ _) ≫ (α_ U V Δ[1]).inv = ι₁ := by
  rw [Iso.comp_inv_eq]; rfl

/-- A family of maps `X ⟶ X'` over `B` with parameters in `T` defines a family of maps of the
functor categories, by postcomposition. -/
noncomputable def whisker (f : K ⊗ Z ⟶ B) (h : X ⊗ T ⟶ X') (hh : h ≫ q' = fst _ _ ≫ q) :
    ihomFamily q f ⊗ T ⟶ ihomFamily q' f :=
  lift (fst _ _ ≫ π q f) ((α_ _ _ _).inv ≫ ev q f ▷ _ ≫ h) (by
    rw [Category.assoc, Category.assoc, hh, whiskerRight_fst_assoc, ev_comp,
      associator_inv_comp_fst_assoc, whiskerLeft_comp_assoc])

variable {f : K ⊗ Z ⟶ B}

@[reassoc (attr := simp)]
lemma whisker_π (h : X ⊗ T ⟶ X') (hh : h ≫ q' = fst _ _ ≫ q) :
    whisker f h hh ≫ π q' f = fst _ _ ≫ π q f :=
  lift_π _ _ _

@[reassoc (attr := simp)]
lemma whiskerLeft_whisker_ev (h : X ⊗ T ⟶ X') (hh : h ≫ q' = fst _ _ ≫ q) :
    K ◁ whisker f h hh ≫ ev q' f = (α_ _ _ _).inv ≫ ev q f ▷ _ ≫ h :=
  whiskerLeft_lift_ev _ _ _

variable (f) in
/-- Postcomposition with a map over the base. -/
noncomputable def postcomp (t : X ⟶ X') (ht : t ≫ q' = q) : ihomFamily q f ⟶ ihomFamily q' f :=
  lift (π q f) (ev q f ≫ t) (by rw [Category.assoc, ht, ev_comp])

@[reassoc (attr := simp)]
lemma postcomp_π (t : X ⟶ X') (ht : t ≫ q' = q) : postcomp f t ht ≫ π q' f = π q f :=
  lift_π _ _ _

@[reassoc (attr := simp)]
lemma whiskerLeft_postcomp_ev (t : X ⟶ X') (ht : t ≫ q' = q) :
    K ◁ postcomp f t ht ≫ ev q' f = ev q f ≫ t :=
  whiskerLeft_lift_ev _ _ _

@[reassoc]
lemma postcomp_evalAt (t : X ⟶ X') (ht : t ≫ q' = q) (k : K _⦋0⦌) :
    postcomp f t ht ≫ evalAt q' f k = evalAt q f k ≫ t := by
  have h : CartesianMonoidalCategory.lift (const k) (postcomp f t ht) =
      CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ K ◁ postcomp f t ht := by simp
  rw [comp_evalAt, h, Category.assoc, whiskerLeft_postcomp_ev, evalAt_eq, Category.assoc]

lemma postcomp_id (h : 𝟙 X ≫ q = q) : postcomp f (𝟙 X) h = 𝟙 _ :=
  hom_ext (by simp) (by simp)

@[reassoc]
lemma postcomp_postcomp (t : X ⟶ X') (ht : t ≫ q' = q) (t' : X' ⟶ X'') (ht' : t' ≫ q'' = q')
    (h : (t ≫ t') ≫ q'' = q) :
    postcomp f t ht ≫ postcomp f t' ht' = postcomp f (t ≫ t') h :=
  hom_ext (by simp) (by simp)

/-- The restriction of a family of postcompositions along a map of parameters. -/
@[reassoc]
lemma whiskerLeft_comp_whisker (g : T' ⟶ T) (h : X ⊗ T ⟶ X') (hh : h ≫ q' = fst _ _ ≫ q)
    (hg : (X ◁ g ≫ h) ≫ q' = fst _ _ ≫ q) :
    ihomFamily q f ◁ g ≫ whisker f h hh = whisker f (X ◁ g ≫ h) hg := by
  refine hom_ext (by simp) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_whisker_ev, whiskerLeft_whisker_ev,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]

@[reassoc]
lemma postcomp_whiskerRight_comp_whisker (t : X ⟶ X') (ht : t ≫ q' = q) (h : X' ⊗ T ⟶ X'')
    (hh : h ≫ q'' = fst _ _ ≫ q') (hh' : (t ▷ T ≫ h) ≫ q'' = fst _ _ ≫ q) :
    postcomp f t ht ▷ T ≫ whisker f h hh = whisker f (t ▷ T ≫ h) hh' := by
  refine hom_ext (by simp) ?_
  rw [whiskerLeft_comp_assoc, whiskerLeft_whisker_ev, whiskerLeft_whisker_ev,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_postcomp_ev,
    comp_whiskerRight_assoc]

@[reassoc]
lemma whisker_comp_postcomp (h : X ⊗ T ⟶ X') (hh : h ≫ q' = fst _ _ ≫ q) (t : X' ⟶ X'')
    (ht : t ≫ q'' = q') (hh' : (h ≫ t) ≫ q'' = fst _ _ ≫ q) :
    whisker f h hh ≫ postcomp f t ht = whisker f (h ≫ t) hh' :=
  hom_ext (by simp) (by simp)

/-- A constant family of maps defines a constant family of postcompositions. -/
lemma whisker_fst_comp (t : X ⟶ X') (ht : t ≫ q' = q) (hh : (fst X T ≫ t) ≫ q' = fst _ _ ≫ q) :
    whisker f (fst X T ≫ t) hh = fst _ _ ≫ postcomp f t ht :=
  hom_ext (by simp) (by simp [associator_inv_comp_fst_assoc])

lemma whisker_congr {h h' : X ⊗ T ⟶ X'} (e : h = h') (hh : h ≫ q' = fst _ _ ≫ q)
    (hh' : h' ≫ q' = fst _ _ ≫ q) : whisker f h hh = whisker f h' hh' := by
  subst e; rfl

/-- Postcomposition with a homotopy over the base. -/
noncomputable def postcompHomotopy {t t' : X ⟶ X'} (H : Homotopy t t') (ht : t ≫ q' = q)
    (ht' : t' ≫ q' = q) (hH : H.h ≫ q' = fst _ _ ≫ q) :
    Homotopy (postcomp f t ht) (postcomp f t' ht') :=
  .mk' (whisker f H.h hH)
    (hom_ext (by simp) (by
      rw [whiskerLeft_comp_assoc, whiskerLeft_whisker_ev, whiskerLeft_postcomp_ev,
        whiskerLeft_ι₀_comp_associator_inv_assoc, ι₀_comp_assoc, H.h₀]))
    (hom_ext (by simp) (by
      rw [whiskerLeft_comp_assoc, whiskerLeft_whisker_ev, whiskerLeft_postcomp_ev,
        whiskerLeft_ι₁_comp_associator_inv_assoc, ι₁_comp_assoc, H.h₁]))

lemma postcompHomotopy_h {t t' : X ⟶ X'} (H : Homotopy t t') (ht : t ≫ q' = q)
    (ht' : t' ≫ q' = q) (hH : H.h ≫ q' = fst _ _ ≫ q) :
    (postcompHomotopy (f := f) H ht ht' hH).h = whisker f H.h hH := (rfl)

/-- The components of a homotopy given by postcomposition. -/
lemma map_evalAt_component_postcompHomotopy {t t' : X ⟶ X'} (H : Homotopy t t') (ht : t ≫ q' = q)
    (ht' : t' ≫ q' = q) (hH : H.h ≫ q' = fst _ _ ≫ q) (G : (ihomFamily q f) _⦋0⦌) (k : K _⦋0⦌) :
    (((postcompHomotopy H ht ht' hH).component G).map (evalAt q' f k)).edge =
      (H.component ((evalAt q f k).app _ G)).edge := by
  rw [Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge, ← yonedaEquiv_comp,
    postcompHomotopy_h, Category.assoc, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id]
  refine congrArg yonedaEquiv ?_
  have h₁ : CartesianMonoidalCategory.lift (const k) (whisker f H.h hH) =
      CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ K ◁ whisker f H.h hH := by simp
  have h₂ : CartesianMonoidalCategory.lift (const G) (𝟙 Δ[1]) ≫
      CartesianMonoidalCategory.lift (const k) (𝟙 _) ≫ (α_ K (ihomFamily q f) Δ[1]).inv =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (const k) (const G)) (𝟙 Δ[1]) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    ext1 <;> simp
  rw [h₁, Category.assoc, whiskerLeft_whisker_ev, reassoc_of% h₂, lift_whiskerRight_assoc]
  refine congrArg (fun g ↦ CartesianMonoidalCategory.lift g (𝟙 Δ[1]) ≫ H.h) ?_
  rw [← const_comp, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id]

/-- Postcomposition with a trivial Kan fibration is a trivial Kan fibration. -/
theorem rlp_postcomp (t : X ⟶ X') (ht : t ≫ q' = q) (h : (monomorphisms SSet.{u}).rlp t) :
    (monomorphisms SSet.{u}).rlp (postcomp f t ht) := by
  intro U V i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
  have hK : Mono (K ◁ i) := by
    have (n : SimplexCategoryᵒᵖ) : Mono ((K ◁ i).app n) := by
      rw [mono_iff_injective]
      intro x y (h : ((x.1, i.app n x.2) : K.obj n × V.obj n) = (y.1, i.app n y.2))
      exact Prod.ext (Prod.mk.inj h).1
        ((mono_iff_injective (i.app n)).1 inferInstance (Prod.mk.inj h).2)
    exact NatTrans.mono_of_mono_app _
  have := h (K ◁ i) hK
  have sq' : CommSq (K ◁ a ≫ ev q f) (K ◁ i) t (K ◁ b ≫ ev q' f) := ⟨by
    rw [Category.assoc, ← whiskerLeft_postcomp_ev t ht, ← whiskerLeft_comp_assoc, sq.w,
      whiskerLeft_comp_assoc]⟩
  refine ⟨lift (b ≫ π q' f) sq'.lift ?_, hom_ext ?_ ?_, hom_ext ?_ ?_⟩
  · refine (congrArg (sq'.lift ≫ ·) ht.symm).trans ?_
    rw [sq'.fac_right_assoc, Category.assoc, ev_comp, whiskerLeft_comp_assoc]
  · rw [Category.assoc, lift_π, ← sq.w_assoc, postcomp_π]
  · rw [whiskerLeft_comp_assoc, whiskerLeft_lift_ev, sq'.fac_left]
  · rw [Category.assoc, postcomp_π, lift_π]
  · rw [whiskerLeft_comp_assoc, whiskerLeft_postcomp_ev, whiskerLeft_lift_ev_assoc, sq'.fac_right]

section Marked

variable {M : Set (K _⦋1⦌)}

/-- The values of `G ≫ t` on edges of the shape. -/
lemma map_ev_tensor_id_postcomp_edge (t : X ⟶ X') (ht : t ≫ q' = q) (G : (ihomFamily q f) _⦋0⦌)
    {k k' : K _⦋0⦌} (e : Edge k k') :
    ((e.tensor (Edge.id ((postcomp f t ht).app _ G))).map (ev q' f)).edge =
      (((e.tensor (Edge.id G)).map (ev q f)).map t).edge := by
  refine Eq.trans ?_ (congrArg (fun g : K ⊗ ihomFamily q f ⟶ X' ↦
    g.app (op ⦋1⦌) (e.edge, (Edge.id G).edge)) (whiskerLeft_postcomp_ev t ht))
  exact congrArg (fun a ↦ (ev q' f).app _ (e.edge, a))
    (congrArg Edge.edge (Edge.map_id G (postcomp f t ht))).symm

/-- Postcomposition with `t` preserves the condition on marked edges, if `t` preserves the
coCartesian edges over the images of the marked edges. -/
lemma PreservesMarked.postcomp {t : X ⟶ X'} (ht : t ≫ q' = q) {P : Set (B _⦋1⦌)}
    (hP : ∀ e ∈ M, ∀ z, f.app _ (e, Z.σ 0 z) ∈ P)
    (h : ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), q.app _ e.edge ∈ P → e.IsCoCartesian q →
      (e.map t).IsCoCartesian q')
    {G : (ihomFamily q f) _⦋0⦌} (hG : PreservesMarked M G) :
    PreservesMarked M ((postcomp f t ht).app _ G) := by
  refine preservesMarked_iff.2 fun k k' e he ↦
    (h _ ?_ (preservesMarked_iff.1 hG e he)).of_edge_eq ?_
  · refine (congrArg (· ∈ P) ?_).mpr (hP _ he ((π q f).app _ G))
    refine (congrArg (fun g : K ⊗ ihomFamily q f ⟶ B ↦ g.app (op ⦋1⦌) (e.edge, (Edge.id G).edge))
      (ev_comp q f)).trans ?_
    exact congrArg (fun a ↦ f.app _ (e.edge, a)) (σ_naturality_apply (π q f) 0 G)
  · exact (map_ev_tensor_id_postcomp_edge t ht G e).symm

end Marked

end ihomFamily

namespace markedFamily

variable {f : K ⊗ Z ⟶ B} {M : Set (K _⦋1⦌)}

variable (f) in
/-- Postcomposition with a map over the base which preserves the relevant coCartesian edges. -/
noncomputable abbrev postcomp (t : X ⟶ X') (ht : t ≫ q' = q)
    (h : ∀ G : (ihomFamily q f) _⦋0⦌, ihomFamily.PreservesMarked M G →
      ihomFamily.PreservesMarked M ((ihomFamily.postcomp f t ht).app _ G)) :
    markedFamily q f M ⟶ markedFamily q' f M :=
  fullEnhancedSubcategory.map (ihomFamily.postcomp f t ht) h

/-- Postcomposition with a trivial Kan fibration is a trivial Kan fibration, if the trivial Kan
fibration detects the marked functors. -/
theorem rlp_postcomp (t : X ⟶ X') (ht : t ≫ q' = q) (ht' : (monomorphisms SSet.{u}).rlp t)
    (h : ∀ G : (ihomFamily q f) _⦋0⦌, ihomFamily.PreservesMarked M G ↔
      ihomFamily.PreservesMarked M ((ihomFamily.postcomp f t ht).app _ G)) :
    (monomorphisms SSet.{u}).rlp (postcomp f t ht fun G ↦ (h G).1) := by
  intro U V i hi
  refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
  have := ihomFamily.rlp_postcomp (f := f) t ht ht' i hi
  have sq' : CommSq (a ≫ ι q f M) i (ihomFamily.postcomp f t ht) (b ≫ ι q' f M) := ⟨by
    rw [Category.assoc, ← fullEnhancedSubcategory.map_ι _ fun G ↦ (h G).1, sq.w_assoc]⟩
  have hl : Subcomplex.range sq'.lift ≤
      (ihomFamily q f).fullEnhancedSubcategory (ihomFamily.PreservesMarked M) := by
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 fun v ↦ (h _).2 ?_
    rw [← NatTrans.comp_app_apply, sq'.fac_right]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (b.app _ v).property
  refine ⟨Subcomplex.lift _ hl, ?_, ?_⟩
  · rw [← cancel_mono (ι q f M), Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [← cancel_mono (ι q' f M), Category.assoc, fullEnhancedSubcategory.map_ι,
      Subcomplex.lift_ι_assoc, sq'.fac_right]

end markedFamily

namespace RelativeAdjunction

open HomotopyCategory

variable {C D S : SSet.{u}} {p : C ⟶ S} {r : D ⟶ S} (A : RelativeAdjunction p r)
  (f : K ⊗ Z ⟶ S)

/-- **Postcomposition with a relative adjunction** over `S` is a relative adjunction of the families
of functor categories. -/
noncomputable def ihomFamily :
    RelativeAdjunction (ihomFamily.π p f) (ihomFamily.π r f) where
  left := ihomFamily.postcomp f A.left A.left_comp
  right := ihomFamily.postcomp f A.right A.right_comp
  left_comp := by simp
  right_comp := by simp
  unit :=
    have h : (𝟙 C) ≫ p = p := Category.id_comp p
    have h' : (A.left ≫ A.right) ≫ p = p := by simp
    .mk' (ihomFamily.postcompHomotopy A.unit h h' A.unit_comp).h
      ((ihomFamily.postcompHomotopy A.unit h h' A.unit_comp).h₀.trans (ihomFamily.postcomp_id h))
      ((ihomFamily.postcompHomotopy A.unit h h' A.unit_comp).h₁.trans
        (ihomFamily.postcomp_postcomp _ _ _ _ _).symm)
  counit :=
    have h : (𝟙 D) ≫ r = r := Category.id_comp r
    have h' : (A.right ≫ A.left) ≫ r = r := by simp
    .mk' (ihomFamily.postcompHomotopy A.counit h' h A.counit_comp).h
      ((ihomFamily.postcompHomotopy A.counit h' h A.counit_comp).h₀.trans
        (ihomFamily.postcomp_postcomp _ _ _ _ _).symm)
      ((ihomFamily.postcompHomotopy A.counit h' h A.counit_comp).h₁.trans
        (ihomFamily.postcomp_id h))
  unit_comp := ihomFamily.whisker_π _ A.unit_comp
  counit_comp := ihomFamily.whisker_π _ A.counit_comp
  triangle := ihomFamily.whisker f A.triangle A.triangle_comp
  δ_two_triangle := by
    rw [ihomFamily.whiskerLeft_comp_whisker _ _ _ (by simp)]
    refine Eq.trans ?_ (ihomFamily.postcomp_whiskerRight_comp_whisker _ _ _ A.unit_comp
      (by simp)).symm
    exact ihomFamily.whisker_congr A.δ_two_triangle _ _
  δ_zero_triangle := by
    rw [ihomFamily.whiskerLeft_comp_whisker _ _ _ (by simp)]
    refine Eq.trans ?_ (ihomFamily.whisker_comp_postcomp _ A.counit_comp _ _ (by simp)).symm
    exact ihomFamily.whisker_congr A.δ_zero_triangle _ _
  δ_one_triangle := by
    rw [ihomFamily.whiskerLeft_comp_whisker _ _ _ (by simp),
      ← ihomFamily.whisker_fst_comp _ _ (by simp)]
    exact ihomFamily.whisker_congr A.δ_one_triangle _ _
  triangle_comp := ihomFamily.whisker_π _ _

lemma ihomFamily_left :
    (A.ihomFamily f).left = ihomFamily.postcomp f A.left A.left_comp := (rfl)

lemma ihomFamily_right :
    (A.ihomFamily f).right = ihomFamily.postcomp f A.right A.right_comp := (rfl)

lemma map_evalAt_unit_ihomFamily (G : (SSet.ihomFamily p f) _⦋0⦌) (k : K _⦋0⦌) :
    (((A.ihomFamily f).unit.component G).map (ihomFamily.evalAt p f k)).edge =
      (A.unit.component ((ihomFamily.evalAt p f k).app _ G)).edge := by
  refine Eq.trans ?_ (ihomFamily.map_evalAt_component_postcompHomotopy A.unit
    (Category.id_comp p) (by simp) A.unit_comp G k)
  rw [Edge.map_edge, Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge]
  rfl

lemma map_evalAt_counit_ihomFamily (G : (SSet.ihomFamily r f) _⦋0⦌) (k : K _⦋0⦌) :
    (((A.ihomFamily f).counit.component G).map (ihomFamily.evalAt r f k)).edge =
      (A.counit.component ((ihomFamily.evalAt r f k).app _ G)).edge := by
  refine Eq.trans ?_ (ihomFamily.map_evalAt_component_postcompHomotopy A.counit
    (by simp) (Category.id_comp r) A.counit_comp G k)
  rw [Edge.map_edge, Edge.map_edge, Homotopy.component_edge, Homotopy.component_edge]
  rfl

/-- The composites `F c ⟶ F G F c ⟶ F c` are equivalences for the relative adjunction given by
postcomposition. -/
theorem isIso_zigzag_ihomFamily [S.Quasicategory] [D.Quasicategory] [Z.Quasicategory]
    [InnerFibration r] (h : ∀ c, IsIso (A.zigzag c)) (G : (SSet.ihomFamily p f) _⦋0⦌) :
    IsIso ((A.ihomFamily f).zigzag G) := by
  obtain ⟨m, hm⟩ := homMk_surjective ((A.ihomFamily f).zigzag G)
  have he (k : K _⦋0⦌) : (m.map (ihomFamily.evalAt r f k)).IsEquivalence := by
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    have hm' : homMk (m.map (ihomFamily.evalAt r f k)) =
        (mapHomotopyCategory (ihomFamily.evalAt r f k)).map ((A.ihomFamily f).zigzag G) := by
      rw [← hm]; rfl
    rw [hm', zigzag_def, Functor.map_comp]
    have h₀ := h ((ihomFamily.evalAt p f k).app _ G)
    rw [zigzag_def] at h₀
    have hl := ihomFamily.postcomp_evalAt (f := f) A.left A.left_comp k
    refine isIso_homMk_comp_homMk_of_edge_eq ?_ ?_ h₀
    · refine Eq.trans (congrArg (A.left.app _) (A.map_evalAt_unit_ihomFamily f G k)).symm ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) _).symm
    · refine Eq.trans ?_ (A.map_evalAt_counit_ihomFamily f _ k).symm
      exact congrArg (fun d ↦ (A.counit.component d).edge)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hl _) G).symm
  rw [← hm, ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map m (ihomFamily.π r f)).2
    ⟨ihomFamily.isCoCartesian_of_forall_evalAt m fun k ↦ (he k).isCoCartesian r, ?_⟩
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  have h' := (A.ihomFamily f).isIso_map_zigzag G
  rwa [← hm] at h'

variable {M : Set (K _⦋1⦌)}

/-- **Postcomposition with a relative adjunction and marked edges.** A relative adjunction `F ⊣ G`
over `S` induces an adjunction between the functors which send the marked edges to coCartesian
edges, if `G` preserves such functors. The left adjoint does so, since `F` preserves coCartesian
edges. -/
theorem exists_adjunction_postcomp [S.Quasicategory] [D.Quasicategory]
    [Z.Quasicategory] [InnerFibration p] [InnerFibration r]
    [(SSet.markedFamily p f M).Quasicategory] [(SSet.markedFamily r f M).Quasicategory]
    (h : ∀ c, IsIso (A.zigzag c))
    (hG : ∀ G : (SSet.ihomFamily r f) _⦋0⦌, ihomFamily.PreservesMarked M G →
      ihomFamily.PreservesMarked M ((ihomFamily.postcomp f A.right A.right_comp).app _ G)) :
    ∃ hF : ∀ G : (SSet.ihomFamily p f) _⦋0⦌, ihomFamily.PreservesMarked M G →
        ihomFamily.PreservesMarked M ((ihomFamily.postcomp f A.left A.left_comp).app _ G),
      Nonempty (Bicategory.Adjunction (B := QCat.{u})
        (a := ⟨SSet.markedFamily p f M, inferInstance⟩)
        (b := ⟨SSet.markedFamily r f M, inferInstance⟩)
        (ObjectProperty.homMk (markedFamily.postcomp f A.left A.left_comp hF))
        (ObjectProperty.homMk (markedFamily.postcomp f A.right A.right_comp hG))) ∧
      ∀ G : (SSet.markedFamily p f M) _⦋0⦌,
        ∃ e : Edge G ((markedFamily.postcomp f A.right A.right_comp hG).app _
            ((markedFamily.postcomp f A.left A.left_comp hF).app _ G)),
          IsUniversalArrow (markedFamily.postcomp f A.right A.right_comp hG) e ∧
          ∀ k : K _⦋0⦌, (e.map (markedFamily.ι p f M ≫ ihomFamily.evalAt p f k)).edge =
            (A.unit.component ((markedFamily.ι p f M ≫ ihomFamily.evalAt p f k).app _ G)).edge := by
  have hF (G : (SSet.ihomFamily p f) _⦋0⦌) (hG' : ihomFamily.PreservesMarked M G) :
      ihomFamily.PreservesMarked M ((ihomFamily.postcomp f A.left A.left_comp).app _ G) :=
    hG'.postcomp (P := Set.univ) _ (fun _ _ _ ↦ Set.mem_univ _) fun _ _ e _ he ↦
      A.isCoCartesian_map h he
  let R := (A.ihomFamily f).restrict (P := ihomFamily.PreservesMarked M)
    (Q := ihomFamily.PreservesMarked M) (R := fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial) hF hG
  have hR := (A.ihomFamily f).isIso_zigzag_restrict (P := ihomFamily.PreservesMarked M)
    (Q := ihomFamily.PreservesMarked M) (R := fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun _ _ ↦ trivial) hF hG (A.isIso_zigzag_ihomFamily f h)
  have hl : R.left = markedFamily.postcomp f A.left A.left_comp hF :=
    (RelativeAdjunction.restrict_left _ _ _ _ _).trans (by congr 1)
  have hr : R.right = markedFamily.postcomp f A.right A.right_comp hG :=
    (RelativeAdjunction.restrict_right _ _ _ _ _).trans (by congr 1)
  have key : ∀ (l : SSet.markedFamily p f M ⟶ SSet.markedFamily r f M)
      (g : SSet.markedFamily r f M ⟶ SSet.markedFamily p f M), R.left = l → R.right = g →
      Nonempty (Bicategory.Adjunction (B := QCat.{u})
        (a := ⟨SSet.markedFamily p f M, inferInstance⟩)
        (b := ⟨SSet.markedFamily r f M, inferInstance⟩) (ObjectProperty.homMk l)
          (ObjectProperty.homMk g)) ∧
      ∀ G : (SSet.markedFamily p f M) _⦋0⦌, ∃ e : Edge G (g.app _ (l.app _ G)),
        IsUniversalArrow g e ∧ ∀ k : K _⦋0⦌,
          (e.map (markedFamily.ι p f M ≫ ihomFamily.evalAt p f k)).edge =
            (A.unit.component ((markedFamily.ι p f M ≫ ihomFamily.evalAt p f k).app _ G)).edge := by
    rintro _ _ rfl rfl
    refine ⟨⟨R.adjunction hR⟩, fun G ↦ ⟨R.unit.component G, (R.adjunction hR).isUniversalArrow_unit
      (R.mapHomotopyCategory_adjunction_unit_app hR G), fun k ↦ ?_⟩⟩
    refine (congrArg ((ihomFamily.evalAt p f k).app _)
      ((A.ihomFamily f).restrict_unit_component_edge _ _ hF hG G)).trans ?_
    exact A.map_evalAt_unit_ihomFamily f G.val k
  exact ⟨hF, key _ _ hl hr⟩

end RelativeAdjunction

end SSet
