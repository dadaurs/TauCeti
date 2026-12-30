/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.ConeSpaces
public import TauCeti.AlgebraicTopology.Quasicategory.Limit.RelativeColimit
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Fiberwise

/-!
# Detection of colimits by left adjoints

Let `F : C ⟶ D` be a functor of quasicategories with a right adjoint `G`. If `F` sends a cocone `φ`
to a colimit cocone, then `φ` has the universal property of a colimit with respect to the objects
`G d`. Indeed, the cocones with cone point `G d` correspond to cocones of the image under `F` with
cone point `d`.

We state the universal property as a lifting property of the cocones with cone point `G d`.

## Main results

* `SSet.slice.exists_lift_of_isIso_restrictionClass`: extension of families of cones with a fixed
  cone point, if the restriction is an isomorphism on cone spaces.
* `CategoryTheory.Bicategory.Adjunction.exists_lift_coslice_map`: extension of families of cocones
  with cone point in the image of a right adjoint.
* `CategoryTheory.Bicategory.Adjunction.exists_lift_of_isColimitCocone_comp`: the case of a cocone
  that the left adjoint sends to a colimit cocone.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.2.3.5.
-/

public section

universe u

open CategoryTheory Simplicial Opposite MorphismProperty Limits

namespace SSet.slice

variable {K L C : SSet.{u}} [C.Quasicategory] {p : K ⟶ C}

/-- If the restriction of cones with a fixed cone point is an isomorphism on cone spaces, then
families of restricted cones with this cone point extend. -/
theorem exists_lift_of_isIso_restrictionClass (i : L ⟶ K) [Mono i] {q : L ⟶ C} (h : i ≫ p = q)
    (x : C _⦋0⦌) (hi : IsIso (restrictionClass i h x)) {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (a : A ⟶ slice p) (b : B ⟶ slice q) (ha : a ≫ π p = const x) (hb : b ≫ π q = const x)
    (hab : a ≫ map i (𝟙 C) (by rw [Category.comp_id, h]) = j ≫ b) :
    ∃ l : B ⟶ slice p, j ≫ l = a ∧ l ≫ map i (𝟙 C) (by rw [Category.comp_id, h]) = b := by
  subst h
  let m : slice p ⟶ slice (i ≫ p) := map i (𝟙 C) (by rw [Category.comp_id])
  have hm : m ≫ π (i ≫ p) = π p := by rw [map_π, Category.comp_id]
  have : RightFibration m := inferInstance
  have : KanComplex (fiber (π (i ≫ p)) x : SSet.{u}) := inferInstance
  have : RightFibration (fiber.map m hm x) := .of_isPullback (fiber.isPullback_map m hm x)
  have := RightFibration.fibration_of_kanComplex (fiber.map m hm x)
  have hw : IsWeakHomotopyEquivalence (fiber.map m hm x) :=
    (SpacesΔ.isIso_homotopyClass_iff (A := RightFibration.fiberSpace (π p) x)
      (B := RightFibration.fiberSpace (π (i ≫ p)) x) _).1 (by
        rwa [restrictionClass_def] at hi)
  have sq : CommSq (fiber.lift a (π p) x ha) j (fiber.map m hm x)
      (fiber.lift b (π (i ≫ p)) x hb) := by
    refine ⟨(cancel_mono (fiber (π (i ≫ p)) x).ι).1 ?_⟩
    simpa using hab
  have := ((rlp_monomorphisms_iff_isWeakHomotopyEquivalence (fiber.map m hm x)).2 hw) j
    (monomorphisms.infer_property j)
  refine ⟨sq.lift ≫ (fiber (π p) x).ι, ?_, ?_⟩
  · rw [sq.fac_left_assoc, fiber.lift_ι]
  · have := (cancel_mono (fiber (π (i ≫ p)) x).ι).2 sq.fac_right
    rwa [Category.assoc, fiber.map_ι, fiber.lift_ι] at this

/-- If a functor `g` induces isomorphisms on the spaces of cones, then the restriction of cones is
an isomorphism if and only if it is one after applying `g`. -/
lemma isIso_restrictionClass_iff_of_isIso_coneComparison {D : SSet.{u}} [D.Quasicategory]
    (g : C ⟶ D) (i : L ⟶ K) {q : L ⟶ C} (h : i ≫ p = q) {c : C _⦋0⦌} {x : D _⦋0⦌}
    (e : Edge x (g.app _ c)) (hp : IsIso (coneComparison g p c e))
    (hq : IsIso (coneComparison g q c e)) :
    IsIso (restrictionClass (p := p ≫ g) (q := q ≫ g) i (by rw [← Category.assoc, h]) x) ↔
      IsIso (restrictionClass i h c) := by
  rw [← isIso_comp_left_iff (coneComparison g p c e),
    coneComparison_comp_restrictionClass g c i h e,
    isIso_comp_right_iff]

end SSet.slice

namespace CategoryTheory.Bicategory.Adjunction

open SSet SSet.QCat SSet.Homotopy

variable {C D : QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G)
  {K L : SSet.{u}} {p : K ⟶ C.obj}

include adj in
/-- Let the restriction along `i` of the cocones under the image of a diagram `p` under a left
adjoint `F` be a trivial fibration. Then families of cocones under `i ≫ p`, with cone point `G d`,
extend to families of cocones under `p`. -/
theorem exists_lift_coslice_map (i : L ⟶ K) [Mono i]
    (hF : (monomorphisms SSet.{u}).rlp (coslice.map (p := p ≫ F.hom) (q := (i ≫ p) ≫ F.hom) i (𝟙 _)
      (by simp))) (d : D.obj _⦋0⦌) {A B : SSet.{u}} (j : A ⟶ B) [Mono j] (a : A ⟶ coslice p)
    (b : B ⟶ coslice (i ≫ p)) (ha : a ≫ coslice.π p = const (G.hom.app _ d))
    (hb : b ≫ coslice.π (i ≫ p) = const (G.hom.app _ d))
    (hab : a ≫ coslice.map i (𝟙 _) (by simp) = j ≫ b) :
    ∃ l : B ⟶ coslice p, j ≫ l = a ∧ l ≫ coslice.map i (𝟙 _) (by simp) = b := by
  let F' := opFunctor.map F.hom
  let G' := opFunctor.map G.hom
  let p' := opFunctor.map p
  let i' := opFunctor.map i
  have hi' : i' ≫ p' = opFunctor.map (i ≫ p) := (Functor.map_comp _ _ _).symm
  let x : D.obj.op _⦋0⦌ := D.obj.opObjEquiv.symm d
  have h₁ : IsIso (slice.restrictionClass i' hi' (G'.app _ x)) := by
    obtain ⟨J, hJ⟩ := homotopyClass₂_surjective (f := G ≫ F) (g := 𝟙 D) adj.counit
    refine (slice.isIso_restrictionClass_iff_of_isIso_coneComparison F' i' hi' (J.op.component x)
      (adj.isIso_coneComparison_op_of_homotopyClass₂_eq_counit J hJ _ _)
      (adj.isIso_coneComparison_op_of_homotopyClass₂_eq_counit J hJ _ _)).1 ?_
    refine (slice.rlp_map_iff_forall_isIso_restrictionClass i' _).1 ?_ x
    rw [← rlp_monomorphisms_opFunctor_map_iff]
    have h := coslice.opSliceIso_inv_comp_map (p := p ≫ F.hom) (q := (i ≫ p) ≫ F.hom) i (𝟙 D.obj)
      (by simp) (i' := i') (g' := 𝟙 _) rfl rfl
    have h' := (cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp
      (coslice.opSliceIso (p ≫ F.hom)).inv _).2 hF
    rw [h, cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp] at h'
    exact h'
  let ε (Z : SSet.{u}) : Z.op.op ⟶ Z := opFunctorCompOpFunctorIso.hom.app Z
  have hε {Z W : SSet.{u}} (f : Z ⟶ W) : opFunctor.map (opFunctor.map f) ≫ ε W = ε Z ≫ f :=
    opFunctorCompOpFunctorIso.hom.naturality f
  let t {K : SSet.{u}} (p : K ⟶ C.obj) : (coslice p).op ⟶ slice (opFunctor.map p) :=
    opFunctor.map (coslice.opSliceIso p).hom ≫ ε _
  have ht {K : SSet.{u}} (p : K ⟶ C.obj) : IsIso (t p) := inferInstance
  have hπ {K : SSet.{u}} (p : K ⟶ C.obj) :
      t p ≫ slice.π (opFunctor.map p) = opFunctor.map (coslice.π p) := by
    refine .trans ?_ (congrArg (opFunctor.map ·)
      ((Iso.inv_comp_eq _).1 (coslice.opSliceIso_inv_comp_π p))).symm
    rw [Functor.map_comp, Functor.map_comp]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((hε _).symm.trans ?_))
    rfl
  have hm : t p ≫ slice.map i' (𝟙 _) (by rw [Category.comp_id, hi']) =
      opFunctor.map (coslice.map i (𝟙 _) (by simp)) ≫ t (i ≫ p) := by
    have h := coslice.opSliceIso_inv_comp_map (p := p) (q := i ≫ p) i (𝟙 C.obj)
      (by simp) (i' := i') (g' := 𝟙 _) rfl rfl
    replace h := (Iso.eq_comp_inv _).1 (((Iso.inv_comp_eq _).1 h).trans
      (Category.assoc _ _ _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hε _).symm).trans ?_)
    rw [← Functor.map_comp_assoc, ← h, Functor.map_comp_assoc]
  obtain ⟨l, hl, hl'⟩ := slice.exists_lift_of_isIso_restrictionClass i' hi' _ h₁
    (opFunctor.map j) (opFunctor.map a ≫ t p) (opFunctor.map b ≫ t (i ≫ p))
    (by rw [Category.assoc, hπ, ← Functor.map_comp, ha]; rfl)
    (by rw [Category.assoc, hπ, ← Functor.map_comp, hb]; rfl)
    (by rw [Category.assoc, hm, ← Functor.map_comp_assoc, hab, Functor.map_comp_assoc])
  refine ⟨opFunctor.preimage (l ≫ inv (t p)), opFunctor.map_injective ?_,
    opFunctor.map_injective ?_⟩
  · rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hl, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · rw [Functor.map_comp, Functor.map_preimage, ← cancel_mono (t (i ≫ p)), Category.assoc, ← hm,
      Category.assoc, IsIso.inv_hom_id_assoc, hl']

include adj in
/-- **Detection of colimits.** If a left adjoint `F` sends a cocone `φ` to a colimit cocone, then
`φ` has the universal property of a colimit with respect to the objects `G d`. -/
theorem exists_lift_of_isColimitCocone_comp {φ : join K Δ[0] ⟶ C.obj}
    (hφ : IsColimitCocone (φ ≫ F.hom)) (d : D.obj _⦋0⦌) {A B : SSet.{u}} (j : A ⟶ B) [Mono j]
    (a : A ⟶ coslice φ) (b : B ⟶ coslice (join.inl _ _ ≫ φ))
    (ha : a ≫ coslice.π φ = const (G.hom.app _ d))
    (hb : b ≫ coslice.π (join.inl _ _ ≫ φ) = const (G.hom.app _ d))
    (hab : a ≫ coslice.map (join.inl _ _) (𝟙 _) (by simp) = j ≫ b) :
    ∃ l : B ⟶ coslice φ, j ≫ l = a ∧ l ≫ coslice.map (join.inl _ _) (𝟙 _) (by simp) = b :=
  adj.exists_lift_coslice_map (join.inl _ _) ((isColimitCocone_iff_rlp _).1 hφ) d j a b ha hb hab

end CategoryTheory.Bicategory.Adjunction
