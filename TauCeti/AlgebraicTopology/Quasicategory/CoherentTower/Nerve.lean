/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.NervePath
public import TauCeti.AlgebraicTopology.Quasicategory.CoherentTower.Sequence
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.ULift
public import TauCeti.CategoryTheory.TowerSection.Cones

/-!
# Coherent sections of a tower of nerves

For a tower of small categories, the nerve of the category of sections is isomorphic
to the simplicial set of coherent sections of the tower of nerves. To compare simplices
we first compare families parametrized by an arbitrary small category. The comparison
takes each natural isomorphism of a pseudocone to its coherent path.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet SSet.coherentIso

namespace CategoryTheory.TowerSection

variable {C : ℕ → Type u} [∀ n, SmallCategory (C n)] (R : ∀ n, C (n + 1) ⥤ C n)

/-- The inverse sequence given by applying the nerve levelwise. -/
abbrev nerveDiagram : SectionDiagram.{u} ℕ ℕ :=
  SectionDiagram.omega (fun n ↦ nerve (C n)) (fun n ↦ nerveMap (R n))

variable (A : Type u) [SmallCategory A]

/-- A pseudocone gives a family of coherent sections parametrized by the nerve
of its vertex category. -/
noncomputable def nerveFamily (P : Pseudocone R A) : (nerveDiagram R).Family (nerve A) where
  obj n := nerveMap (P.obj n)
  path n := nervePath (P.step n)
  source n := nervePath_source (P.step n)
  target n := nervePath_target (P.step n)

lemma nerveFamily_bijective : Function.Bijective (nerveFamily R A) := by
  constructor
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    have hx : x = y := funext fun n ↦
      TauCeti.nerveMap_injective (congrArg (fun Z ↦ Z.obj n) h)
    subst y
    have hi : i = j := funext fun n ↦
      nervePath_injective (congrArg (fun Z ↦ Z.path n) h)
    subst j
    rfl
  · intro Z
    let x : ∀ n, A ⥤ C n := fun n ↦ (nerve.functorEquiv A (C n)).symm (Z.obj n)
    have hx (n : ℕ) : nerveMap (x n) = Z.obj n :=
      (nerve.functorEquiv A (C n)).apply_symm_apply (Z.obj n)
    have hs (n : ℕ) : ∃! e : x n ≅ x (n + 1) ⋙ R n, nervePath e = Z.path n := by
      apply existsUnique_nervePath
      · rw [hx]
        exact Z.source n
      · rw [Functor.nerveMap_comp, hx]
        exact Z.target n
    exact ⟨⟨x, fun n ↦ (hs n).choose⟩,
      SectionDiagram.Family.ext (funext hx) (funext fun n ↦ (hs n).choose_spec.1)⟩

/-- The nerve comparison is obtained from the evaluation pseudocone. -/
noncomputable def nerveComparison : nerve (TowerSection R) ⟶ (nerveDiagram R).sections :=
  (nerveFamily R _ ((toPseudocone R _).obj (𝟭 (TowerSection R)))).lift

@[reassoc (attr := simp)]
lemma nerveComparison_ev (n : ℕ) :
    nerveComparison R ≫ (nerveDiagram R).ev n = nerveMap (evaluation R n) :=
  SectionDiagram.Family.lift_ev _ _

@[reassoc (attr := simp)]
lemma nerveComparison_step (n : ℕ) :
    nerveComparison R ≫ (nerveDiagram R).step n = nervePath (comparison R n) :=
  SectionDiagram.Family.lift_step _ _

lemma nerveMap_nerveComparison (F : A ⥤ TowerSection R) :
    nerveMap F ≫ nerveComparison R = (nerveFamily R A ((toPseudocone R A).obj F)).lift := by
  apply SectionDiagram.hom_ext
  · intro n
    rw [Category.assoc, nerveComparison_ev, SectionDiagram.Family.lift_ev]
    rfl
  · intro n
    rw [Category.assoc, nerveComparison_step, SectionDiagram.Family.lift_step]
    exact nerveMap_nervePath (comparison R n) F

/-- Mapping into the comparison from any nerve gives a bijection. -/
lemma bijective_comp_nerveComparison :
    Function.Bijective (fun f : nerve A ⟶ nerve (TowerSection R) ↦ f ≫ nerveComparison R) := by
  let p : (A ⥤ TowerSection R) ≃ Pseudocone R A :=
    ⟨(toPseudocone R A).obj, (fromPseudocone R A).obj, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let q := nerve.functorEquiv A (TowerSection R)
  have b := ((nerveDiagram R).homEquiv (nerve A)).symm.bijective.comp
    ((nerveFamily_bijective R A).comp (p.bijective.comp q.symm.bijective))
  convert b using 1
  funext f
  obtain ⟨F, rfl⟩ := q.surjective f
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact nerveMap_nerveComparison R A F

instance : IsIso (nerveComparison R) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  let D := AsSmall.{0} (ULift.{u} (Fin (n + 1)))
  let e : Δ[n] ≅ nerve D := stdSimplex.isoNerve n ≪≫ (nerve.asSmallZeroIso _).symm
  let s (X : SSet.{u}) : (nerve D ⟶ X) ≃ X _⦋n⦌ :=
    (e.symm.homCongr (Iso.refl X)).trans SSet.yonedaEquiv
  have b := (s (nerveDiagram R).sections).bijective.comp
    ((bijective_comp_nerveComparison R D).comp (s (nerve (TowerSection R))).symm.bijective)
  convert b using 1
  funext x
  obtain ⟨f, rfl⟩ := (s (nerve (TowerSection R))).surjective x
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  simp [s, SSet.yonedaEquiv_comp]

/-- The nerve identifies ordinary tower sections with coherent sections of the tower
of nerves, in all simplicial degrees. -/
noncomputable def nerveIso : nerve (TowerSection R) ≅ (nerveDiagram R).sections :=
  asIso (nerveComparison R)

@[simp]
lemma nerveIso_hom : (nerveIso R).hom = nerveComparison R := rfl

@[reassoc (attr := simp)]
lemma nerveIso_inv_nerveMap_evaluation (n : ℕ) :
    (nerveIso R).inv ≫ nerveMap (evaluation R n) = (nerveDiagram R).ev n := by
  rw [← nerveComparison_ev, ← nerveIso_hom]
  exact (nerveIso R).inv_hom_id_assoc _

@[reassoc (attr := simp)]
lemma nerveIso_inv_nervePath_comparison (n : ℕ) :
    (nerveIso R).inv ≫ nervePath (comparison R n) = (nerveDiagram R).step n := by
  rw [← nerveComparison_step, ← nerveIso_hom]
  exact (nerveIso R).inv_hom_id_assoc _

end CategoryTheory.TowerSection
