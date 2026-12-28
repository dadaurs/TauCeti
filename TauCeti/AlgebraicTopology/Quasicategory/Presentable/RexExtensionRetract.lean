/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Isom
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexExtension
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactGenerators
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete.Completeness
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Shapes
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexColimit
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexCompactObjects
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexFiniteGenerators
import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexSelfExtension
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Factorization

/-!
# Retracts of quasicategories in which the relations of `Rex_κ` hold

Let `Φ` be a functor from simplicial sets with marked cocones to a quasicategory `D` that inverts
the relations of `Rex_κ`, with extension `R : Rex_κ ⟶ D`. Let `ψ : D ⟶ Rex_κ` be a functor that
preserves small colimits, and suppose that there is a natural transformation from `Φ ≫ ψ` to the
canonical functor `SSet.replacementToRex` which is an equivalence at the finite simplicial sets. We
show that `R ≫ ψ` is an equivalence, so that `Rex_κ` is a retract of `D`.

## Main results

* `SSet.InvertsRexRelations.comp`, `SSet.InvertsRexRelations.of_equivalentFunctors`,
  `SSet.InvertsRexRelations.of_forall_evalAt`: stability of the relations.
* `SSet.InvertsRexRelations.isCategoricalEquivalence_comp`: the composite is an equivalence.
-/

public section

open CategoryTheory MonoidalClosed Limits Simplicial Opposite SimplicialCategory SimplicialNerve
  CategoryTheory.nerve

universe w u

attribute [local instance] uliftCategory

namespace SSet

open CatInftyΔ QCat HomotopyCategory

/-- A functor to the quasicategory of arrows of `Y` whose values are equivalences is an equivalence
between its source and its target. -/
lemma equivalentFunctors_evalAt_of_forall_mem_isom {X Y : SSet.{u}} [Quasicategory Y]
    (v : X ⟶ (ihom Δ[1]).obj Y) (hv : ∀ x, v.app (op ⦋0⦌) x ∈ (isom Y).obj (op ⦋0⦌)) :
    EquivalentFunctors (v ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y)
      (v ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y) := by
  let ε : Δ[1] ⟶ (ihom X).obj Y := (ihomSwapEquiv X Δ[1] Y).symm v
  have hε (j : Fin 2) : ε.app _ (stdSimplex.obj₀Equiv.symm j) = (ihomObj₀Equiv X Y).symm
      (v ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Y) := by
    rw [Equiv.eq_symm_apply, ← ihomSwapEquiv_evalAt, Equiv.apply_symm_apply]
  let e : Edge ((ihomObj₀Equiv X Y).symm (v ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y))
      ((ihomObj₀Equiv X Y).symm (v ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y)) :=
    Edge.mk (yonedaEquiv ε)
    (by
      rw [← hε, ← (Edge.mk' (yonedaEquiv ε)).yonedaEquiv_symm_edge_app_zero,
        Edge.mk'_edge, Equiv.symm_apply_apply])
    (by
      rw [← hε, ← (Edge.mk' (yonedaEquiv ε)).yonedaEquiv_symm_edge_app_one,
        Edge.mk'_edge, Equiv.symm_apply_apply])
  refine EquivalentFunctors.iff_exists_edge.2
    ⟨e, (Edge.isEquivalence_mk'_edge_iff e).1 ((range_ihomSwapEquiv_le_isom_iff ε).1 ?_)⟩
  rw [Equiv.apply_symm_apply, range_le_isom_iff]
  exact fun x ↦ (mem_isom_obj_zero_iff _).1 (hv x)

/-- Functors that preserve small colimits preserve colimit cocones of small shape. -/
lemma IsColimitCocone.comp_of_small {K C D : SSet.{max w u}} [Small.{w} (Σ n : ℕ, K _⦋n⦌)]
    {φ : join K Δ[0] ⟶ C} (hφ : IsColimitCocone φ) (F : C ⟶ D)
    [PreservesColimitsOfSize.{w, u} F] : IsColimitCocone (φ ≫ F) := by
  have := PreservesColimitsOfSize.isColimit_map_of_small.{w, u} F (Category.id_comp _)
    ((isColimitCocone_iff_of_eq rfl).1 hφ)
  rwa [← isColimitCocone_comp_iff, Equiv.apply_symm_apply] at this

private lemma small_nerve_ulift (W : Type w) [SmallCategory W] :
    Small.{w} (Σ n : ℕ, (nerve (ULift.{w + 1} W)) _⦋n⦌) := by
  have : LocallySmall.{w} (ULift.{w + 1} W) := ⟨fun a b ↦
    inferInstanceAs (Small.{w} (a.down ⟶ b.down))⟩
  have (n : ℕ) : Small.{w} ((nerve (ULift.{w + 1} W)) _⦋n⦌) :=
    inferInstanceAs (Small.{w} (Fin (n + 1) ⥤ ULift.{w + 1} W))
  infer_instance

variable {κ : Cardinal.{w}} {ι : Type w} {K : ι → SSet.{w}}
  {T : ι → SSet.{w}} {e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{w}.obj (T i)}
  {i₀ : ι} {e₀ : T i₀ ≅ Δ[1]}
  {D E : SSet.{w + 1}}

/-- The preservation of cell attachments is stable under functors that preserve colimits. -/
lemma ShapeMarked.PreservesCellAttachments.comp {Φ : nerve (ShapeMarked T) ⟶ D}
    (hΦ : PreservesCellAttachments Φ) (ψ : D ⟶ E) [PreservesColimitsOfSize.{w, w + 1} ψ] :
    PreservesCellAttachments (Φ ≫ ψ) where
  span {H} hH hm := by
    have := small_nerve_ulift SpanShape.{w}
    have := (hΦ.span hH hm).comp_of_small.{w, w + 1} ψ
    rwa [Category.assoc] at this
  sigma {I H} hH := by
    have := small_nerve_ulift (Discrete I)
    have := (hΦ.sigma hH).comp_of_small.{w, w + 1} ψ
    rwa [Category.assoc] at this

/-- The preservation of cell attachments only depends on the equivalence class of a functor. -/
lemma ShapeMarked.PreservesCellAttachments.of_equivalentFunctors [Quasicategory D]
    {Φ Φ' : nerve (ShapeMarked T) ⟶ D} (hΦ : PreservesCellAttachments Φ)
    (h : EquivalentFunctors Φ Φ') : PreservesCellAttachments Φ' where
  span hH hm := (h.comp_left _).isColimitCocone_iff_of_equivalent.1 (hΦ.span hH hm)
  sigma hH := (h.comp_left _).isColimitCocone_iff_of_equivalent.1 (hΦ.sigma hH)

private lemma nerveInverted_comp {C : Type (w + 1)} [Category.{w} C] {Φ : nerve C ⟶ D} (ψ : D ⟶ E)
    {x y : C} {f : x ⟶ y} (h : nerveInverted Φ f) : nerveInverted (Φ ≫ ψ) f :=
  (Edge.isEquivalence_iff_of_edge_eq rfl).1 (h.map ψ)

/-- Equivalent functors invert the same morphisms. -/
lemma EquivalentFunctors.nerveInverted_iff {C : Type (w + 1)} [Category.{w} C] [Quasicategory D]
    {Φ Φ' : nerve C ⟶ D} (h : EquivalentFunctors Φ Φ') {x y : C} (f : x ⟶ y) :
    nerveInverted Φ f ↔ nerveInverted Φ' f :=
  h.isEquivalence_map_iff _

/-- An arrow which is isomorphic to an equivalence is an equivalence. -/
lemma mem_isom_of_nonempty_iso [Quasicategory D] {x y : ((ihom Δ[1]).obj D) _⦋0⦌}
    (h : Nonempty (mk x ≅ mk y)) (hy : y ∈ (isom D).obj (op ⦋0⦌)) :
    x ∈ (isom D).obj (op ⦋0⦌) := by
  have h' : EquivalentFunctors (ihomObj₀Equiv _ D x) (ihomObj₀Equiv _ D y) := by
    rwa [EquivalentFunctors, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [mem_isom_obj_zero_iff] at hy ⊢
  let a : Edge (X := (Δ[1] : SSet.{w + 1})) _ _ :=
    Edge.mk' (stdSimplex.edge 1 0 1 (Fin.zero_le _))
  have ha (z : ((ihom Δ[1]).obj D) _⦋0⦌) : (a.map (ihomObj₀Equiv _ D z)).IsEquivalence ↔
      (Edge.mk' ((ihomObj₀Equiv _ D z).app _
        (stdSimplex.edge 1 0 1 (Fin.zero_le _)))).IsEquivalence :=
    Edge.isEquivalence_iff_of_edge_eq rfl
  exact (ha x).1 ((h'.isEquivalence_map_iff a).2 ((ha y).2 hy))

/-- The values of equivalent functors are equivalent. -/
lemma EquivalentFunctors.nonempty_iso_app {X : SSet.{w + 1}} [Quasicategory D] {f g : X ⟶ D}
    (h : EquivalentFunctors f g) (x : X _⦋0⦌) : Nonempty (mk (f.app _ x) ≅ mk (g.app _ x)) := by
  obtain ⟨a, ha⟩ := iff_exists_edge.1 h
  have := nonempty_iso_mk_iff.2 ⟨_, ha.map (evalAt x D)⟩
  rwa [evalAt_app_ihomObj₀Equiv_symm, evalAt_app_ihomObj₀Equiv_symm] at this

namespace InvertsRexRelations

/-- The relations are stable under functors that preserve small colimits. -/
lemma comp [Quasicategory D] [Quasicategory E] {Φ : nerve (ShapeMarked T) ⟶ D}
    (hΦ : InvertsRexRelations e e₀ Φ) (ψ : D ⟶ E) [PreservesColimitsOfSize.{w, w + 1} ψ] :
    InvertsRexRelations e e₀ (Φ ≫ ψ) where
  preservesCellAttachments := hΦ.preservesCellAttachments.comp ψ
  cylinder A v := nerveInverted_comp ψ (hΦ.cylinder A v)
  point := nerveInverted_comp ψ hΦ.point
  closure i := nerveInverted_comp ψ (hΦ.closure i)
  cellular q hq := nerveInverted_comp ψ (hΦ.cellular q hq)

/-- The relations only depend on the equivalence class of a functor. -/
lemma of_equivalentFunctors [Quasicategory D] {Φ Φ' : nerve (ShapeMarked T) ⟶ D}
    (hΦ : InvertsRexRelations e e₀ Φ) (h : EquivalentFunctors Φ Φ') :
    InvertsRexRelations e e₀ Φ' where
  preservesCellAttachments := hΦ.preservesCellAttachments.of_equivalentFunctors h
  cylinder A v := (h.nerveInverted_iff _).1 (hΦ.cylinder A v)
  point := (h.nerveInverted_iff _).1 hΦ.point
  closure i := (h.nerveInverted_iff _).1 (hΦ.closure i)
  cellular q hq := (h.nerveInverted_iff _).1 (hΦ.cellular q hq)

/-- The relations hold for a functor to a quasicategory of functors if they hold pointwise. -/
lemma of_forall_evalAt [Quasicategory D] {S : SSet.{w + 1}}
    {Θ : nerve (ShapeMarked T) ⟶ (ihom S).obj D}
    (h : ∀ s : S _⦋0⦌, InvertsRexRelations e e₀ (Θ ≫ evalAt s D)) :
    InvertsRexRelations e e₀ Θ := by
  have key {A B : ShapeMarked T} (q : A ⟶ B) (hq : ∀ s, nerveInverted (Θ ≫ evalAt s D) q) :
      nerveInverted Θ q :=
    (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun s ↦
      (Edge.isEquivalence_iff_of_edge_eq rfl).1 (hq s)
  exact
  { preservesCellAttachments :=
      { span hH hm := isColimitCocone_of_forall_evalAt _ fun s ↦ by
          rw [Category.assoc]
          exact (h s).preservesCellAttachments.span hH hm
        sigma hH := isColimitCocone_of_forall_evalAt _ fun s ↦ by
          rw [Category.assoc]
          exact (h s).preservesCellAttachments.sigma hH }
    cylinder A v := key _ fun s ↦ (h s).cylinder A v
    point := key _ fun s ↦ (h s).point
    closure i := key _ fun s ↦ (h s).closure i
    cellular q hq := key _ fun s ↦ (h s).cellular q hq }

variable [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)
  {P : ShapeMarked T ⥤ ShapeMarked T} (η : 𝟭 _ ⟶ P)
  (hP : ∀ A, HasColimitExtensions e (P.obj A)) (hη : ∀ A, IsColimitCellular e (η.app A))
  (hP' : ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
    PreservesColimitsOfShape J P)
  (hΓ : InvertsRexRelations e e₀ (replacementToRex e hκ hK
    ((saturated e).lift P fun A ↦ (hP A).saturated)))
  (k : K i₀ ≅ Δ[0])

include hη hP' hΓ k in
/-- **Retracts from the relations.** Let `R` be the extension of a functor `Φ` that inverts the
relations of `Rex_κ`. If `ψ` preserves small colimits and `Φ ≫ ψ` agrees with the canonical functor
to `Rex_κ` on finite simplicial sets, naturally on all of the source, then `R ≫ ψ` is an
equivalence. -/
theorem isCategoricalEquivalence_comp [Quasicategory D] {Φ : nerve (ShapeMarked T) ⟶ D}
    (hΦ : InvertsRexRelations e e₀ Φ) {R : RexCardinal.{w, w} κ ⟶ D}
    (hR : EquivalentFunctors (TauCeti.SSet.lastVertexMap.app (RexCardinal.{w, w} κ) ≫ R)
        (nerveMapHetero.{0, w, w + 1} ((rexMarking e hK).model e₀) ≫ Φ))
    {ψ : D ⟶ RexCardinal.{w, w} κ} [PreservesColimitsOfSize.{w, w + 1} ψ]
    (Θ : nerve (ShapeMarked T) ⟶ (ihom Δ[1]).obj (RexCardinal.{w, w} κ))
    (h₀ : EquivalentFunctors (Φ ≫ ψ) (Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) _))
    (h₁ : Θ ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) _ =
      replacementToRex e hκ hK ((saturated e).lift P fun A ↦ (hP A).saturated))
    (hΘ : ∀ (A : SSet.{w}) [A.Finite], Θ.app (op ⦋0⦌) (nerveEquiv.symm (.unmarked T A)) ∈
      (isom (RexCardinal.{w, w} κ)).obj (op ⦋0⦌)) :
    IsCategoricalEquivalence (X := ⟨RexCardinal.{w, w} κ, inferInstance⟩)
      (Y := ⟨RexCardinal.{w, w} κ, inferInstance⟩) (ObjectProperty.homMk (R ≫ ψ)) := by
  let L := (saturated e).lift P fun A ↦ (hP A).saturated
  let η' : 𝟭 _ ⟶ L ⋙ (saturated e).ι := η
  have := hasColimitsOfSize_rexCardinal.{w, w} (κ := κ) hκ
  have hΘr : InvertsRexRelations e e₀ Θ := .of_forall_evalAt fun s ↦ by
    obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases s
    · exact (hΦ.comp ψ).of_equivalentFunctors h₀
    · exact h₁.symm ▸ hΓ
  obtain ⟨V, hV, hV', _⟩ := hΘr.exists_extension hκ hK k
  -- The source and the target of the extension.
  have hV₀ : EquivalentFunctors (R ≫ ψ) (V ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) _) :=
    .of_lastVertexMap_comp ((hR.comp_right ψ).trans (.trans (h₀.comp_left
      (nerveMapHetero.{0, w, w + 1} ((rexMarking e hK).model e₀)))
        (hV'.comp_right (evalAt (stdSimplex.obj₀Equiv.symm 0) _)).symm))
  have hV₁ : IsCategoricalEquivalence (X := ⟨RexCardinal.{w, w} κ, inferInstance⟩)
      (Y := ⟨RexCardinal.{w, w} κ, inferInstance⟩)
      (ObjectProperty.homMk (V ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) _)) := by
    refine isCategoricalEquivalence_of_extension_replacementToRex e hκ hK η' hη ?_
    refine (hV.comp_right (evalAt (stdSimplex.obj₀Equiv.symm 1) _)).trans (.of_eq ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)
  have hV₂ (x) : V.app (op ⦋0⦌) x ∈ (isom (RexCardinal.{w, w} κ)).obj (op ⦋0⦌) := by
    refine prop_rexCardinal_of_finite.{w, w} e hκ hK η hP hη hP' (Q := fun x ↦
      V.app (op ⦋0⦌) x ∈ (isom (RexCardinal.{w, w} κ)).obj (op ⦋0⦌)) ?_ ?_ ?_ x
    · exact fun x y ⟨i⟩ hy ↦ mem_isom_of_nonempty_iso ⟨(mapHomotopyCategory V).mapIso i⟩ hy
    · intro A _
      refine mem_isom_of_nonempty_iso ?_ (hΘ A)
      have hx : (replacementToRex e hκ hK L).app (op ⦋0⦌) (nerveEquiv.symm (.unmarked T A)) =
          saturatedVertex e hκ hK (L.obj (.unmarked T A)) := by
        rw [replacementToRex_eq]
        exact (congrArg ((fromNerve _).app _) (nerveMap_app_nerveEquiv_symm
          (L ⋙ saturatedToRex e hκ hK) _)).trans (vertexEquiv_symm_apply _ _).symm
      exact hx ▸ (hΘr.equivalentFunctors_replacementToRex_comp hκ hK k hV η' hη).nonempty_iso_app
        (nerveEquiv.symm (.unmarked T A))
    · intro L _ p c hp hc
      have := mem_isom_of_forall_isColimit ((coslice.map (𝟙 _) V (Category.id_comp _)).app _ c)
        (fun i ↦ ?_) hp
      · rwa [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, coslice.map_π] at this
      · exact PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} (evalAt i _)
          (Category.id_comp _) (PreservesColimitsOfSize.isColimit_map_of_small.{w, w + 1} V
            (Category.id_comp _) hc)
  obtain ⟨a, ha⟩ := EquivalentFunctors.iff_exists_edge.1
    (hV₀.trans (equivalentFunctors_evalAt_of_forall_mem_isom V hV₂)).symm
  exact hV₁.of_isEquivalence a ha

end InvertsRexRelations

end SSet
