/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
public import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Op
import TauCeti.AlgebraicTopology.Quasicategory.Final.Adjunction
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Representatives
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Identity
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.Op
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.Small
import TauCeti.AlgebraicTopology.Quasicategory.SmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.SmallModel
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.OfEdge

/-!
# Terminal vertices from small weakly terminal families

Let `E` be a locally small quasicategory with small colimits. If there is a small set `S` of
vertices such that every vertex of `E` has an edge to a member of `S`, then `E` has a terminal
vertex (`SSet.exists_isTerminalVertex_of_weaklyTerminal`). Dually, a locally small quasicategory
with small limits and a small weakly initial family has an initial vertex
(`SSet.exists_isInitialVertex_of_weaklyInitial`). It suffices that `E` is generated under limits,
of diagrams of arbitrary size, by an essentially small full subcategory: a limit of the inclusion of
this subcategory is weakly initial (`SSet.exists_isInitialVertex_of_generators`). Dually, `E` has a
terminal vertex if it is generated under colimits by such a subcategory
(`SSet.exists_isTerminalVertex_of_generators`).

This is the general form of Freyd's initial object theorem. The colimit of a small diagram in `E`
has an edge to a member of `S`, so the diagram has a cocone with apex in `S`. Hence the inclusion of
the full subcategory `E_S` on `S` is final. Since `E_S` is locally small with a small set of
vertices, there is a categorical equivalence from a small simplicial set to it. Categorical
equivalences are final as well, so the identity diagram of `E` has the same colimit as a small
diagram, and the apex of this colimit is terminal.

## References

* J. Lurie, *Higher Topos Theory*, §5.5.2.
-/

public section

universe w u

open CategoryTheory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- The apex of the cone in `Cᵒᵖ` opposite to a cocone in `C`. -/
lemma coslice.π_app_opSliceIso {C K : SSet.{u}} {p : K ⟶ C} (c : (coslice p) _⦋0⦌) :
    (slice.π (opFunctor.map p)).app _
      ((slice (opFunctor.map p)).opObjEquiv ((opSliceIso p).hom.app _ c)) =
        C.opObjEquiv.symm ((π p).app _ c) := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (opSliceIso_inv_comp_π p) (op ⦋0⦌))
    ((opSliceIso p).hom.app _ c)
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply] at this
  rw [this]
  rfl

/-- Cocones can be pushed forward along an edge starting at their apex. -/
private lemma coslice.exists_π_app_eq_of_edge {E K : SSet.{u}} [E.Quasicategory] {p : K ⟶ E}
    (c : (coslice p) _⦋0⦌) {x s : E _⦋0⦌} (hc : (π p).app _ c = x) (e : E.Edge x s) :
    ∃ c' : (coslice p) _⦋0⦌, (π p).app _ c' = s := by
  subst hc
  obtain ⟨b, hb, hb'⟩ := join.exists_extension_map_id_ι₀ (objEquiv c).val
    (snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e.edge) (by
      rw [Edge.ι₀_snd_yonedaEquiv_symm_edge, ← yonedaEquiv_symm_zero, Equiv.eq_symm_apply, π_app])
  refine ⟨objEquiv.symm ⟨join.map (𝟙 _) ι₁ ≫ b, ?_⟩, ?_⟩
  · rw [join.inl_map_assoc, Category.id_comp, ← (objEquiv c).property, ← hb, join.inl_map_assoc,
      Category.id_comp]
  · rw [π_app, Equiv.apply_symm_apply, join.inr_map_assoc, hb', Edge.ι₁_snd_yonedaEquiv_symm_edge,
      yonedaEquiv_const]

variable (E : SSet.{max w u}) [E.Quasicategory] [IsLocallySmall.{w} E]

/-- **A locally small quasicategory with small colimits and a small weakly terminal family of
vertices has a terminal vertex.** -/
theorem exists_isTerminalVertex_of_weaklyTerminal [HasColimitsOfSize.{w, u} E]
    (S : Set (E _⦋0⦌)) [Small.{w} S] (hS : ∀ x, ∃ s ∈ S, Nonempty (E.Edge x s)) :
    ∃ x, E.IsTerminalVertex x := by
  let F := E.fullEnhancedSubcategory (· ∈ S)
  have hF : IsFinal F.ι := isFinal_fullEnhancedSubcategory_ι.{w} fun K _ p ↦ by
    obtain ⟨c, -⟩ := HasColimitsOfSize.exists_isColimit_of_small.{w, u} p
    obtain ⟨s, hs, ⟨e⟩⟩ := hS ((coslice.π p).app _ c)
    obtain ⟨c', hc'⟩ := coslice.exists_π_app_eq_of_edge c rfl e
    exact ⟨c', hc' ▸ hs⟩
  have : Small.{w} ((F : SSet.{max w u}) _⦋0⦌) :=
    small_of_surjective (α := S) (f := fun x ↦
      ⟨x.val, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 x.property⟩) fun x ↦
        ⟨⟨x.val, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property⟩, rfl⟩
  obtain ⟨K, _, _, hK⟩ := exists_small_isCategoricalEquivalence_ι.{w} (F : SSet.{max w u})
  apply exists_isTerminalVertex_of_isColimit_id
  rw [← coslice.exists_isColimit_iff_of_isFinal hF (r := F.ι) (by simp),
    ← coslice.exists_isColimit_iff_of_isFinal hK.isFinal (r := K.ι ≫ F.ι) (by simp)]
  exact HasColimitsOfSize.exists_isColimit_of_small.{w, u} _

/-- **A locally small quasicategory with small limits and a small weakly initial family of
vertices has an initial vertex.** -/
theorem exists_isInitialVertex_of_weaklyInitial [HasLimitsOfSize.{w, u} E]
    (S : Set (E _⦋0⦌)) [Small.{w} S] (hS : ∀ x, ∃ s ∈ S, Nonempty (E.Edge s x)) :
    ∃ x, E.IsInitialVertex x := by
  have : HasColimitsOfSize.{w, u} E.op := hasColimitsOfSize_op_iff.2 inferInstance
  have : Small.{w} (E.opObjEquiv ⁻¹' S) :=
    small_of_injective (E.opObjEquiv.injective.restrictPreimage S)
  obtain ⟨x, hx⟩ := exists_isTerminalVertex_of_weaklyTerminal.{w, u} E.op
    (E.opObjEquiv ⁻¹' S) fun x ↦ by
      obtain ⟨s, hs, ⟨e⟩⟩ := hS (E.opObjEquiv x)
      exact ⟨E.opObjEquiv.symm s, by simpa using hs, ⟨by simpa using e.op⟩⟩
  exact ⟨E.opObjEquiv x, by rwa [isInitialVertex_iff_isTerminalVertex_op, Equiv.symm_apply_apply]⟩

/-- **A locally small quasicategory with small limits which is generated under limits by an
essentially small full subcategory has an initial vertex.** The full subcategory is given by a
predicate `P`, and `S` contains representatives of its equivalence classes. Every vertex has to
receive an edge from the apex of some limit cone over a diagram with values in `P`. -/
theorem exists_isInitialVertex_of_generators [HasLimitsOfSize.{w, u} E] (P : E _⦋0⦌ → Prop)
    (S : Set (E _⦋0⦌)) [Small.{w} S]
    (hS : ∀ x, P x → ∃ s ∈ S, P s ∧ ∃ e : E.Edge x s, e.IsEquivalence)
    (h : ∀ x, ∃ (K : SSet.{max w u}) (p : K ⟶ E) (c : (slice p) _⦋0⦌), (∀ k, P (p.app _ k)) ∧
      slice.IsLimit p c ∧ Nonempty (E.Edge ((slice.π p).app _ c) x)) :
    ∃ x, E.IsInitialVertex x := by
  let F := E.fullEnhancedSubcategory P
  let F' := (F : SSet.{max w u}).fullEnhancedSubcategory (·.val ∈ S)
  -- The inclusion of `F` has a limit, since `F` is equivalent to a small simplicial set `K`.
  have hF' : QCat.IsCategoricalEquivalence (X := ⟨F', inferInstance⟩) (Y := ⟨F, inferInstance⟩)
      (ObjectProperty.homMk F'.ι) :=
    QCat.isCategoricalEquivalence_fullEnhancedSubcategory_ι _ fun x ↦ by
      obtain ⟨s, hs, hP, e, he⟩ := hS x.val
        ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property)
      let y : (F : SSet.{max w u}) _⦋0⦌ :=
        ⟨s, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hP⟩
      let e' : (F : SSet.{max w u}).Edge x y :=
        .mk ⟨e.edge, (Edge.mem_fullEnhancedSubcategory_obj_iff P e).2
          ⟨(mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 x.property, hP⟩⟩
          (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
      exact ⟨y, hs, e', (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P e').1
        ((Edge.isEquivalence_iff_of_edge_eq rfl).1 he)⟩
  have : Small.{w} ((F' : SSet.{max w u}) _⦋0⦌) :=
    small_of_injective (β := S) (f := fun x ↦
      ⟨x.val.val,
        (mem_fullEnhancedSubcategory_obj_zero_iff (X := (F : SSet.{max w u})) _ _).1
          x.property⟩) fun x y hxy ↦ by
        have hxy' : x.val.val = y.val.val := congrArg (fun s : S ↦ s.val) hxy
        have hxy'' : x.val = y.val := Subtype.ext hxy'
        exact Subtype.ext hxy''
  obtain ⟨K, _, _, hK⟩ := exists_small_isCategoricalEquivalence_ι.{w} (F' : SSet.{max w u})
  obtain ⟨t, -⟩ : ∃ c, slice.IsLimit F.ι c := by
    rw [← slice.exists_isLimit_iff_of_isFinal_op hF'.isFinal_op (r := F'.ι ≫ F.ι) (by simp),
      ← slice.exists_isLimit_iff_of_isFinal_op hK.isFinal_op (r := K.ι ≫ F'.ι ≫ F.ι) (by simp)]
    exact HasLimitsOfSize.exists_isLimit_of_small.{w, u} _
  -- The apex of a limit cone over a diagram in `F` receives an edge from the apex of `t`.
  refine exists_isInitialVertex_of_weaklyInitial.{w, u} E {(slice.π _).app _ t} fun x ↦
    ⟨_, rfl, ?_⟩
  obtain ⟨L, p, c, hp, hc, ⟨e⟩⟩ := h x
  let r : L ⟶ (F : SSet.{max w u}) :=
    Subcomplex.lift p ((range_le_fullEnhancedSubcategory_iff _ _).2 hp)
  have hr : r ≫ F.ι ≫ 𝟙 E = p := by rw [Category.comp_id, Subcomplex.lift_ι]
  obtain ⟨d⟩ := hc.nonempty_edge ((slice.map r (𝟙 E) hr).app _ t)
  have hd : (slice.π p).app _ ((slice.map r (𝟙 E) hr).app _ t) = (slice.π F.ι).app _ t := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, slice.map_π, Category.comp_id]
  obtain ⟨g, -⟩ := Edge.exists_compStruct ((d.map (slice.π p)).ofEq hd rfl) e
  exact ⟨g⟩

/-- **A locally small quasicategory with small colimits which is generated under colimits by an
essentially small full subcategory has a terminal vertex.** The full subcategory is given by a
predicate `P`, and `S` contains representatives of its equivalence classes. Every vertex has to
map to the apex of some colimit cocone under a diagram with values in `P`. -/
theorem exists_isTerminalVertex_of_generators [HasColimitsOfSize.{w, u} E] (P : E _⦋0⦌ → Prop)
    (S : Set (E _⦋0⦌)) [Small.{w} S]
    (hS : ∀ x, P x → ∃ s ∈ S, P s ∧ ∃ e : E.Edge x s, e.IsEquivalence)
    (h : ∀ x, ∃ (K : SSet.{max w u}) (p : K ⟶ E) (c : (coslice p) _⦋0⦌),
      (∀ k, P (p.app _ k)) ∧ coslice.IsColimit p c ∧
        Nonempty (E.Edge x ((coslice.π p).app _ c))) :
    ∃ x, E.IsTerminalVertex x := by
  have : HasLimitsOfSize.{w, u} E.op := hasLimitsOfSize_op_iff.2 inferInstance
  have : Small.{w} (E.opObjEquiv ⁻¹' S) :=
    small_of_injective (E.opObjEquiv.injective.restrictPreimage S)
  obtain ⟨x, hx⟩ := exists_isInitialVertex_of_generators.{w, u} E.op (fun x ↦ P (E.opObjEquiv x))
    (E.opObjEquiv ⁻¹' S) (fun x hx ↦ by
      obtain ⟨s, hs, hP, e, he⟩ := hS _ hx
      refine ⟨E.opObjEquiv.symm s, by simpa using hs, by simpa using hP, ?_⟩
      exact ⟨(Edge.opEquiv he.invStruct.inv).ofEq (by simp) rfl, by
        rw [Edge.isEquivalence_ofEq_iff, Edge.isEquivalence_opEquiv_iff]
        exact he.invStruct.invStructInv.isEquivalence⟩) fun x ↦ by
      obtain ⟨K, p, c, hp, hc, ⟨e⟩⟩ := h (E.opObjEquiv x)
      refine ⟨K.op, opFunctor.map p, _, fun k ↦ hp (K.opObjEquiv k),
        (coslice.isColimit_iff_isLimit_op c).1 hc, ⟨?_⟩⟩
      exact (Edge.opEquiv e).ofEq (coslice.π_app_opSliceIso c).symm (by simp)
  exact ⟨E.opObjEquiv x, by rwa [← isInitialVertex_op_iff, Equiv.symm_apply_apply]⟩

end SSet
