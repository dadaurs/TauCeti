/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Retract
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.CoproductRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyEvaluation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalProduct
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.StrictModel
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.CategoryTheory.Category.Pointed.MarkedDecomposition

/-!
# CoCartesian lifts of modules without action

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. The functors on the category
`Fin_* × {false < true}`, included in `MarkedFinPointed` by the functor `linear`, consist of a
commutative algebra `A` and an object `M`, without an action of `A` on `M`. We show that every map
of algebras `A ⟶ A'` lifts to such objects, with coCartesian component on `M`, and that the lifts
with this property are coCartesian.

## Main results

* `SSet.moduleFamily.isCoCartesian_restr_nullShape`: an edge is coCartesian for the projection to
  algebras if its component on `M` is coCartesian.
* `SSet.moduleFamily.exists_edge_restr_nullShape_eq`: the existence of such lifts.
* `SSet.moduleFamily.isCategoricalEquivalence_evalFiber`: over a fixed algebra, the objects without
  action are the objects of the underlying quasicategory.

## References

* J. Lurie, *Higher Algebra*, §3.4.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite TauCeti TauCeti.MarkedFinPointed

namespace SSet

namespace Edge

variable {X Y S : SSet.{u}}

/-- If a composite `f ≫ g` is coCartesian and `g` is an equivalence, then `f` is coCartesian. -/
lemma IsCoCartesian.left_of_compStruct [Quasicategory S] {p : X ⟶ S} [InnerFibration p]
    {x y z : X _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z} (hh : h.IsCoCartesian p)
    (hg : g.IsEquivalence) (c : CompStruct f g h) : f.IsCoCartesian p := by
  have := quasicategory_of_innerFibration p
  obtain ⟨k, c', -⟩ := ((isEquivalence_iff_isCoCartesian g (stdSimplex.isTerminalObj₀.from X)
    stdSimplex.isTerminalObj₀).1 hg).exists_compStruct (Edge.id y)
    (yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hk : k.IsEquivalence := CompStruct.isEquivalence₁₂ c' hg (isEquivalence_id y)
  exact hh.of_compStruct (hk.isCoCartesian p) (Edge.assoc c c' (.compId f))

/-- An edge whose image under a map with a retraction is coCartesian is coCartesian. -/
lemma IsCoCartesian.of_retract {p : X ⟶ S} {p' : Y ⟶ S} (s : X ⟶ Y) (r : Y ⟶ X)
    (hsr : s ≫ r = 𝟙 X) (hs : s ≫ p' = p) (hr : r ≫ p = p') {x y : X _⦋0⦌} {e : Edge x y}
    (he : (e.map s).IsCoCartesian p') : e.IsCoCartesian p := by
  refine isCoCartesian_of_hornFilling_zero e p fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨σ, hσ, hσ'⟩ := he.exists_lift_horn_zero (σ₀ ≫ s) (congrArg (s.app _) hσ₀) τ
    (by rw [Category.assoc, hs, hτ])
  exact ⟨σ ≫ r, by rw [reassoc_of% hσ, hsr, Category.comp_id], by rw [Category.assoc, hr, hσ']⟩

end Edge

namespace moduleFamily

/-- The set of the two corners of the square. -/
private abbrev D : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The square. -/
private abbrev Q : Type u := ULift.{u} Bool × ULift.{u} Bool

private abbrev Z : SSet.{u} := nerve FinPointed.{u}

/-- The nerve of the functor `square`, as a map on the product. -/
private noncomputable def σ : Z.{u} ⊗ nerve Q.{u} ⟶ nerve (FinPointed.{u} × ULift.{u} Bool) where
  app _ := ↾fun p ↦ p.1.prod' p.2 ⋙ square

/-- The inclusion of the side `Fin_* × [1] × {0}`. -/
private noncomputable def ρ : nerve (FinPointed.{u} × ULift.{u} Bool) ⟶ Z.{u} ⊗ nerve Q.{u} where
  app _ := ↾fun F ↦ (F ⋙ CategoryTheory.Prod.fst _ _,
    F ⋙ CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.sectL (ULift.{u} Bool) (ULift.up false))

private lemma ρ_σ : ρ.{u} ≫ σ = 𝟙 _ := by
  rfl

private abbrev v (i : ULift.{u} Bool) : (nerve Q.{u}) _⦋0⦌ := nerveEquiv.symm (corner i)

private noncomputable abbrev side (i : ULift.{u} Bool) : Z.{u} ⟶ Z ⊗ D :=
  lift (𝟙 _) { app _ := ↾fun _ ↦ i }

private lemma side_σ : side (.up true) ≫ Z.{u} ◁ points v ≫ σ = nerveMap nullShape := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine (congrArg (fun y ↦ (σ.app n (x, y) : (nerve _).obj n)) (points_app v n _)).trans ?_
  rfl

/-- The marked edges of `Fin_* × [1] × [1]`. -/
private noncomputable def M : Set ((Z.{u} ⊗ nerve Q.{u} : SSet.{u}) _⦋1⦌) :=
  {e | (ComposableArrows.hom e.1).IsInert ∨ ComposableArrows.right e.2 = corner (.up false)}

private noncomputable def M' : Set ((Z.{u} ⊗ D.{u} : SSet.{u}) _⦋1⦌) :=
  {e | (ComposableArrows.hom e.1).IsInert ∨ e.2 = .up false}

private lemma σ_mem {e : (Z.{u} ⊗ nerve Q.{u} : SSet.{u}) _⦋1⦌} (he : e ∈ M) :
    σ.app _ e ∈ inertEdges linear.{u} := by
  refine (isInert_linear_map_iff _).2 (FinPointed.isInert_collapse_map _ ?_)
  exact he.imp id fun h ↦ congrArg (fun x : Q.{u} ↦ x.2.down) h

private lemma ρ_mem {e : (nerve (FinPointed.{u} × ULift.{u} Bool)) _⦋1⦌}
    (he : e ∈ inertEdges linear.{u}) : ρ.app _ e ∈ M :=
  .inl ((isInert_linear_map_iff _).1 he)

private lemma points_mem {e : (Z.{u} ⊗ D.{u} : SSet.{u}) _⦋1⦌} (he : e ∈ M') :
    (Z ◁ points v).app _ e ∈ M := by
  refine he.imp id fun h ↦ ?_
  obtain ⟨a, i⟩ := e
  obtain rfl : i = _ := h
  exact congrArg ComposableArrows.right (points_app v (op ⦋1⦌) _)

private lemma side_mem {e : (nerve FinPointed.{u}) _⦋1⦌}
    (he : e ∈ inertEdges (nullShape ⋙ linear.{u})) : (side (.up true)).app _ e ∈ M' :=
  .inl ((isInert_linear_map_iff _).1 he)

/-- The two sides exhibit `Fin_* × {0, 1}` as a coproduct. -/
private noncomputable def isColimitSide :
    IsColimit (BinaryCofan.mk (side.{u} (.up true)) (side (.up false))) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦
      { app n := ↾fun x ↦ bif x.2.down then f.app n x.1 else g.app n x.1
        naturality n m a := by
          ext ⟨x, ⟨_ | _⟩⟩
          · exact ConcreteCategory.congr_hom (g.naturality a) x
          · exact ConcreteCategory.congr_hom (f.naturality a) x })
    (fun f g ↦ rfl) (fun f g ↦ rfl) fun f g m hf hg ↦ by
      refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ ?_)
      rintro ⟨x, ⟨_ | _⟩⟩
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hg n) x
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hf n) x

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u}) [SymmetricMonoidal q]

/-- Restriction to the two corners is a trivial fibration. -/
private lemma rlp_restr_corners : (monomorphisms SSet.{u}).rlp
    (markedFamily.restr q (f := σ ▷ Z ≫ moduleShape linear) (Z ◁ points v) rfl
      fun _ h ↦ points_mem h) := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  have hx : IsInitial ((.up false, .up false) : Q.{u}) :=
    IsInitial.ofUniqueHom (fun x ↦ (homOfLE (Bool.false_le x.1.down),
      homOfLE (Bool.false_le x.2.down))) fun _ _ ↦
        Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine markedFamily.rlp_restr_whiskerLeft_points hx.nerveContraction.h hx.nerveContraction.h₀
    hx.nerveContraction.h₁ hx.lift_const_nerveContraction_h
    (nerveEquiv.symm.injective.comp corner_injective) (fun i ↦ nerve.edgeMk (toCorner i))
    (fun a z ↦ ?_) (fun a k k' e ↦ ?_) (fun _ h ↦ points_mem h) fun a a' g k k' e he ↦ ?_
  · obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective z
    have h := hq.isSegalAlong_of_isInert (split n m) (isInert_split n m) (existsUnique_split n m)
    refine h.congr ?_ fun i ↦ ?_
    · exact nerveEquiv.injective rfl
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact split_eq n m i
  · refine .inl ?_
    have : ComposableArrows.hom ((Edge.id a).edge : (nerve FinPointed.{u}) _⦋1⦌) = 𝟙 _ :=
      a.map_id _
    exact this ▸ (FinPointed.inert_iff _).1 (FinPointed.inert.id_mem _)
  · refine he.elim (fun h ↦ .inr fun i ↦ .inl h) fun h ↦ .inl ⟨.up false, ?_, .inr rfl⟩
    exact nerveEquiv.injective ((nerve.right_edge e).symm.trans h)

/-- The family of functors on `Fin_* × [1] × [1]`. -/
private noncomputable abbrev Y : SSet.{u} := markedFamily q (σ ▷ Z ≫ moduleShape linear) M

private noncomputable abbrev toY : moduleFamily q linear.{u} ⟶ Y q :=
  markedFamily.restr q σ rfl fun _ h ↦ σ_mem h

private noncomputable abbrev fromY : Y q ⟶ moduleFamily q linear.{u} :=
  markedFamily.restr q ρ rfl fun _ h ↦ ρ_mem h

private noncomputable abbrev toCorners : Y q ⟶
    markedFamily q ((Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫ moduleShape linear.{u}) M' :=
  markedFamily.restr q (Z ◁ points v) rfl fun _ h ↦ points_mem h

private lemma shape_side : moduleShape (nullShape ⋙ linear.{u}) =
    side (.up true) ▷ Z ≫ (Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫ moduleShape linear := by
  rw [moduleShape_comp, ← side_σ, comp_whiskerRight, comp_whiskerRight, Category.assoc,
    Category.assoc]

private noncomputable abbrev toSide :
    markedFamily q ((Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫ moduleShape linear.{u}) M' ⟶
      moduleFamily q (nullShape ⋙ linear.{u}) :=
  markedFamily.restr q (side (.up true)) shape_side fun _ h ↦ side_mem h

omit [SymmetricMonoidal q] in
private lemma toY_fromY : toY q ≫ fromY q = 𝟙 _ := by
  exact (markedFamily.restr_restr (j'' := 𝟙 _) _ _ ρ_σ rfl rfl rfl _ _ fun _ h ↦ h).trans
    (markedFamily.restr_id _ _)

private lemma side_points_mem {e : (nerve FinPointed.{u}) _⦋1⦌}
    (he : e ∈ inertEdges (nullShape ⋙ linear.{u})) :
    (side (.up true) ≫ Z ◁ points v).app _ e ∈ M :=
  points_mem (side_mem he)

omit [SymmetricMonoidal q] in
private lemma toCorners_toSide : toCorners q ≫ toSide q =
    markedFamily.restr q (side (.up true) ≫ Z ◁ points v) (by
      rw [shape_side, comp_whiskerRight, Category.assoc]) fun _ h ↦ side_points_mem h :=
  markedFamily.restr_restr _ _ rfl _ _ _ _ _ _

omit [SymmetricMonoidal q] in
private lemma toY_toSide : toY q ≫ toCorners q ≫ toSide q = restr q nullShape linear := by
  rw [toCorners_toSide]
  exact markedFamily.restr_restr _ _ ((Category.assoc _ _ _).trans side_σ) _ _ _ _ _ _

omit [SymmetricMonoidal q] in
private lemma fromY_restr : fromY q ≫ restr q nullShape linear = toCorners q ≫ toSide q := by
  rw [toCorners_toSide]
  refine markedFamily.restr_restr _ _ ?_ _ _ _ _ _ _
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine .trans ?_ (congrArg (fun y ↦ ((x, y) : (Z.{u} ⊗ nerve Q.{u} : SSet.{u}).obj n))
    (points_app v n (ULift.up true))).symm
  rfl

/-- The evaluation of a functor on `Fin_* × {false < true}` at the module object. -/
noncomputable abbrev evalMod : moduleFamily q linear.{u} ⟶ X :=
  markedFamily.ι q _ _ ≫ ihomFamily.evalAt q (moduleShape linear)
    (nerveEquiv.symm (.mk 0, .up false))

omit [SymmetricMonoidal q] in
private lemma toCorners_evalAt (k : Z.{u} _⦋0⦌) : toY q ≫ toCorners q ≫ markedFamily.ι q _ _ ≫
    ihomFamily.evalAt q _ ((side (.up false)).app _ k) = evalMod q := by
  rw [markedFamily.restr_evalAt, markedFamily.restr_evalAt]
  refine congrArg (fun x ↦ markedFamily.ι q _ _ ≫ ihomFamily.evalAt q (moduleShape linear) x) ?_
  exact (congrArg (fun y ↦ σ.app _ (k, y)) (points_app_zero v (ULift.up false))).trans
    (nerveEquiv.injective rfl)

/-- **CoCartesian maps of modules without action.** An edge is coCartesian for the projection to
algebras if its component on the module object is coCartesian. -/
theorem isCoCartesian_restr_nullShape {G G' : (moduleFamily q linear.{u}) _⦋0⦌} (φ : Edge G G')
    (hφ : (φ.map (evalMod q)).IsCoCartesian q) : φ.IsCoCartesian (restr q nullShape linear) := by
  refine .of_retract (toY q) (fromY q) (toY_fromY q) (toY_toSide q) (fromY_restr q) ?_
  refine (Edge.isCoCartesian_of_rlp (rlp_restr_corners q) _).comp
    (markedFamily.isCoCartesian_restr_of_isColimit isColimitSide _ shape_side
      (fun _ h ↦ side_mem h) fun k ↦ hφ.of_edge_eq ?_)
  rw [← toCorners_evalAt q k]
  rfl

/-- The marked edge from `(0, 0, 0)` to `(0, 0, 1)`. -/
private noncomputable abbrev zeroEdge : Edge (X := Z.{u} ⊗ nerve Q.{u})
    (nerveEquiv.symm (.mk 0), nerveEquiv.symm (.up false, .up false))
    (nerveEquiv.symm (.mk 0), v (.up false)) :=
  (Edge.id (X := Z.{u}) (nerveEquiv.symm (.mk 0))).tensor (nerve.edgeMk (toCorner (.up false)))

private lemma isEquivalence_shape_zeroEdge (z : Z.{u} _⦋0⦌) :
    ((zeroEdge.tensor (Edge.id z)).map (σ ▷ Z ≫ moduleShape linear.{u})).IsEquivalence := by
  obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective z
  have := (nerve.isEquivalence_edgeMk_iff _).2 (isIso_split_zero m)
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 this
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact split_eq (.mk 0) m (.up false)

/-- The values at `(0, 0, 0)` and at `(0, 0, 1)` are equivalent. -/
private lemma isCoCartesian_evalAt_zero {H H' : (Y q) _⦋0⦌} (χ : Edge H H')
    (h : (χ.map (markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
      (nerveEquiv.symm (.mk 0), v (.up false)))).IsCoCartesian q) :
    (χ.map (markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
      (nerveEquiv.symm (.mk 0), nerveEquiv.symm (.up false, .up false)))).IsCoCartesian q := by
  have : (nerve FinPointed.{u}).Quasicategory := inferInstance
  let ev := ihomFamily.ev q (σ ▷ Z ≫ moduleShape linear.{u})
  let χ' := χ.map (markedFamily.ι q _ M)
  have hev (x : (Z.{u} ⊗ nerve Q.{u} : SSet.{u}) _⦋0⦌) :
      (χ.map (markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _ x)).edge =
        (((Edge.id x).tensor χ').map ev).edge := by
    rw [ihomFamily.evalAt_eq]
    exact congrArg (ev.app _) (lift_const_id_app_one x _)
  have ha (J : (Y q) _⦋0⦌) : ((zeroEdge.tensor (Edge.id J.val)).map ev).IsCoCartesian q :=
    ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 J.property)
      zeroEdge (.inr rfl)
  have ha' : ((zeroEdge.tensor (Edge.id H'.val)).map ev).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2 ⟨ha H', ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
      (isEquivalence_shape_zeroEdge ((ihomFamily.π q _).app _ H'.val))
    refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (ihomFamily.ev_comp q (σ ▷ Z ≫ moduleShape linear.{u})) _)
      (zeroEdge.tensor (Edge.id H'.val)).edge).symm
    exact congrArg (fun y ↦ (σ ▷ Z ≫ moduleShape linear.{u}).app _ (zeroEdge.edge, y))
      (congrArg Edge.edge (Edge.map_id H'.val (ihomFamily.π q _))).symm
  have h' := (ha H).of_compStruct (h.of_edge_eq (hev _))
    (((Edge.CompStruct.compId zeroEdge).tensor (Edge.CompStruct.idComp χ')).map ev)
  exact (h'.left_of_compStruct ha' (((Edge.CompStruct.idComp zeroEdge).tensor
    (Edge.CompStruct.compId χ')).map ev)).of_edge_eq (hev _).symm

/-- **Existence of coCartesian maps of modules without action.** Every map of algebras lifts to a
map of functors on `Fin_* × {false < true}` with coCartesian component on the module object. -/
theorem exists_edge_restr_nullShape_eq {G : (moduleFamily q linear.{u}) _⦋0⦌}
    {A' : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌}
    (e : Edge ((restr q nullShape linear).app _ G) A') :
    ∃ (G' : (moduleFamily q linear.{u}) _⦋0⦌) (φ : Edge G G'),
      (φ.map (evalMod q)).IsCoCartesian q ∧
        (restr q nullShape linear).app _ φ.edge = e.edge := by
  let e' : Edge ((toSide q).app _ ((toCorners q).app _ ((toY q).app _ G))) A' :=
    Edge.mk e.edge (e.src_eq.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toY_toSide q) _) G).symm) e.tgt_eq
  obtain ⟨H, ψ, hψ, hψe⟩ := markedFamily.exists_edge_restr_eq_of_isColimit isColimitSide shape_side
    (fun _ h ↦ side_mem h) (by
      rintro ⟨g, ⟨_ | _⟩⟩ h
      · exact .inr ⟨g, rfl⟩
      · refine .inl ⟨g, (isInert_linear_map_iff _).2 (h.resolve_right ?_), rfl⟩
        exact fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm) e'
  obtain ⟨H', χ, hχ⟩ := Edge.exists_lift_of_rlp (rlp_restr_corners q) ψ
  refine ⟨_, Edge.mk (χ.map (fromY q)).edge ((χ.map (fromY q)).src_eq.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (toY_fromY q) _) G))
      (χ.map (fromY q)).tgt_eq, ?_, ?_⟩
  · have h₀ := isCoCartesian_evalAt_zero q χ ((hψ (nerveEquiv.symm (.mk 0))).of_edge_eq ?_)
    · refine h₀.of_edge_eq ?_
      have := markedFamily.restr_evalAt (q := q) ρ (f := σ ▷ Z ≫ moduleShape linear.{u}) rfl
        (fun _ h ↦ ρ_mem h) (nerveEquiv.symm (.mk 0, .up false))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app this _) χ.edge).symm
    · rw [Edge.map_edge, ← hχ]
      have := markedFamily.restr_evalAt (q := q) (Z ◁ points v)
        (f := σ ▷ Z ≫ moduleShape linear.{u}) rfl
        (fun _ h ↦ points_mem h) ((side (.up false)).app _ (nerveEquiv.symm (.mk 0)))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app this _) χ.edge).trans ?_
      exact congrArg (fun y ↦ (markedFamily.ι q _ _ ≫ ihomFamily.evalAt q _
        (nerveEquiv.symm (.mk 0), y)).app _ χ.edge) (points_app_zero v (ULift.up false))
  · refine .trans (ConcreteCategory.congr_hom (NatTrans.congr_app (fromY_restr q) _) χ.edge) ?_
    exact (congrArg ((toSide q).app _) hχ).trans hψe

instance {q : X ⟶ nerve FinPointed.{u}} [InnerFibration q] :
    InnerFibration (restr q nullShape linear.{u}) :=
  markedFamily.innerFibration_restr (nerveMap nullShape) (moduleShape_comp nullShape linear) _

section fiber

variable (A : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌)

/-- The vertex of the shape `Fin_* × {false < true}` at which a module without action has its
underlying object. -/
abbrev modVertex : (nerve (FinPointed.{u} × ULift.{u} Bool)) _⦋0⦌ :=
  nerveEquiv.symm (.mk 0, .up false)

private noncomputable abbrev z : (nerve FinPointed.{u}) _⦋0⦌ :=
  (π q (nullShape ⋙ linear.{u})).app _ A

omit [SymmetricMonoidal q] in
private lemma ι_comp_π_of_restr {K : SSet.{u}} {f : K ⊗ Z ⟶ Z} {M : Set (K _⦋1⦌)}
    (r : markedFamily q f M ⟶ moduleFamily q (nullShape ⋙ linear.{u}))
    (hr : r ≫ π q (nullShape ⋙ linear.{u}) = markedFamily.ι q f M ≫ ihomFamily.π q f) :
    (fiber r A).ι ≫ markedFamily.ι q f M ≫ ihomFamily.π q f = const (z q A) := by
  rw [← hr, fiber.ι_comp_assoc, const_comp]

/-- The fibre over an algebra of the evaluation at the module object. -/
noncomputable def evalFiber {b : (nerve FinPointed.{u}) _⦋0⦌}
    (h : (moduleShape linear.{u}).app _ (modVertex,
      (π q (nullShape ⋙ linear.{u})).app _ A) = b) :
    (fiber (restr q nullShape linear.{u}) A : SSet) ⟶ fiber q b :=
  fiber.lift (fiber (restr q nullShape linear.{u}) A).ι _ _
    (ι_comp_π_of_restr q A (restr q nullShape linear.{u})
      ((markedFamily.restr_ι_assoc _ _ _ _).trans
      (congrArg (markedFamily.ι q _ _ ≫ ·) (ihomFamily.restr_π _ _)))) ≫
    markedFamily.fiberEval q (moduleShape linear) (inertEdges linear) _ h

omit [SymmetricMonoidal q] in
@[reassoc]
lemma evalFiber_ι {b : (nerve FinPointed.{u}) _⦋0⦌}
    (h : (moduleShape linear.{u}).app _ (modVertex,
      (π q (nullShape ⋙ linear.{u})).app _ A) = b) :
    evalFiber q A h ≫ (fiber q b).ι = (fiber (restr q nullShape linear.{u}) A).ι ≫ evalMod q := by
  rw [evalFiber, Category.assoc, markedFamily.fiberEval_ι_eq_evalAt, fiber.lift_ι_assoc]

omit [SymmetricMonoidal q] in
private lemma restr_family_π {K' K : SSet.{u}} {f : K ⊗ Z ⟶ Z} {f' : K' ⊗ Z ⟶ Z} (j : K' ⟶ K)
    (h : f' = j ▷ Z ≫ f) {M : Set (K _⦋1⦌)} {M' : Set (K' _⦋1⦌)} (hj : ∀ e ∈ M', j.app _ e ∈ M) :
    markedFamily.restr q j h hj ≫ markedFamily.ι q f' M' ≫ ihomFamily.π q f' =
      markedFamily.ι q f M ≫ ihomFamily.π q f := by
  rw [markedFamily.restr_ι_assoc, ihomFamily.restr_π]

/-- The family of functors on the corner of the module object. -/
private noncomputable abbrev F₂ : SSet.{u} :=
  markedFamily q (side (.up false) ▷ Z ≫ (Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫ moduleShape linear.{u})
    Set.univ

omit [SymmetricMonoidal q] in
private lemma isPullback_side : IsPullback
    (markedFamily.restr q (side (.up false)) (M := M') (M' := Set.univ) rfl fun _ _ ↦ .inr rfl)
    (toSide q) (markedFamily.ι q _ _ ≫ ihomFamily.π q _) (π q (nullShape ⋙ linear.{u})) :=
  markedFamily.isPullback_restr_of_isColimit isColimitSide shape_side rfl _ _ (by
    rintro ⟨g, ⟨_ | _⟩⟩ h
    · exact .inr ⟨g, Set.mem_univ _, rfl⟩
    · refine .inl ⟨g, (isInert_linear_map_iff _).2 (h.resolve_right ?_), rfl⟩
      exact fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm)

private noncomputable abbrev v₀ : Z.{u} _⦋0⦌ := nerveEquiv.symm (.mk 0)

omit [SymmetricMonoidal q] in
private lemma shape_corner (z : Z.{u} _⦋0⦌) :
    (σ ▷ Z ≫ moduleShape linear.{u}).app _ ((v₀, v (.up false)), z) =
      (moduleShape linear.{u}).app _ (modVertex, z) :=
  congrArg (fun y ↦ (moduleShape linear.{u}).app (op ⦋0⦌) (y, z)) (nerveEquiv.injective rfl)

omit [SymmetricMonoidal q] in
private lemma shape_side_zero (z : Z.{u} _⦋0⦌) :
    (side (.up false) ▷ Z ≫ (Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫ moduleShape linear.{u}).app _
      (v₀, z) = (moduleShape linear.{u}).app _ (modVertex, z) :=
  (congrArg (fun y ↦ (σ ▷ Z ≫ moduleShape linear.{u}).app (op ⦋0⦌)
    ((v₀, y), z)) (points_app_zero v (ULift.up false))).trans (shape_corner z)

omit [SymmetricMonoidal q] in
private lemma shape_zeroEdge (z : Z.{u} _⦋0⦌) :
    (σ ▷ Z ≫ moduleShape linear.{u}).app _ (zeroEdge.edge, Z.{u}.σ 0 z) =
      Z.{u}.σ 0 ((moduleShape linear.{u}).app _ (modVertex, z)) := by
  have h : σ.app _ zeroEdge.edge = (nerve (FinPointed.{u} × ULift.{u} Bool)).σ 0 modVertex := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact Prod.ext (FinPointed.hom_ext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim _ _)
  refine (congrArg (fun y ↦ (moduleShape linear.{u}).app _ (y, Z.{u}.σ 0 z)) h).trans ?_
  exact (σ_naturality_apply (moduleShape linear.{u}) 0 (modVertex, z)).symm

variable {A} {b : (nerve FinPointed.{u}) _⦋0⦌}
  (h : (moduleShape linear.{u}).app _ (modVertex, (π q (nullShape ⋙ linear.{u})).app _ A) = b)

/-- Evaluation of the functors on the two corners at the module object. -/
private noncomputable def evalCorner : (fiber (toSide q) A : SSet) ⟶ fiber q b :=
  (fiber.isoOfIsPullback (isPullback_side q) A).hom ≫
    markedFamily.fiberEval q _ Set.univ v₀ ((shape_side_zero _).trans h)

private lemma rlp_evalCorner : (monomorphisms SSet.{u}).rlp (evalCorner q h) := by
  have hx : IsInitial (FinPointed.mk 0 : FinPointed.{u}) :=
    IsInitial.ofUniqueHom (fun x ↦ ⟨fun _ ↦ 0, rfl⟩) fun x f ↦ FinPointed.hom_ext fun i ↦ by
      rw [Subsingleton.elim (α := Fin 1) i 0]
      exact f.map_zero
  have h₁ := coCartesianLifts.rlp_eval (q := q)
    (φ := CartesianMonoidalCategory.lift (𝟙 Z) (const (z q A)) ≫ side (.up false) ▷ Z ≫
      (Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫ moduleShape linear.{u}) hx.nerveContraction.h
      hx.nerveContraction.h₀ hx.nerveContraction.h₁ hx.lift_const_nerveContraction_h
      (b₀ := b) ((congrArg ((side (.up false) ▷ Z ≫ (Z ◁ points v) ▷ Z ≫ σ ▷ Z ≫
        moduleShape linear.{u}).app (op ⦋0⦌)) (lift_id_const_app_zero (z q A) v₀)).trans
          ((shape_side_zero _).trans h))
  rw [evalCorner, ← markedFamily.fiberIsoCoCartesianLifts_hom_eval,
    (monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso,
    (monomorphisms SSet.{u}).rlp.cancel_left_of_respectsIso]
  exact h₁

private noncomputable abbrev v₁ : (nerve Q.{u}) _⦋0⦌ := nerveEquiv.symm (.up false, .up false)

private lemma shape_v₁ (z : Z.{u} _⦋0⦌) : (σ ▷ Z ≫ moduleShape linear.{u}).app _ ((v₀, v₁), z) =
    (moduleShape linear.{u}).app _ (modVertex, z) :=
  congrArg (fun y ↦ (moduleShape linear.{u}).app (op ⦋0⦌) (y, z)) (nerveEquiv.injective rfl)

/-- The functors on the square over a given algebra, among all functors on the square. -/
private noncomputable def inclY : (fiber (toCorners q ≫ toSide q) A : SSet) ⟶
    fiber (markedFamily.ι q (σ ▷ Z ≫ moduleShape linear.{u}) M ≫ ihomFamily.π q _) (z q A) :=
  fiber.lift (fiber (toCorners q ≫ toSide q) A).ι _ _ (ι_comp_π_of_restr q A _ (by
    rw [Category.assoc, restr_family_π, restr_family_π]))

/-- The evaluation of the functors on the square at the two equivalent vertices. -/
private noncomputable abbrev evalY {b : (nerve FinPointed.{u}) _⦋0⦌} (x : (nerve Q.{u}) _⦋0⦌)
    (h : (σ ▷ Z ≫ moduleShape linear.{u}).app _ ((v₀, x), z q A) = b) :
    (fiber (toCorners q ≫ toSide q) A : SSet) ⟶ fiber q b :=
  inclY q ≫ markedFamily.fiberEval q _ M (v₀, x) h

omit [SymmetricMonoidal q] in
private lemma map_toCorners_evalCorner :
    fiber.map (toCorners q) rfl A ≫ evalCorner q h =
      evalY q (v (.up false)) ((shape_corner _).trans h) := by
  rw [← cancel_mono (fiber q b).ι, evalCorner, evalY, Category.assoc, Category.assoc,
    Category.assoc, markedFamily.fiberEval_ι_eq_evalAt, markedFamily.fiberEval_ι_eq_evalAt, inclY,
    fiber.lift_ι_assoc, fiber.isoOfIsPullback_hom, fiber.mapOfCommSq_ι_assoc, fiber.map_ι_assoc]
  refine congrArg ((fiber (toCorners q ≫ toSide q) A).ι ≫ ·) ?_
  refine (congrArg (toCorners q ≫ ·)
    (markedFamily.restr_evalAt (side (.up false)) rfl _ v₀)).trans ?_
  refine (markedFamily.restr_evalAt (Z ◁ points v) rfl _ _).trans ?_
  exact congrArg (fun y ↦ markedFamily.ι q _ _ ≫
    ihomFamily.evalAt q (σ ▷ Z ≫ moduleShape linear) (v₀, y)) (points_app_zero v (ULift.up false))

/-- The restriction from the square to its side, over a given algebra. -/
private noncomputable abbrev fromY' (A : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌) :
    (fiber (toCorners q ≫ toSide q) A : SSet) ⟶ fiber (restr q nullShape linear.{u}) A :=
  fiber.map (fromY q) (fromY_restr q) A

omit [SymmetricMonoidal q] in
private lemma fromY'_evalFiber : fromY' q A ≫ evalFiber q A h =
    evalY q v₁
      ((shape_v₁ _).trans h) := by
  rw [← cancel_mono (fiber q b).ι, Category.assoc, evalFiber_ι, Category.assoc (inclY q),
    markedFamily.fiberEval_ι_eq_evalAt, inclY, fiber.lift_ι_assoc, fiber.map_ι_assoc]
  exact congrArg ((fiber (toCorners q ≫ toSide q) A).ι ≫ ·)
    (markedFamily.restr_evalAt ρ rfl _ modVertex)

private lemma innerFibration_toCorners_toSide : InnerFibration (toCorners q ≫ toSide q) := by
  have := markedFamily.innerFibration_restr (q := q) (side (.up true)) shape_side
    (M := M') (M' := inertEdges (nullShape ⋙ linear.{u})) fun _ h ↦ side_mem h
  have := CategoricalFibration.of_rlp_monomorphisms (rlp_restr_corners q)
  infer_instance

/-- The quasicategory of functors on the square over a given algebra. -/
private noncomputable abbrev fiberY (A : (moduleFamily q (nullShape ⋙ linear.{u})) _⦋0⦌) :
    QCat.{u} :=
  have := innerFibration_toCorners_toSide q
  ⟨(fiber (toCorners q ≫ toSide q) A : SSet), inferInstance⟩

private lemma isCategoricalEquivalence_evalY : QCat.IsCategoricalEquivalence (X := fiberY q A)
    (Y := ⟨(fiber q b : SSet), inferInstance⟩)
    (ObjectProperty.homMk (evalY q (v (.up false)) ((shape_corner _).trans h))) := by
  refine .of_rlp_monomorphisms ?_
  refine (map_toCorners_evalCorner q h) ▸ (monomorphisms SSet.{u}).rlp.comp_mem _ _ ?_
    (rlp_evalCorner q h)
  exact MorphismProperty.of_isPullback (fiber.isPullback_map (toCorners q) rfl A)
    (rlp_restr_corners q)

private lemma isCategoricalEquivalence_evalY_v₁ : QCat.IsCategoricalEquivalence (X := fiberY q A)
    (Y := ⟨(fiber q b : SSet), inferInstance⟩)
    (ObjectProperty.homMk (evalY q v₁ ((shape_v₁ _).trans h))) := by
  obtain ⟨α, hα⟩ := markedFamily.exists_isEquivalence_fiberEval (q := q)
    (f := σ ▷ Z ≫ moduleShape linear.{u}) (M := M) (z := z q A) zeroEdge (.inr rfl) (b := b)
    ((shape_v₁ _).trans h) ((shape_corner _).trans h)
    ((shape_zeroEdge _).trans (congrArg _ h))
  let α' := (α.map ((MonoidalClosed.pre (inclY q)).app _)).ofEq (pre_app_app_ihomObj₀Equiv_symm _ _)
    (pre_app_app_ihomObj₀Equiv_symm _ _)
  have hα' : α'.IsEquivalence := (Edge.isEquivalence_ofEq_iff _ _).2 (hα.map _)
  exact .of_iso (QCat.nonempty_iso_of_isEquivalence hα').some.symm
    (isCategoricalEquivalence_evalY q h)

/-- **Modules without action.** Over a fixed algebra, the objects without action are the objects of
the underlying quasicategory: the evaluation at the module object is an equivalence. -/
theorem isCategoricalEquivalence_evalFiber : QCat.IsCategoricalEquivalence
    (X := ⟨(fiber (restr q nullShape linear.{u}) A : SSet), inferInstance⟩)
    (Y := ⟨(fiber q b : SSet), inferInstance⟩) (ObjectProperty.homMk (evalFiber q A h)) := by
  refine .of_comp_of_section (Y := fiberY q A) (s := ObjectProperty.homMk
    (fiber.map (toY q) (toY_toSide q) A)) (r := ObjectProperty.homMk (fromY' q A)) ?_ ?_
  · ext1
    have h' : fiber.map (toY q) (toY_toSide q) A ≫ fromY' q A = 𝟙 _ := by
      rw [← cancel_mono (fiber (restr q nullShape linear.{u}) A).ι, Category.assoc, fiber.map_ι,
        fiber.map_ι_assoc, toY_fromY, Category.comp_id, Category.id_comp]
    exact h'
  · refine (congrArg QCat.IsCategoricalEquivalence ?_).mpr (isCategoricalEquivalence_evalY_v₁ q h)
    ext1
    exact fromY'_evalFiber q h

end fiber

end moduleFamily

end SSet
