/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.DiagonalUniversal
public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.Diagonal
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalConservative
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Underlying

/-!
# Coproducts of commutative algebras

Let `q : X ⟶ N(Fin_*)` be a symmetric monoidal quasicategory. We show that the quasicategory
`CAlg(C)` of commutative algebras in `q` has binary coproducts, and that they are given by the
tensor product.

A pair of commutative algebras `(A, B)` is the same thing as a functor `T` on `Fin_* × Fin_*` over
the wedge sum which sends pairs of inert maps to coCartesian edges, informally
`T(⟨m⟩, ⟨n⟩) = (A(⟨m⟩), B(⟨n⟩))`. Under this equivalence the diagonal of `CAlg(C)` becomes the
restriction along the wedge sum, which has a left adjoint. This gives the coproducts.

Conversely let `f : A ⟶ R` and `g : B ⟶ R` be maps of commutative algebras. Let `P` be the object
`(A, B)` of `X` over `⟨2⟩`, and let `u : P ⟶ R(⟨2⟩)` be the map with components `f` and `g`. If the
composite of `u` with the multiplication `R(⟨2⟩) ⟶ R(⟨1⟩)` is coCartesian, that is, if it exhibits
the object `R` as the tensor product `A ⊗ B`, then `R` is the coproduct of `A` and `B`.

## Main definitions

* `SSet.algebraPairs.toProd`: the pair of commutative algebras given by a functor on
  `Fin_* × Fin_*`.

## Main results

* `SSet.algebraPairs.isCategoricalEquivalence_toProd`: it is a categorical equivalence.
* `SSet.algebraPairs.exists_adjunction_diagonal`: the diagonal of `CAlg(C)` has a left adjoint.
* `SSet.algebraPairs.isUniversalArrow_diagonal`: the criterion for coproducts.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.4.7.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.FinPointed TauCeti.MarkedFinPointed

namespace SSet.algebraDoubles

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

private abbrev point (b : Bool) : twoPoints.{u} _⦋0⦌ := ULift.up b

/-- The inclusion of a copy of `N(Fin_*)`. -/
private abbrev incl (b : Bool) : nerve FinPointed.{u} ⟶ twoPoints.{u} ⊗ nerve FinPointed.{u} :=
  lift (const (point b)) (𝟙 _)

private lemma incl_axes_wedge (b : Bool) : incl.{u} b ≫ axes ≫ nerveMap wedge = 𝟙 _ :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (fun k ↦ (x : (nerve FinPointed.{u}).obj n) ⋙ k) (wedgeLeg_comp_wedge (.up b)))

private lemma shape_incl (b : Bool) : algebraShape.{u} = incl b ▷ _ ≫ doubleShape :=
  rfl

/-- One of the two commutative algebras in a pair. -/
private noncomputable abbrev component (b : Bool) : algebraDoubles q ⟶ algebraFunctors q :=
  markedFamily.restr q (f := doubleShape) (f' := algebraShape) (incl b) (shape_incl b) fun _ h ↦ h

private lemma component_ι (b : Bool) : component q b ≫ markedFamily.ι q _ _ =
    markedFamily.ι q _ _ ≫
      ihomFamily.restr q (f := doubleShape) (f' := algebraShape) (incl b) (shape_incl b) :=
  markedFamily.restr_ι _ _ _

/-- The two commutative algebras in a pair. -/
noncomputable def toProd : algebraDoubles q ⟶ algebraFunctors q ⊗ algebraFunctors q :=
  lift (component q false) (component q true)

/-- The projection of a pair of commutative algebras to one of its entries. -/
noncomputable abbrev proj (b : Bool) :
    algebraFunctors q ⊗ algebraFunctors q ⟶ algebraFunctors q :=
  cond b (snd _ _) (fst _ _)

private lemma toProd_proj (b : Bool) : toProd q ≫ proj q b = component q b := by
  cases b
  · exact lift_fst _ _
  · exact lift_snd _ _

private noncomputable abbrev evProd (b : Bool) : nerve FinPointed.{u} ⊗
    (algebraFunctors q ⊗ algebraFunctors q) ⟶ X :=
  _ ◁ (proj q b ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q algebraShape

private noncomputable def glue : (twoPoints.{u} ⊗ nerve FinPointed.{u}) ⊗
    (algebraFunctors q ⊗ algebraFunctors q) ⟶ X where
  app n := ↾fun p ↦ (evProd q p.1.1.down).app n (p.1.2, p.2)
  naturality m n f := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    have h := (evProd q p.1.1.down).naturality f
    exact ConcreteCategory.congr_hom h ((p.1.2, p.2) :
      (nerve FinPointed.{u} ⊗ (algebraFunctors q ⊗ algebraFunctors q) : SSet.{u}).obj m)

private lemma incl_glue (b : Bool) : incl b ▷ _ ≫ glue q = evProd q b := by
  rfl

private noncomputable def ofProdAux : algebraFunctors q ⊗ algebraFunctors q ⟶
    ihomFamily q doubleShape.{u} :=
  ihomFamily.lift (stdSimplex.isTerminalObj₀.from _) (glue q) (by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    exact congrArg (fun f : _ ⟶ nerve FinPointed.{u} ↦ f.app n (p.1.2,
      (proj q p.1.1.down ≫ markedFamily.ι q _ _).app n p.2)) (ihomFamily.ev_comp q algebraShape))

private lemma ofProdAux_ev : _ ◁ ofProdAux q ≫ ihomFamily.ev q doubleShape = glue q :=
  ihomFamily.whiskerLeft_lift_ev _ _ _

private lemma ev_ofProdAux_app {n : SimplexCategoryᵒᵖ}
    (a : (twoPoints.{u} ⊗ nerve FinPointed.{u} : SSet.{u}).obj n)
    (y : (algebraFunctors q ⊗ algebraFunctors q : SSet.{u}).obj n) :
    (ihomFamily.ev q doubleShape).app n (a, (ofProdAux q).app n y) =
      (ihomFamily.ev q algebraShape).app n
        (a.2, (proj q a.1.down ≫ markedFamily.ι q _ _).app n y) :=
  congrArg (fun f : (twoPoints.{u} ⊗ nerve FinPointed.{u}) ⊗ _ ⟶ X ↦ f.app n (a, y))
    (ofProdAux_ev q)

private lemma edge_id_app {U V : SSet.{u}} (f : U ⟶ V) (x : U _⦋0⦌) :
    (Edge.id (f.app _ x)).edge = f.app _ (Edge.id x).edge := by
  rw [Edge.id_edge, Edge.id_edge, σ_naturality_apply]

private lemma preservesMarked_ofProdAux (y : (algebraFunctors q ⊗ algebraFunctors q) _⦋0⦌) :
    ihomFamily.PreservesMarked doubleInertEdges ((ofProdAux q).app _ y) := by
  refine ihomFamily.preservesMarked_iff.2 fun k k' e he ↦ ?_
  have hA := ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
    ((proj q e.edge.1.down).app _ y).property) (e.map (snd _ _)) he
  refine hA.of_edge_eq ?_
  rw [Edge.map_edge, Edge.map_edge, Edge.tensor_edge, Edge.tensor_edge, edge_id_app]
  refine Eq.trans ?_ (ev_ofProdAux_app q e.edge (Edge.id y).edge).symm
  exact congrArg (fun z ↦ (ihomFamily.ev q algebraShape).app (op ⦋1⦌) (e.edge.2, z))
    (edge_id_app (proj q e.edge.1.down ≫ markedFamily.ι q _ _) y)

private noncomputable def ofProd : algebraFunctors q ⊗ algebraFunctors q ⟶ algebraDoubles q :=
  Subcomplex.lift (ofProdAux q) ((range_le_fullEnhancedSubcategory_iff _ _).2
    (preservesMarked_ofProdAux q))

private lemma ofProd_ι : ofProd q ≫ markedFamily.ι q _ _ = ofProdAux q :=
  Subcomplex.lift_ι _ _

private lemma ofProd_component (b : Bool) : ofProd q ≫ component q b = proj q b := by
  refine markedFamily.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, component_ι, ← Category.assoc, ofProd_ι, whiskerLeft_comp_assoc,
    ihomFamily.whiskerLeft_restr_ev, whisker_exchange_assoc, ofProdAux_ev, incl_glue]

/-- A pair of commutative algebras consists of two commutative algebras. -/
instance isIso_toProd : IsIso (toProd q) := by
  refine ⟨ofProd q, markedFamily.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_, ?_⟩
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
    have h : _ ◁ (component q p.1.1.down ≫ markedFamily.ι q _ _) ≫ ihomFamily.ev q algebraShape =
      _ := congrArg (_ ◁ · ≫ ihomFamily.ev q algebraShape) (component_ι q p.1.1.down)
    rw [← toProd_proj] at h
    rw [Category.assoc, ofProd_ι, whiskerLeft_comp_assoc, ofProdAux_ev, Category.id_comp]
    rw [whiskerLeft_comp_assoc _ (markedFamily.ι q doubleShape doubleInertEdges),
      ihomFamily.whiskerLeft_restr_ev] at h
    exact congrArg (fun f : nerve FinPointed.{u} ⊗ _ ⟶ X ↦ f.app n (p.1.2, p.2)) h
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (ofProd q ≫ ·) (toProd_proj q false)).trans
        ((ofProd_component q false).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ofProd q ≫ ·) (toProd_proj q true)).trans
        ((ofProd_component q true).trans (Category.id_comp _).symm))

end SSet.algebraDoubles

namespace SSet.algebraPairs

open algebraDoubles algebraFunctors

variable {X : SSet.{u}} (q : X ⟶ nerve FinPointed.{u})

/-- The two commutative algebras given by a functor on pairs of finite pointed sets. -/
noncomputable def toProd : algebraPairs q ⟶ algebraFunctors q ⊗ algebraFunctors q :=
  toDoubles q ≫ algebraDoubles.toProd q

/-- The functor `M ↦ (M, M)` is the diagonal. -/
lemma ofAlgebra_toProd : ofAlgebra q ≫ toProd q = diagonal _ := by
  have h (b : Bool) : ofAlgebra q ≫ toDoubles q ≫ component q b = 𝟙 _ := by
    have h₁ : ofAlgebra q ≫ toDoubles q = markedFamily.restr q (axes ≫ nerveMap wedge)
        (by rw [doubleShape_eq, comp_whiskerRight, Category.assoc]; rfl)
          fun _ h ↦ wedge_mem (axes_mem h) :=
      markedFamily.restr_restr _ _ rfl _ _ _ _ _ _
    rw [← Category.assoc, h₁]
    exact (markedFamily.restr_restr (j'' := 𝟙 _) _ _ (incl_axes_wedge b) _ _
      (by rw [id_whiskerRight, Category.id_comp]) _ _ fun _ h ↦ h).trans (markedFamily.restr_id _ _)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (ofAlgebra q ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (toDoubles q ≫ ·) (toProd_proj q false)))).trans (h false))
  · exact (Category.assoc _ _ _).trans ((congrArg (ofAlgebra q ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (toDoubles q ≫ ·) (toProd_proj q true)))).trans (h true))

variable [SymmetricMonoidal q]

/-- **Pairs of commutative algebras.** Functors on `Fin_* × Fin_*` over the wedge sum which send
pairs of inert maps to coCartesian edges are pairs of commutative algebras. -/
theorem isCategoricalEquivalence_toProd :
    QCat.IsCategoricalEquivalence (X := ⟨algebraPairs q, inferInstance⟩)
      (Y := ⟨algebraFunctors q ⊗ algebraFunctors q, inferInstance⟩)
        (ObjectProperty.homMk (toProd q)) := by
  obtain ⟨g, h₁, h₂⟩ := (algebraDoubles.isIso_toProd q).out
  have : IsIso (ObjectProperty.homMk (algebraDoubles.toProd q) :
      (⟨algebraDoubles q, inferInstance⟩ : QCat.{u}) ⟶
        ⟨algebraFunctors q ⊗ algebraFunctors q, inferInstance⟩) :=
    ⟨ObjectProperty.homMk g,
      ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩
  exact (isCategoricalEquivalence_toDoubles q).comp
    (.of_isIso (ObjectProperty.homMk (algebraDoubles.toProd q) :
      (⟨algebraDoubles q, inferInstance⟩ : QCat.{u}) ⟶
        ⟨algebraFunctors q ⊗ algebraFunctors q, inferInstance⟩))

/-- The diagonal of the quasicategory of commutative algebras has a left adjoint. -/
theorem exists_adjunction_diagonal :
    ∃ L : (⟨algebraFunctors q ⊗ algebraFunctors q, inferInstance⟩ : QCat.{u}) ⟶
      ⟨algebraFunctors q, inferInstance⟩, Nonempty (Bicategory.Adjunction L
        (ObjectProperty.homMk (diagonal (algebraFunctors q)))) := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  obtain ⟨L, ⟨aL⟩⟩ := exists_adjunction_ofAlgebra q
  obtain ⟨M, ⟨aM⟩, -⟩ := moduleFamily.exists_adjoint_inverse (isCategoricalEquivalence_toProd q)
  have h : (ObjectProperty.homMk (diagonal (algebraFunctors q)) :
      (⟨algebraFunctors q, inferInstance⟩ : QCat.{u}) ⟶
        ⟨algebraFunctors q ⊗ algebraFunctors q, inferInstance⟩) =
      (ObjectProperty.homMk (ofAlgebra q) :
        (⟨algebraFunctors q, inferInstance⟩ : QCat.{u}) ⟶ ⟨algebraPairs q, inferInstance⟩) ≫
        ObjectProperty.homMk (toProd q) :=
    ObjectProperty.hom_ext _ (ofAlgebra_toProd q).symm
  exact h ▸ ⟨_, ⟨aM.comp aL⟩⟩

section

variable {q}

omit [SymmetricMonoidal q] in
private lemma ev_restr_app {K K' : SSet.{u}} {f : K ⊗ Δ[0] ⟶ nerve FinPointed.{u}}
    {f' : K' ⊗ Δ[0] ⟶ nerve FinPointed.{u}} {M : Set (K _⦋1⦌)} {M' : Set (K' _⦋1⦌)} (j : K' ⟶ K)
    (h : f' = j ▷ _ ≫ f) (hj : ∀ e ∈ M', j.app _ e ∈ M) {n : SimplexCategoryᵒᵖ} (k : K'.obj n)
    (y : (markedFamily q f M).obj n) :
    (ihomFamily.ev q f').app n (k, (markedFamily.ι q f' M').app n
      ((markedFamily.restr q j h hj).app n y)) =
      (ihomFamily.ev q f).app n (j.app n k, (markedFamily.ι q f M).app n y) :=
  congrArg (fun g : K' ⊗ markedFamily q f M ⟶ X ↦ g.app n (k, y))
    (markedFamily.whiskerLeft_comp_restr_ev j h hj (𝟙 _))

omit [SymmetricMonoidal q] in
private lemma toProd_comp_proj (b : Bool) : toProd q ≫ proj q b =
    markedFamily.restr q (f := wedgeShape) (f' := algebraShape) (incl b ≫ axes)
      (by rw [comp_whiskerRight, Category.assoc, ← doubleShape_eq]; rfl) fun _ h ↦ axes_mem h :=
  (Category.assoc _ _ _).trans ((congrArg (toDoubles q ≫ ·) (toProd_proj q b)).trans
    (markedFamily.restr_restr _ _ rfl _ _ _ _ _ _))

omit [SymmetricMonoidal q] in
private lemma ev_axes_app {n : SimplexCategoryᵒᵖ} (b : Bool) (k : (nerve FinPointed.{u}).obj n)
    (y : (algebraPairs q).obj n) :
    (ihomFamily.ev q wedgeShape).app n
        (axes.app n ((.up b, k) : (twoPoints.{u} ⊗ nerve FinPointed.{u} : SSet.{u}).obj n),
          (markedFamily.ι q _ _).app n y) =
      (ihomFamily.ev q algebraShape).app n (k, (markedFamily.ι q _ _).app n
        ((proj q b).app n ((toProd q).app n y))) := by
  refine Eq.trans ?_ (congrArg (fun g : algebraPairs q ⟶ algebraFunctors q ↦
    (ihomFamily.ev q algebraShape).app n (k, (markedFamily.ι q _ _).app n (g.app n y)))
      (toProd_comp_proj b)).symm
  exact (ev_restr_app (incl b ≫ axes) _ _ k y).symm

/-- The edge of `N(Fin_* × Fin_*)` from `(⟨1⟩, ⟨1⟩)` to `(⟨1⟩, ⟨0⟩)` or `(⟨0⟩, ⟨1⟩)`. -/
private abbrev split (b : Bool) : Edge (X := nerve (FinPointed.{u} × FinPointed.{u})) oneOne
    (axes.app _ ((.up b, (FinPointed.mk 1).vertex) :
      (twoPoints.{u} ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋0⦌)) :=
  Edge.mk (nerve.edgeMk (wedgeSquare.map (X := ((.mk 1, .mk 1), (.up false, .up false)))
    (Y := ((.mk 1, .mk 1), corner (.up b))) (𝟙 _, toCorner (.up b)))).edge
    ((nerve.edgeMk _).src_eq.trans (nerveEquiv.injective rfl))
    ((nerve.edgeMk _).tgt_eq.trans (nerveEquiv.injective rfl))

/-- The two projections `⟨1⟩ ∨ ⟨1⟩ ⟶ ⟨1⟩`, as edges. -/
abbrev projEdge (b : Bool) : Edge (X := nerve FinPointed.{u}) ((nerveMap wedge).app _ oneOne)
    (FinPointed.mk 1).vertex :=
  Edge.mk (nerve.edgeMk (wedgeSplit (.mk 1, .mk 1) (.up b))).edge
    ((nerve.edgeMk _).src_eq.trans (nerveEquiv.injective rfl))
    ((nerve.edgeMk _).tgt_eq.trans (nerveEquiv.injective (by cases b <;> rfl)))

private lemma split_edge (b : Bool) : (nerveMap wedge).app _ (split.{u} b).edge =
    (projEdge b).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp
  rfl

private lemma isSegalAlong_projEdge :
    IsSegalAlong q fun b : ULift.{u} Bool ↦ projEdge b.down := by
  have hq : IsSegal q := SymmetricMonoidal.isSegal
  refine (hq.isSegalAlong_of_isInert (wedgeSplit (.mk 1, .mk 1)) (isInert_wedgeSplit _)
    (existsUnique_wedgeSplit _)).congr (nerveEquiv.injective rfl) fun b ↦ rfl

open HomotopyCategory

private lemma square_of_edge_eq {a b c d a' b' c' d' : X _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge b d} {e₃ : Edge a c} {e₄ : Edge c d}
    {e₁' : Edge a' b'} {e₂' : Edge b' d'} {e₃' : Edge a' c'} {e₄' : Edge c' d'}
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃ ≫ homMk e₄) (h₁ : e₁.edge = e₁'.edge)
    (h₂ : e₂.edge = e₂'.edge) (h₃ : e₃.edge = e₃'.edge) (h₄ : e₄.edge = e₄'.edge) :
    homMk e₁' ≫ homMk e₂' = homMk e₃' ≫ homMk e₄' := by
  obtain rfl : a = a' := by rw [← e₁.src_eq, h₁, e₁'.src_eq]
  obtain rfl : b = b' := by rw [← e₁.tgt_eq, h₁, e₁'.tgt_eq]
  obtain rfl : c = c' := by rw [← e₃.tgt_eq, h₃, e₃'.tgt_eq]
  obtain rfl : d = d' := by rw [← e₂.tgt_eq, h₂, e₂'.tgt_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₄
  exact h

omit [SymmetricMonoidal q] in
private lemma toProd_proj_E (b : Bool) : toProd q ≫ proj q b ≫ eval q (FinPointed.mk 1).vertex =
    markedFamily.ι q _ _ ≫ ihomFamily.evalAt q wedgeShape (axes.app _
      ((.up b, (FinPointed.mk 1).vertex) :
        (twoPoints.{u} ⊗ nerve FinPointed.{u} : SSet.{u}) _⦋0⦌)) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eval q _) (toProd_comp_proj b)).trans ?_)
  exact markedFamily.restr_evalAt _ _ _ _

private lemma isUniversalArrow_of_eq {C D : SSet.{u}} {R R' : D ⟶ C} (h : R = R') {c : C _⦋0⦌}
    {d : D _⦋0⦌} {η : Edge c (R.app _ d)} {η' : Edge c (R'.app _ d)} (he : η.edge = η'.edge)
    (hη : IsUniversalArrow R η) : IsUniversalArrow R' η' := by
  subst h
  obtain rfl := Edge.ext he
  exact hη

section

omit [SymmetricMonoidal q]

private lemma app_eq_of_map_edge {x y : X _⦋0⦌} (e : Edge x y) {s : (nerve FinPointed.{u}) _⦋0⦌}
    (h : (e.map q).edge = (nerve FinPointed.{u}).σ 0 s) : q.app _ x = s := by
  rw [← (e.map q).src_eq, h]
  exact δ_comp_σ_succ_apply (0 : Fin 1) s

private lemma map_edge_of_comp [X.Quasicategory] {x y z : X _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z} (h : homMk a ≫ homMk b = homMk c) {s : (nerve FinPointed.{u}) _⦋0⦌}
    (hb : (b.map q).edge = (nerve FinPointed.{u}).σ 0 s) : (c.map q).edge = (a.map q).edge := by
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 h
  obtain rfl := app_eq_of_map_edge b hb
  have hσ : q.app _ σ.simplex = (nerve FinPointed.{u}).σ 1 (a.map q).edge := by
    refine IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0) ?_ ?_
    · rw [← δ_naturality_apply, σ.d₀, ← Edge.map_edge, hb]
      refine Eq.trans ?_ (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).symm
      exact congrArg _ (a.map q).tgt_eq.symm
    · refine (δ_naturality_apply q 2 _).symm.trans (Eq.trans ?_ (δ_comp_σ_succ_apply 1 _).symm)
      exact congrArg _ σ.d₂
  rw [Edge.map_edge, ← σ.d₁, δ_naturality_apply, hσ]
  exact δ_comp_σ_self_apply (1 : Fin 2) _

private lemma split_mem (b : Bool) : (split.{u} b).edge ∈ pairInertEdges :=
  isInert_wedgeSquare_map (x := ((.mk 1, .mk 1), (.up false, .up false)))
    (y := ((.mk 1, .mk 1), corner (.up b))) (𝟙 _, toCorner (.up b))
    ((inert_iff _).1 (inert.id_mem _)) ((inert_iff _).1 (inert.id_mem _))

private lemma mapEdge_split_edge (R : (algebraFunctors q) _⦋0⦌) (b : Bool) :
    (ihomFamily.mapEdge q wedgeShape
      ((markedFamily.ι q _ pairInertEdges).app _ ((ofAlgebra q).app _ R)) (split b)).edge =
    (ihomFamily.mapEdge q algebraShape ((markedFamily.ι q _ _).app _ R) (projEdge b)).edge := by
  rw [ihomFamily.mapEdge_edge, ihomFamily.mapEdge_edge, Edge.map_edge, Edge.map_edge,
    Edge.tensor_edge, Edge.tensor_edge, ← split_edge]
  refine (congrArg (fun z ↦ (ihomFamily.ev q wedgeShape).app (op ⦋1⦌) ((split b).edge, z))
    (edge_id_app (ofAlgebra q ≫ markedFamily.ι q _ _) R)).trans ?_
  refine (ev_restr_app (nerveMap wedge) _ _ (split b).edge (Edge.id R).edge).trans ?_
  exact congrArg (fun z ↦ (ihomFamily.ev q algebraShape).app (op ⦋1⦌)
    ((nerveMap wedge).app _ (split b).edge, z)) (edge_id_app (markedFamily.ι q _ _) R).symm

end

/-- **Tensor products are coproducts.** Let `m : (A₀, A₁) ⟶ (R, R)` be a pair of maps
`f b : A_b ⟶ R` of commutative algebras. Let `P` be the object `(A₀, A₁)` over `⟨2⟩`, given with
coCartesian edges `p b : P ⟶ A_b` over the two projections `⟨2⟩ ⟶ ⟨1⟩`, and let `u : P ⟶ R(⟨2⟩)` be
the map with components `f b`. If the composite of `u` with the multiplication `R(⟨2⟩) ⟶ R(⟨1⟩)` is
coCartesian, then `m` exhibits `R` as the coproduct of `A₀` and `A₁`. -/
theorem isUniversalArrow_diagonal {A : (algebraFunctors q ⊗ algebraFunctors q : SSet.{u}) _⦋0⦌}
    {R : (algebraFunctors q) _⦋0⦌} (m : Edge A ((diagonal (algebraFunctors q)).app _ R))
    (f : ∀ b, Edge ((proj q b).app _ A) R) (hf : ∀ b, (f b).edge = (m.map (proj q b)).edge)
    {P : X _⦋0⦌} (p : ∀ b, Edge P ((eval q (FinPointed.mk 1).vertex).app _ ((proj q b).app _ A)))
    (hp : ∀ b, (p b).IsCoCartesian q) (hpq : ∀ b, ((p b).map q).edge = (projEdge b).edge)
    (u : Edge P ((eval q ((nerveMap wedge).app _ oneOne)).app _ R))
    (huq : (u.map q).edge = (nerve FinPointed.{u}).σ 0 ((nerveMap wedge).app _ oneOne))
    (hu : ∀ b, homMk u ≫ homMk (ihomFamily.mapEdge q algebraShape
      ((markedFamily.ι q _ _).app _ R) (projEdge b)) =
        homMk (p b) ≫ homMk ((f b).map (eval q (FinPointed.mk 1).vertex)))
    {v : Edge P ((eval q (FinPointed.mk 1).vertex).app _ R)}
    (hv : homMk u ≫ homMk (ihomFamily.mapEdge q algebraShape
      ((markedFamily.ι q _ _).app _ R) foldEdge) = homMk v) (hvc : v.IsCoCartesian q) :
    IsUniversalArrow (diagonal (algebraFunctors q)) m := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hF := isCategoricalEquivalence_toProd q
  have : (mapHomotopyCategory (toProd q)).IsEquivalence := hF.isEquivalence_mapHomotopyCategory
  have : IsFullyFaithful (toProd q) := hF.isFullyFaithful
  obtain ⟨T, θ, hθ⟩ : ∃ (T : (algebraPairs q) _⦋0⦌) (θ : Edge ((toProd q).app _ T) A),
    θ.IsEquivalence := hF.exists_isEquivalence A
  obtain ⟨χ, hχ⟩ := homMk_surjective (homMk θ ≫ homMk m)
  have hR : (toProd q).app _ ((ofAlgebra q).app _ R) = (diagonal (algebraFunctors q)).app _ R :=
    congrArg (fun g : algebraFunctors q ⟶ _ ↦ g.app _ R) (ofAlgebra_toProd q)
  obtain ⟨η, hη⟩ := exists_homMk_map_eq (toProd q) (χ.ofEq rfl hR.symm)
  have hη' : homMk ((η.map (toProd q)).ofEq rfl hR) = homMk χ :=
    homMk_eq_of_edge_eq hη (Edge.ofEq_edge _ _ _).symm (Edge.ofEq_edge _ _ _)
  suffices hT : IsUniversalArrow (ofAlgebra q) η by
    have h₁ := isUniversalArrow_of_eq (ofAlgebra_toProd q)
      (η' := (η.map (toProd q)).ofEq rfl hR) (Edge.ofEq_edge _ _ _).symm
        ((isUniversalArrow_comp_iff (toProd q) η).2 hT)
    exact h₁.of_isEquivalence_comp hθ (hη'.trans hχ).symm
  let W : (nerve FinPointed.{u}) _⦋0⦌ := (nerveMap wedge).app _ oneOne
  let one : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
  let R₀ := (markedFamily.ι q algebraShape algebraInertEdges).app _ R
  let T₀ := (markedFamily.ι q wedgeShape pairInertEdges).app _ T
  let ew : algebraPairs q ⟶ X := markedFamily.ι q _ _ ≫ ihomFamily.evalAt q wedgeShape oneOne
  have hW : ew.app _ ((ofAlgebra q).app _ R) = (eval q W).app _ R :=
    congrArg (fun g : algebraFunctors q ⟶ X ↦ g.app _ R) (markedFamily.restr_evalAt _ _ _ _)
  let a : Edge (ew.app _ T) ((eval q W).app _ R) := (η.map ew).ofEq rfl hW
  have hT₁ (b : Bool) := (congrArg (fun g : algebraPairs q ⟶ X ↦ g.app (op ⦋0⦌) T)
    (toProd_proj_E b)).symm
  let t (b : Bool) : Edge (ew.app _ T)
      ((eval q one).app _ ((proj q b).app _ ((toProd q).app _ T))) :=
    (ihomFamily.mapEdge q wedgeShape T₀ (split b)).ofEq rfl (hT₁ b)
  have hE (b : Bool) : (proj q b ≫ eval q one).app _ ((toProd q).app _ ((ofAlgebra q).app _ R)) =
      (eval q one).app _ R := by
    rw [hR]; cases b <;> rfl
  let n (b : Bool) : Edge ((eval q one).app _ ((proj q b).app _ ((toProd q).app _ T)))
      ((eval q one).app _ R) := ((η.map (toProd q)).map (proj q b ≫ eval q one)).ofEq rfl (hE b)
  have ha' : a.edge = (η.map ew).edge := Edge.ofEq_edge (η.map ew) rfl hW
  have ht' (b) : (t b).edge = (ihomFamily.mapEdge q wedgeShape T₀ (split b)).edge :=
    Edge.ofEq_edge (ihomFamily.mapEdge q wedgeShape T₀ (split b)) rfl (hT₁ b)
  have hn' (b) : (n b).edge = ((η.map (toProd q)).map (proj q b ≫ eval q one)).edge :=
    Edge.ofEq_edge ((η.map (toProd q)).map (proj q b ≫ eval q one)) rfl (hE b)
  have hn (b) : homMk a ≫ homMk (ihomFamily.mapEdge q algebraShape R₀ (projEdge b)) =
      homMk (t b) ≫ homMk (n b) := by
    refine square_of_edge_eq (ihomFamily.homMk_map_evalAt_comp_mapEdge
      (η.map (markedFamily.ι q wedgeShape pairInertEdges)) (split b)) ?_ ?_ ?_ ?_
    · exact ha'.symm
    · exact mapEdge_split_edge R b
    · exact (ht' b).symm
    · refine Eq.trans ?_ (hn' b).symm
      exact (congrArg (fun g : algebraPairs q ⟶ X ↦ g.app _ η.edge) (toProd_proj_E b)).symm
  let θ' (b) := θ.map (proj q b ≫ eval q one)
  have hθ' (b) : homMk (n b) = homMk (θ' b) ≫ homMk ((f b).map (eval q one)) := by
    have h : homMk (((η.map (toProd q)).ofEq rfl hR).map (proj q b ≫ eval q one)) ≫
        homMk (Edge.id _) = homMk (θ.map (proj q b ≫ eval q one)) ≫
          homMk (m.map (proj q b ≫ eval q one)) := by
      rw [homMk_id, Category.comp_id]
      exact (congrArg (mapHomotopyCategory (proj q b ≫ eval q one)).map (hη'.trans hχ)).trans
        ((mapHomotopyCategory (proj q b ≫ eval q one)).map_comp _ _)
    have h' := square_of_edge_eq (e₁' := n b) (e₂' := Edge.id _) (e₃' := θ' b)
      (e₄' := (f b).map (eval q one)) h ?_ ?_ rfl ?_
    · rwa [homMk_id, Category.comp_id] at h'
    · exact (congrArg ((proj q b ≫ eval q one).app _) (Edge.ofEq_edge (η.map (toProd q)) rfl
        hR)).trans (hn' b).symm
    · cases b <;> rfl
    · exact congrArg ((eval q one).app _) (hf b).symm
  choose r hr using fun b ↦ homMk_surjective (homMk (t b) ≫ homMk (θ' b))
  have hrc (b) : (r b).IsCoCartesian q := by
    have ht : (t b).IsCoCartesian q :=
      (ihomFamily.preservesMarked_iff.1 ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        T.property) (split b) (split_mem b)).of_edge_eq
          ((ihomFamily.mapEdge_edge _ _).symm.trans (ht' b).symm)
    obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (hr b).symm
    exact ht.of_compStruct ((hθ.map (proj q b ≫ eval q one)).isCoCartesian q) σ
  have hrq (b) : ((r b).map q).edge = (projEdge b).edge := by
    refine (map_edge_of_comp (s := one) (hr b).symm ?_).trans ?_
    · refine (ihomFamily.map_map_evalAt_edge
        ((θ.map (proj q b)).map (markedFamily.ι q _ _)) one).trans ?_
      exact Edge.id_edge one
    · refine (congrArg (q.app _) (ht' b)).trans ?_
      exact (ihomFamily.map_mapEdge_edge T₀ (split b)).trans (split_edge b)
  have haq : (a.map q).edge = (nerve FinPointed.{u}).σ 0 W := by
    refine (congrArg (q.app _) ha').trans ?_
    refine (ihomFamily.map_map_evalAt_edge (η.map (markedFamily.ι q _ _)) oneOne).trans ?_
    exact (edge_id_app (nerveMap wedge) oneOne).symm.trans (Edge.id_edge _)
  have hTq : q.app _ (ew.app _ T) = W := app_eq_of_map_edge a haq
  have hPq : q.app _ P = W := app_eq_of_map_edge u huq
  obtain ⟨w, hwq, hw⟩ := isSegalAlong_projEdge.exists_homMk_comp_eq hTq hPq
    (fun b ↦ p b.down) (fun b ↦ hp b.down) (fun b ↦ hpq b.down) (fun b ↦ r b.down)
    (fun b ↦ hrq b.down)
  have hwe : w.IsEquivalence := by
    refine isSegalAlong_projEdge.isEquivalence_of_forall_square_of_map_eq w hwq fun b ↦
      ⟨_, _, r b.down, p b.down, Edge.id _, hrc _, hp _, hpq _, Edge.isEquivalence_id _, ?_⟩
    rw [hw, homMk_id, Category.comp_id]
  obtain ⟨u', hu'⟩ := homMk_surjective (homMk w ≫ homMk u)
  have hau : homMk a = homMk u' := by
    refine isSegalAlong_projEdge.homMk_eq_of_comp_eq (u := a) (u' := u') haq ?_
      (y' := fun _ ↦ (eval q one).app _ R)
      (fun b ↦ ihomFamily.mapEdge q algebraShape R₀ (projEdge b.down)) (fun b ↦ ?_) (fun b ↦ ?_)
      fun b ↦ ?_
    · exact (map_edge_of_comp hu'.symm huq).trans hwq
    · exact (isCoCartesian_map_ev R (isInert_wedgeSplit (.mk 1, .mk 1) b)).of_edge_eq
        (ihomFamily.mapEdge_edge R₀ (projEdge b.down)).symm
    · exact ihomFamily.map_mapEdge_edge _ _
    · refine (hn b.down).trans ((congrArg (homMk (t b.down) ≫ ·) (hθ' b.down)).trans ?_)
      refine Eq.trans ?_ (congrArg (· ≫ _) hu').symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (homMk w ≫ ·) (hu b.down)).symm
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (· ≫ _) ((hr b.down).symm.trans (hw b).symm)
  obtain ⟨g, hg⟩ := homMk_surjective (homMk w ≫ homMk v)
  have hgc : g.IsCoCartesian q := by
    obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hg.symm
    exact (hwe.isCoCartesian q).of_compStruct hvc σ
  refine isUniversalArrow_ofAlgebra η (a := a) (b := ihomFamily.mapEdge q algebraShape R₀ foldEdge)
    (g := g) ?_ (ihomFamily.mapEdge_edge _ _) ?_ hgc
  · exact ha'.trans
      (ihomFamily.tensor_id_map_ev_edge (η.map (markedFamily.ι q _ _)) oneOne).symm
  · rw [hau, hu', Category.assoc, hv, hg]

end

end SSet.algebraPairs
