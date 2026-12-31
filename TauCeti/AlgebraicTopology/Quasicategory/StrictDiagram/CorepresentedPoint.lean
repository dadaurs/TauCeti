/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CoherentValue
public import TauCeti.AlgebraicTopology.Quasicategory.CorepresentableDiagram
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
import TauCeti.AlgebraicTopology.SimplicialNerve.WeakComma

/-!
# Coherent points of a weakly corepresentable copresheaf

Let `M` be a simplicial copresheaf with values in Kan complexes on a simplicial category `C` whose
mapping simplicial sets are Kan complexes. If a vertex `x` of `M X` induces weak homotopy
equivalences `Hom(X, Y) ⟶ M Y` for all `Y`, then the pair `(X, x)` is an initial vertex of the
simplicial set of coherent points of `M`. An edge of this simplicial set from `(X, x)` to `(Y, y)`
is a morphism `g : X ⟶ Y` with a homotopy of `x · g` and `y`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.pointsVertex X x`: the vertex of the coherent points given by
  an element `x` of `M X`.
* `CategoryTheory.SimplicialCopresheaf.Hom.ofElement x`: the morphism from the corepresentable
  copresheaf given by `x`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.isInitialVertex_pointsVertex`
* `CategoryTheory.SimplicialCopresheaf.exists_edge_of_pointsMap_eq`: edges between vertices over the
  same object.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1 and Proposition 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve SSet SimplicialCategory

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M : SimplicialCopresheaf C}

/-- The vertex of the coherent points of `M` given by an element of `M X`. -/
@[expose]
def pointsVertex (X : C) (x : (M.obj X) _⦋0⦌) : (points M) _⦋0⦌ :=
  ⟨SimplicialThickening.ofFunctor ((Functor.const _).obj X), CoherentPoint.ofVertex x⟩

omit M in
private lemma vertexEquiv_symm_eq (X : C) : (vertexEquiv C).symm X =
    SimplicialThickening.ofFunctor ((Functor.const (ULift.{v} (Fin 1))).obj X) := by
  refine (vertexEquiv C).symm_apply_eq.2 ?_
  exact (vertexEquiv_apply C (SimplicialThickening.ofFunctor ((Functor.const _).obj X))).symm

lemma pointsπ_app_pointsVertex (X : C) (x : (M.obj X) _⦋0⦌) :
    (pointsπ M).app _ (pointsVertex X x) = (vertexEquiv C).symm X :=
  (vertexEquiv_symm_eq X).symm

/-- Each vertex of the coherent points is given by an element. -/
lemma pointsVertex_vertex
    (p : Σ F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C,
      CoherentPoint M F) : pointsVertex (M := M) (p.1.obj ⟨⟨0⟩⟩) p.2.vertex = p := by
  obtain ⟨F, a⟩ := p
  obtain ⟨X, rfl⟩ := (vertexEquiv C).symm.surjective F
  revert a
  rw [vertexEquiv_symm_eq]
  exact fun a ↦ congrArg (Sigma.mk _)
    (CoherentPoint.vertex_injective (CoherentPoint.vertex_ofVertex _))

/-- The morphism from the corepresentable copresheaf given by an element. -/
@[expose, simps]
def Hom.ofElement {X : C} (x : (M.obj X) _⦋0⦌) : Hom (corepresentable X) M where
  app Y := lift (SSet.const x) (𝟙 _) ≫ M.act X Y
  naturality Y Z := NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun y ↦ by
    obtain ⟨f, g⟩ := y
    let c : (M.obj X).obj n := (SSet.const x : (X ⟶[SSet] Y) ⟶ _).app n f
    let z : (M.obj X ⊗ (X ⟶[SSet] Y) ⊗ (Y ⟶[SSet] Z) : SSet).obj n := (c, f, g)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_comp X Y Z) n) z).symm)

private lemma elementsFunctor_elementsVertex {X : C} (m : Collage.conePt M ⟶ Collage.incl M X) :
    elementsFunctor (elementsVertex m) = SimplicialThickening.ofFunctor
      (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _)) (fun _ _ h ↦ h) ⋙
        ComposableArrows.mk₁ m) := by
  refine (elementsFunctor_eq (elementsVertex m)).trans ?_
  refine (congrArg (fun f ↦ SSet.yonedaEquiv ((join.coneIso 0).inv ≫ f))
    (homEquiv_elementsVertex m)).trans ?_
  rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply, edgeMk_edge]
  exact fromNerve_app_apply _ _ _

private lemma coneValue_ofFunctor_mk₁ {X : C} (m : Collage.conePt M ⟶ Collage.incl M X)
    {H : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) (Collage M)}
    (hH : H = SimplicialThickening.ofFunctor
      (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _)) (fun _ _ h ↦ h) ⋙
        ComposableArrows.mk₁ m)) (h₀) (h₁) (y) :
    (coneValue (i := ⟨0⟩) H rfl rfl h₀ h₁).app (op ⦋0⦌) y =
      (eHomEquiv SSet m).app (op ⦋0⦌) PUnit.unit := by
  subst hH
  rfl

lemma elementsPointsIso_hom_app_elementsVertex {X : C}
    (m : Collage.conePt M ⟶ Collage.incl M X) :
    (elementsPointsIso M).hom.app _ (elementsVertex m) =
      pointsVertex X ((show 𝟙_ SSet.{v} ⟶ M.obj X from eHomEquiv SSet m).app _ PUnit.unit) := by
  refine (elementsPointsIso_hom_app_apply _).trans ?_
  have h : M.elementsπ.app _ (elementsVertex m) =
      SimplicialThickening.ofFunctor ((Functor.const _).obj X) :=
    (elementsπ_app_elementsVertex m).trans (vertexEquiv_symm_eq X)
  have key {Y : C} (hY : Y = X) (h₁) (y) : HEq
      ((coneValue (i := ⟨0⟩) (elementsFunctor (elementsVertex m)) rfl rfl
        (elementsFunctor_obj_zero _) (Y := Y) h₁).app (op ⦋0⦌) y)
      ((eHomEquiv SSet m).app (op ⦋0⦌) PUnit.unit) := by
    subst hY
    exact heq_of_eq (coneValue_ofFunctor_mk₁ m (elementsFunctor_elementsVertex m) _ _ _)
  refine (pointsVertex_vertex _).symm.trans ?_
  have hX : (M.elementsπ.app _ (elementsVertex m) : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C).obj ⟨⟨0⟩⟩ = X := by
      rw [h]
      rfl
  have hx : HEq (CoherentPoint.vertex (coherentPoint (elementsVertex m)))
      ((eHomEquiv SSet m).app (op ⦋0⦌) PUnit.unit) := by
    refine (heq_of_eq (CoherentPoint.vertex_eq _)).trans ?_
    have h' := coherentPoint_app (elementsVertex m) ⟨0⟩
    exact (heq_of_eq (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) _)).trans
      (key hX _ _)
  have key' {Y : C} (hY : Y = X) (y : (M.obj Y) _⦋0⦌) (x : (M.obj X) _⦋0⦌) (hx : HEq y x) :
      pointsVertex Y y = pointsVertex X x := by
    subst hY
    obtain rfl := hx
    rfl
  exact key' hX _ _ hx

/-- An element that weakly corepresents a copresheaf gives an initial coherent point. -/
theorem isInitialVertex_pointsVertex [∀ X Y : C, KanComplex (X ⟶[SSet] Y)]
    (hM : ∀ Y, KanComplex (M.obj Y)) {X : C} (x : (M.obj X) _⦋0⦌)
    (hx : ∀ Y, IsWeakHomotopyEquivalence ((Hom.ofElement x).app Y)) :
    (points M).IsInitialVertex (pointsVertex X x) := by
  let e := elementsVertex (Collage.idHom X)
  have h₁ : M.elements.IsInitialVertex ((Hom.ofElement x).elementsMap.app _ e) :=
    (Hom.isInitialVertex_elementsMap_app_iff _
      (fun Y ↦ inferInstanceAs (KanComplex (X ⟶[SSet] Y))) hM hx _).2
        (isInitialVertex_elementsVertex_idHom X)
  have h₂ : (Hom.ofElement x).elementsMap.app _ e = elementsVertex (coneHom
      (eHomEquiv SSet (𝟙 X) ≫ (Hom.ofElement x).app X)) :=
    (elementsMap_app_elementsVertex _ _).trans (congrArg elementsVertex
      ((congrArg _ (Collage.idHom_eq X)).trans (Hom.mapHomCone_coneHom _ _)))
  rw [h₂] at h₁
  have h₃ := h₁.map_iso (elementsPointsIso M)
  rw [elementsPointsIso_hom_app_elementsVertex, eHomEquiv_coneHom] at h₃
  have h₄ : ((Hom.ofElement x).app X).app _ ((eHomEquiv SSet (𝟙 X)).app _ PUnit.unit) = x := by
    let c : (M.obj X) _⦋0⦌ := (SSet.const x : (X ⟶[SSet] X) ⟶ _).app _
      ((eHomEquiv SSet (𝟙 X)).app _ PUnit.unit)
    have hc : c = x := by simp [c]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_id X) (op ⦋0⦌)) c
    refine Eq.trans ?_ (h.trans hc)
    refine congrArg (fun z ↦ (M.act X X).app (op ⦋0⦌) (c, z)) ?_
    rw [eHomEquiv_id]
    rfl
  exact Eq.mp (congrArg (fun y ↦ (points M).IsInitialVertex (pointsVertex X y)) h₄) h₃

private lemma vertex_eq_of_eq {F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C} (a : CoherentPoint M F) {X : C}
    {x : (M.obj X) _⦋0⦌}
    (h : (⟨F, a⟩ : Σ F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C,
      CoherentPoint M F) = pointsVertex X x) : HEq a.vertex x :=
  (congr_arg_heq (fun p : Σ F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C, CoherentPoint M F ↦ p.2.vertex) h).trans
      (heq_of_eq (CoherentPoint.vertex_ofVertex _))

/-- The set `{i}`, or `{0, 1}`, with its greatest element. -/
private def topSet (i : Fin 2) (j : ULift.{v} (Fin 2)) (h : i ≤ j.down) : TopSet j :=
  ⟨{⟨i⟩, j}, Or.inr rfl, by
    rintro k (rfl | rfl)
    · exact h
    · exact le_rfl⟩

private lemma vertex_restrict {F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 2))) C} (a : CoherentPoint M (n := 1) F)
    (θ : ULift.{v} (Fin 1) →o ULift.{v} (Fin 2)) (i : Fin 2) (h : (θ ⟨0⟩).down = i) :
    HEq (a.restrict (m := 0) θ).vertex
      ((a.app ⟨i⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet i ⟨i⟩ le_rfl))) := by
  subst h
  refine heq_of_eq ((CoherentPoint.vertex_eq _).trans ?_)
  refine congrArg ((a.app (θ ⟨0⟩)).app (op ⦋0⦌)) ?_
  refine congrArg nerveEquiv.symm (?_ : (TopSet.map θ ⟨0⟩ ⟨{⟨0⟩}, _⟩ : TopSet _) = _)
  exact Subtype.ext (Set.image_singleton.trans (Set.pair_eq_singleton _).symm)

private lemma trunc_topSet : (TopSet.trunc (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩)
    ⟨topSet 0 ⟨1⟩ zero_le_one, Or.inl rfl⟩ = topSet 0 ⟨0⟩ le_rfl :=
  Subtype.ext (Set.ext fun k ↦ by
    constructor
    · rintro ⟨-, hk⟩
      exact Or.inr (ULift.ext (Fin.le_zero_iff.1 hk))
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, Set.self_mem_Iic⟩
      · exact ⟨Or.inl rfl, Set.self_mem_Iic⟩)

private lemma nonempty_edge_act {X Y : C} (g : X ⟶ Y) (a : CoherentPoint M (n := 1)
    (SimplicialThickening.ofFunctor (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _))
      (fun _ _ h ↦ h) ⋙ ComposableArrows.mk₁ g))) {x : (M.obj X) _⦋0⦌} {y : (M.obj Y) _⦋0⦌}
    (hx : (a.app ⟨0⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 0 ⟨0⟩ le_rfl)) = x)
    (hy : (a.app ⟨1⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 1 ⟨1⟩ le_rfl)) = y) :
    Nonempty (Edge y (((Hom.ofElement x).app Y).app _ (homEquiv' X Y g))) := by
  let S := topSet.{v} 1 ⟨1⟩ le_rfl
  let T := topSet.{v} 0 ⟨1⟩ zero_le_one
  have hST : S ≤ T := by
    rintro k (rfl | rfl) <;> exact Or.inr rfl
  let e := (nerve.edgeMk (homOfLE hST)).map (a.app ⟨1⟩)
  let T' : {S : TopSet (⟨1⟩ : ULift.{v} (Fin 2)) // ⟨0⟩ ∈ S.val} := ⟨T, Or.inl rfl⟩
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
    (a.comp ⟨0⟩ ⟨1⟩ (zero_le_one (α := Fin 2))) (op ⦋0⦌)) (nerveEquiv.symm T')
  have h₁ : (a.app ⟨0⟩).app (op ⦋0⦌) ((nerveMapOrderHom (TopSet.trunc _ _)).app (op ⦋0⦌)
      (nerveEquiv.symm T')) = x := by
    refine (congrArg ((a.app ⟨0⟩).app (op ⦋0⦌)) ?_).trans hx
    exact nerve.ext_of_isThin (C := TopSet _) (funext fun _ ↦ trunc_topSet)
  have h₂ : (a.app ⟨1⟩).app (op ⦋0⦌) (nerveEquiv.symm T) =
      (M.act X Y).app (op ⦋0⦌) (x, homEquiv' X Y g) := by
    refine .trans ?_ (hc.trans (congrArg (fun z ↦ (M.act X Y).app (op ⦋0⦌) (z, homEquiv' X Y g))
      h₁))
    refine congrArg ((a.app ⟨1⟩).app (op ⦋0⦌)) ?_
    exact (nerveMap_app_nerveEquiv_symm (TopSet.incl (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩).monotone.functor
      T').symm
  refine ⟨e.ofEq hy (h₂.trans (congrArg (fun z ↦ (M.act X Y).app (op ⦋0⦌) (z, homEquiv' X Y g))
    (?_ : (SSet.const x : (X ⟶[SSet] Y) ⟶ _).app _ (homEquiv' X Y g) = x).symm))⟩
  simp

/-- An edge between vertices of the coherent points is a morphism with a homotopy. -/
theorem exists_edge_act {X Y : C} {x : (M.obj X) _⦋0⦌} {y : (M.obj Y) _⦋0⦌}
    (e : Edge (pointsVertex X x) (pointsVertex Y y)) :
    ∃ g : X ⟶ Y, (pointsπ M).app _ e.edge = (edgeMk g).edge ∧
      Nonempty (Edge y (((Hom.ofElement x).app Y).app _ (homEquiv' X Y g))) := by
  obtain ⟨g, hg⟩ := edgeMk_surjective ((e.map (pointsπ M)).ofEq (pointsπ_app_pointsVertex X x)
    (pointsπ_app_pointsVertex Y y))
  have hg' : (pointsπ M).app _ e.edge = (edgeMk g).edge :=
    ((congrArg Edge.edge hg).trans (Edge.ofEq_edge _ _ _)).symm
  refine ⟨g, hg', ?_⟩
  let G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    SimplicialThickening.ofFunctor (Monotone.functor (f := (ULift.down : ULift.{v} (Fin 2) → _))
      (fun _ _ h ↦ h) ⋙ ComposableArrows.mk₁ g)
  obtain ⟨a, ha⟩ : ∃ a : CoherentPoint M (n := 1) G, (⟨G, a⟩ : Σ F, CoherentPoint M F) = e.edge :=
    ⟨pointOf (n := op ⦋1⦌) e.edge G (hg'.trans ((edgeMk_edge _).trans (fromNerve_app_apply _ _ _))),
      mk_pointOf (n := op ⦋1⦌) _ _ _⟩
  have h₀ := vertex_eq_of_eq _ ((congrArg ((points M).δ 1) ha).trans e.src_eq)
  have h₁ := vertex_eq_of_eq _ ((congrArg ((points M).δ 0) ha).trans e.tgt_eq)
  refine nonempty_edge_act g a (eq_of_heq (.trans ?_ h₀))
    (eq_of_heq (.trans ?_ h₁))
  · exact (vertex_restrict a (SimplexCategory.δ 1).toOrderHom.uliftMap 0 rfl).symm
  · exact (vertex_restrict a (SimplexCategory.δ 0).toOrderHom.uliftMap 1 rfl).symm

/-- The edge between the values of a coherent point at the last vertex. -/
private def lastEdge {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}
    (a : CoherentPoint M (n := 1) F) :
    Edge ((a.app ⟨1⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 1 ⟨1⟩ le_rfl)))
      ((a.app ⟨1⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 0 ⟨1⟩ zero_le_one))) :=
  (nerve.edgeMk (homOfLE (show topSet.{v} 1 ⟨1⟩ le_rfl ≤ topSet 0 ⟨1⟩ zero_le_one by
    rintro k (rfl | rfl) <;> exact Or.inr rfl))).map (a.app ⟨1⟩)

/-- The edge at the last vertex of a degenerate coherent point is degenerate. -/
private lemma lastEdge_restrict {F : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) C} (a : CoherentPoint M F)
    (θ : ULift.{v} (Fin 2) →o ULift.{v} (Fin 1)) :
    (lastEdge (a.restrict (m := 1) θ)).edge = (M.obj (F.obj ⟨θ ⟨1⟩⟩)).σ 0
      ((a.app (θ ⟨1⟩)).app (op ⦋0⦌) (nerveEquiv.symm ⟨{θ ⟨1⟩}, rfl, fun _ h ↦ h.le⟩)) := by
  refine Eq.trans ?_ (NatTrans.naturality_apply (a.app (θ ⟨1⟩)) (SimplexCategory.σ 0).op _)
  refine congrArg ((a.app (θ ⟨1⟩)).app (op ⦋1⦌)) ?_
  refine nerve.ext_of_isThin (C := TopSet (θ ⟨1⟩)) (funext fun t ↦ Subtype.ext ?_)
  refine Set.ext fun l ↦ ?_
  obtain rfl : θ ⟨1⟩ = l := ULift.ext (Subsingleton.elim (α := Fin 1) _ _)
  exact iff_of_true (TopSet.map θ ⟨1⟩ _).property.1 rfl

/-- **Edges of coherent points over an identity.** An edge between coherent points at the same
object `X` whose image under a morphism `φ : M ⟶ N` is degenerate gives an edge of `M X`, in the
opposite direction, whose image in `N X` is degenerate. -/
theorem exists_edge_of_pointsMap_eq {N : SimplicialCopresheaf C} (φ : Hom M N) {X : C}
    {x y : (M.obj X) _⦋0⦌}
    (ε : Edge (pointsVertex X x) (pointsVertex X y)) {z : (N.obj X) _⦋0⦌}
    (h : φ.pointsMap.app _ ε.edge = (points N).σ 0 (pointsVertex X z)) :
    ∃ e : Edge y x, (φ.app X).app _ e.edge = (N.obj X).σ 0 z := by
  let G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C :=
    SimplicialThickening.ofFunctor ((Functor.const _).obj X)
  have hG : (pointsπ M).app _ ε.edge = G := congrArg Sigma.fst h
  obtain ⟨a, ha⟩ : ∃ a : CoherentPoint M (n := 1) G, (⟨G, a⟩ : Σ F, CoherentPoint M F) = ε.edge :=
    ⟨pointOf (n := op ⦋1⦌) ε.edge G hG, mk_pointOf (n := op ⦋1⦌) _ _ _⟩
  have h₀ := vertex_eq_of_eq _ ((congrArg ((points M).δ 1) ha).trans ε.src_eq)
  have h₁ := vertex_eq_of_eq _ ((congrArg ((points M).δ 0) ha).trans ε.tgt_eq)
  have hx : (a.app ⟨0⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 0 ⟨0⟩ le_rfl)) = x :=
    eq_of_heq (.trans (vertex_restrict a (SimplexCategory.δ 1).toOrderHom.uliftMap 0 rfl).symm h₀)
  have hy : (a.app ⟨1⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 1 ⟨1⟩ le_rfl)) = y :=
    eq_of_heq (.trans (vertex_restrict a (SimplexCategory.δ 0).toOrderHom.uliftMap 1 rfl).symm h₁)
  have hx' : (a.app ⟨1⟩).app (op ⦋0⦌) (nerveEquiv.symm (topSet 0 ⟨1⟩ zero_le_one)) = x := by
    let S : TopSet (⟨1⟩ : ULift.{v} (Fin 2)) := topSet 0 ⟨1⟩ zero_le_one
    let S' : {S : TopSet (⟨1⟩ : ULift.{v} (Fin 2)) // ⟨0⟩ ∈ S.val} := ⟨S, Or.inl rfl⟩
    have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
      (a.comp ⟨0⟩ ⟨1⟩ (zero_le_one (α := Fin 2))) (op ⦋0⦌)) (nerveEquiv.symm S')
    have h₂ : (nerveMapOrderHom (TopSet.incl (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩)).app (op ⦋0⦌)
        (nerveEquiv.symm S') = nerveEquiv.symm S :=
      nerveMap_app_nerveEquiv_symm (TopSet.incl (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩).monotone.functor S'
    have h₃ : (nerveMapOrderHom (TopSet.trunc (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩)).app (op ⦋0⦌)
        (nerveEquiv.symm S') = nerveEquiv.symm (topSet 0 ⟨0⟩ le_rfl) :=
      nerve.ext_of_isThin (C := TopSet _) (funext fun _ ↦ trunc_topSet)
    refine (congrArg ((a.app ⟨1⟩).app (op ⦋0⦌)) h₂).symm.trans (hc.trans ?_)
    refine .trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_id X) (op ⦋0⦌)) x)
    refine .trans (b := (M.act X X).app (op ⦋0⦌) (x, homEquiv' X X (𝟙 X))) ?_ ?_
    · exact congrArg (fun c ↦ (M.act X X).app (op ⦋0⦌) (c, homEquiv' X X (𝟙 X)))
        ((congrArg ((a.app ⟨0⟩).app (op ⦋0⦌)) h₃).trans hx)
    · exact congrArg (fun f : 𝟙_ SSet.{v} ⟶ (X ⟶[SSet] X) ↦ (M.act X X).app (op ⦋0⦌)
        (x, f.app (op ⦋0⦌) PUnit.unit)) (eHomEquiv_id SSet X)
  refine ⟨(lastEdge a).ofEq hy hx', ?_⟩
  refine (congrArg ((φ.app X).app (op ⦋1⦌)) (Edge.ofEq_edge (lastEdge a) hy hx')).trans ?_
  let G₀ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C :=
    SimplicialThickening.ofFunctor ((Functor.const _).obj X)
  let b : CoherentPoint N (n := 0) G₀ := CoherentPoint.ofVertex z
  let θ : ULift.{v} (Fin 2) →o ULift.{v} (Fin 1) :=
    (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap
  have h₂ : (⟨G, a.postcomp φ⟩ : Σ F, CoherentPoint N F) = ⟨G, b.restrict (m := 1) θ⟩ :=
    (congrArg (φ.pointsMap.app (op ⦋1⦌)) ha).trans h
  have h₃ : a.postcomp φ = b.restrict (m := 1) θ := eq_of_heq (Sigma.mk.inj h₂).2
  refine (congrArg (fun c ↦ (lastEdge c).edge) h₃).trans ((lastEdge_restrict b θ).trans ?_)
  exact congrArg ((N.obj X).σ 0)
    ((CoherentPoint.vertex_eq b).symm.trans (CoherentPoint.vertex_ofVertex (F := G₀) z))

end CategoryTheory.SimplicialCopresheaf
