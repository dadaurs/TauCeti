/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CorepresentedPoint
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.Quasicategory.CardinalFiltered.LeftFibration
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.InitialVertex

/-!
# Elements as morphisms out of a coherent point

Let `ρ : P ⟶ Q` be a pointwise Kan fibration of simplicial copresheaves on `C`, and let `e₀` be an
initial coherent point of `P`, so that `P` is corepresentable. The coherent points of `P` form a
left fibration over those of `Q` with the initial object `e₀`, and hence are the coherent points of
`Q` under the image `b` of `e₀`. Therefore the morphisms from `b` to the vertex of an element `q` of
`Q X` are the homotopy classes of the elements of the fiber of `P X` over `q`.

For the restriction `Fun(Δ¹, X)^≃ ⟶ Fun(∂Δ¹, X)^≃` this describes the morphisms between two objects
`x` and `y` of `X` as morphisms out of a fixed object of the quasicategory of triples `(X, x, y)`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.CompatibleVertices.toPoints`: the functor to the coherent
  points given by a strictly compatible family of vertices.
* `CategoryTheory.SimplicialCopresheaf.Represents`: an element represents a morphism out of the
  image of `e₀`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.exists_represents`: each morphism is represented.
* `CategoryTheory.SimplicialCopresheaf.Represents.exists_edge`: elements that represent the same
  morphism are homotopic in the fiber.
* `CategoryTheory.SimplicialCopresheaf.Represents.comp`: naturality.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1 and Proposition 4.4.4.5.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve SSet SimplicialCategory HomotopyCategory

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {P Q : SimplicialCopresheaf C}

section

variable {L : Type (max u v)} [SmallCategory L] {T : L ⥤ C}

namespace CompatibleVertices

/-- The vertex of a compatible family at an object. -/
abbrev vertex (m : CompatibleVertices T Q) (l : L) : (Q.obj (T.obj l)) _⦋0⦌ :=
  (m.app l).app _ PUnit.unit

/-- The functor to the coherent points given by a strictly compatible family of vertices. -/
noncomputable def toPoints (m : CompatibleVertices T Q) : nerve L ⟶ points Q :=
  m.toElements ≫ (elementsPointsIso Q).hom

@[reassoc (attr := simp)]
lemma toPoints_π (m : CompatibleVertices T Q) :
    m.toPoints ≫ pointsπ Q = nerveToSimplicialNerve T := by
  rw [toPoints, Category.assoc, elementsPointsIso_hom_π, toElements_π]

lemma nerveMap_comp_toPoints (m : CompatibleVertices T Q) {L' : Type (max u v)} [SmallCategory L']
    (G : L' ⥤ L) : nerveMap G ≫ m.toPoints = (m.restrict G).toPoints := by
  rw [toPoints, toPoints, ← Category.assoc, nerveMap_comp_toElements]

lemma toPoints_comp_pointsMap (m : CompatibleVertices T P) (φ : Hom P Q) :
    m.toPoints ≫ φ.pointsMap = (m.postcomp φ).toPoints := by
  rw [toPoints, toPoints, Category.assoc, elementsPointsIso_hom_pointsMap, ← Category.assoc,
    toElements_comp_elementsMap]

lemma toPoints_app_vertex (m : CompatibleVertices T Q) (l : L) :
    m.toPoints.app (op ⦋0⦌) (nerveEquiv.symm l) = pointsVertex (T.obj l) (m.vertex l) := by
  refine (congrArg ((elementsPointsIso Q).hom.app (op ⦋0⦌)) (toElements_app_vertex m l)).trans ?_
  rw [elementsPointsIso_hom_app_elementsVertex, eHomEquiv_coneHom]

end CompatibleVertices

end

lemma pointsVertex_injective (X : C) :
    Function.Injective (pointsVertex (M := Q) X) := fun x y h ↦ by
  have h' := (congrArg CoherentPoint.vertex (eq_of_heq (Sigma.mk.inj h).2))
  let G₀ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C :=
    SimplicialThickening.ofFunctor ((Functor.const _).obj X)
  exact (CoherentPoint.vertex_ofVertex (F := G₀) x).symm.trans
    (h'.trans (CoherentPoint.vertex_ofVertex (F := G₀) y))

lemma pointsMap_app_pointsVertex (φ : Hom P Q) (X : C) (x : (P.obj X) _⦋0⦌) :
    φ.pointsMap.app _ (pointsVertex X x) = pointsVertex X ((φ.app X).app _ x) := by
  let G₀ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C :=
    SimplicialThickening.ofFunctor ((Functor.const _).obj X)
  let a : CoherentPoint P G₀ := CoherentPoint.ofVertex x
  refine congrArg (Sigma.mk (β := fun F ↦ CoherentPoint Q F) G₀)
    (CoherentPoint.vertex_injective ?_)
  refine .trans ?_ (CoherentPoint.vertex_ofVertex (F := G₀) _).symm
  refine (CoherentPoint.vertex_eq (a.postcomp φ)).trans ?_
  refine congrArg ((φ.app X).app _) ?_
  exact (CoherentPoint.vertex_eq a).symm.trans (CoherentPoint.vertex_ofVertex (F := G₀) x)

/-- Every coherent point over `X` is given by an element. -/
lemma exists_pointsVertex_eq {X : C} (p : (points Q) _⦋0⦌)
    (hp : (pointsπ Q).app _ p = (vertexEquiv C).symm X) : ∃ x, pointsVertex X x = p := by
  have h := pointsVertex_vertex p
  obtain rfl : p.1.obj ⟨⟨0⟩⟩ = X := by
    refine (vertexEquiv C).symm.injective (Eq.trans ?_ hp)
    rw [← h, pointsπ_app_pointsVertex]
    rfl
  exact ⟨_, h⟩

/-- A morphism of copresheaves is natural in the morphisms of the underlying category. -/
@[reassoc]
lemma Hom.toFunctor_map_app (φ : Hom P Q) {X Y : C} (f : X ⟶ Y) :
    P.toFunctor.map f ≫ φ.app Y = φ.app X ≫ Q.toFunctor.map f := by
  ext n x
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality _ _) n)
    ((x, (eHomEquiv SSet f).app n PUnit.unit) : (P.obj X ⊗ (X ⟶[SSet] Y) : SSet.{v}).obj n))

private lemma const_unit_app {Z : SSet.{v}} (f : 𝟙_ SSet.{v} ⟶ Z) :
    SSet.const (f.app (op ⦋0⦌) PUnit.unit) = f := by
  ext n ⟨⟩
  refine Eq.trans ?_
    (NatTrans.naturality_apply f (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit).symm
  simp

variable (ρ : Hom P Q) (e₀ : (points P) _⦋0⦌)

/-- An element `p` of `P X` *represents* a morphism `α` in the homotopy category of the coherent
points of `Q` from the image of the coherent point `e₀` to the image of `p`, if `α` is the class of
the image of an edge from `e₀` to the vertex given by `p`. -/
@[expose]
def Represents {X : C} (p : (P.obj X) _⦋0⦌) {y : (points Q) _⦋0⦌}
    (α : HomotopyCategory.mk (ρ.pointsMap.app _ e₀) ⟶ HomotopyCategory.mk y) : Prop :=
  ∃ (e : Edge e₀ (pointsVertex X p)) (h : ρ.pointsMap.app _ (pointsVertex X p) = y),
    homMk ((e.map ρ.pointsMap).ofEq rfl h) = α

variable {ρ e₀}

lemma Represents.eq {X : C} {p : (P.obj X) _⦋0⦌} {q : (Q.obj X) _⦋0⦌} {y : (points Q) _⦋0⦌}
    (hy : pointsVertex X q = y)
    {α : HomotopyCategory.mk (ρ.pointsMap.app _ e₀) ⟶ HomotopyCategory.mk y}
    (h : Represents ρ e₀ p α) : (ρ.app X).app _ p = q := by
  obtain ⟨-, h, -⟩ := h
  exact pointsVertex_injective X ((pointsMap_app_pointsVertex ρ X p).symm.trans (h.trans hy.symm))

/-- Every element represents a morphism. -/
lemma exists_represents_of_eq (h₀ : (points P).IsInitialVertex e₀) {X : C} {p : (P.obj X) _⦋0⦌}
    {y : (points Q) _⦋0⦌} (h : ρ.pointsMap.app _ (pointsVertex X p) = y) :
    ∃ α : HomotopyCategory.mk (ρ.pointsMap.app _ e₀) ⟶ HomotopyCategory.mk y,
      Represents ρ e₀ p α := by
  obtain ⟨e⟩ := h₀.nonempty_edge (pointsVertex X p)
  exact ⟨_, e, h, rfl⟩

variable [(points Q).Quasicategory] [LeftFibration ρ.pointsMap]

/-- **Every morphism is represented by an element.** -/
theorem exists_represents {X : C} {q : (Q.obj X) _⦋0⦌} {y : (points Q) _⦋0⦌}
    (hy : pointsVertex X q = y)
    (α : HomotopyCategory.mk (ρ.pointsMap.app _ e₀) ⟶ HomotopyCategory.mk y) :
    ∃ p, (ρ.app X).app _ p = q ∧ Represents ρ e₀ p α := by
  subst hy
  obtain ⟨a, rfl⟩ := homMk_surjective α
  obtain ⟨p, hp, e, he⟩ := LeftFibration.exists_edge_lift ρ.pointsMap a
  obtain ⟨p, rfl⟩ := exists_pointsVertex_eq (X := X) p (by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (show ρ.pointsMap ≫ pointsπ Q = pointsπ P from rfl) (op ⦋0⦌)) p
    exact h.symm.trans ((congrArg _ hp).trans (pointsπ_app_pointsVertex X q)))
  have h : Represents ρ e₀ p (homMk a) := ⟨e, hp, congrArg homMk (Edge.ext
    ((Edge.ofEq_edge _ _ _).trans ((Edge.map_edge _ _).trans he)))⟩
  exact ⟨p, h.eq rfl, h⟩

/-- **Elements that represent the same morphism are homotopic in the fiber.** -/
theorem Represents.exists_edge {X : C} {p p' : (P.obj X) _⦋0⦌} {q : (Q.obj X) _⦋0⦌}
    {y : (points Q) _⦋0⦌} (hy : pointsVertex X q = y)
    {α : HomotopyCategory.mk (ρ.pointsMap.app _ e₀) ⟶ HomotopyCategory.mk y}
    (h : Represents ρ e₀ p α) (h' : Represents ρ e₀ p' α) :
    ∃ e : Edge p p', (ρ.app X).app _ e.edge = (Q.obj X).σ 0 q := by
  subst hy
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨e', he', h⟩ := h'
  obtain ⟨t, ht⟩ := LeftFibration.exists_edge_of_homMk_comp_eq ρ.pointsMap e' e
    (t := Edge.id (pointsVertex X q)) ((Edge.ofEq_edge _ rfl he').trans (Edge.map_edge _ _))
    ((Edge.ofEq_edge _ rfl he).trans (Edge.map_edge _ _))
    ((congrArg (_ ≫ ·) (homMk_id _)).trans ((Category.comp_id _).trans h))
  exact exists_edge_of_pointsMap_eq ρ t ht

omit [(points Q).Quasicategory] [LeftFibration ρ.pointsMap] in
/-- **Naturality.** The composite of the morphism represented by `p` with the edge given by a
morphism of a strictly compatible family is represented by the image of `p`. -/
theorem Represents.comp {L : Type (max u v)} [SmallCategory L] {T : L ⥤ C}
    [(points P).Quasicategory] [(points Q).Quasicategory]
    (m : CompatibleVertices T Q) {l l' : L} (g : l ⟶ l')
    {p : (P.obj (T.obj l)) _⦋0⦌} {α : HomotopyCategory.mk (ρ.pointsMap.app _ e₀) ⟶
      HomotopyCategory.mk (m.toPoints.app _ (nerveEquiv.symm l))} (h : Represents ρ e₀ p α) :
    Represents ρ e₀ ((P.toFunctor.map (T.map g)).app _ p)
      (α ≫ homMk ((nerve.edgeMk g).map m.toPoints)) := by
  have hp : (ρ.app (T.obj l)).app _ p = m.vertex l := by
    obtain ⟨-, h, -⟩ := h
    exact pointsVertex_injective _ ((pointsMap_app_pointsVertex ρ _ p).symm.trans
      (h.trans (m.toPoints_app_vertex l)))
  let D := AsSmall.{max u v} (Fin 2)
  let σ : D ⥤ L := AsSmall.down ⋙ ComposableArrows.mk₁ g
  let d (k : Fin 2) : D := AsSmall.up.obj k
  let z (i : D) : (d 0 : D) ⟶ i := AsSmall.up.map (homOfLE (Fin.zero_le _))
  let m' : CompatibleVertices (σ ⋙ T) P :=
    { app i := (SSet.const p : 𝟙_ SSet.{v} ⟶ _) ≫ P.toFunctor.map (T.map (σ.map (z i)))
      comp_map {i j} f := by
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((P.toFunctor.map_comp _ _).symm.trans (congrArg P.toFunctor.map ?_)))
        refine (T.map_comp _ _).symm.trans (congrArg T.map ?_)
        exact (σ.map_comp _ _).symm.trans (congrArg σ.map
          (ULift.ext (Subsingleton.elim _ _))) }
  have hm : m'.postcomp ρ = m.restrict σ := by
    ext1
    funext i
    have h₁ : (SSet.const p : 𝟙_ SSet.{v} ⟶ _) ≫ ρ.app (T.obj l) = m.app l := by
      rw [const_comp, hp, const_unit_app]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ρ.toFunctor_map_app _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    exact m.comp_map (l := l) (σ.map (z i))
  have hv (i : D) : m'.vertex i = (P.toFunctor.map (T.map (σ.map (z i)))).app _ p :=
    congrArg ((P.toFunctor.map (T.map (σ.map (z i)))).app (op ⦋0⦌)) (by simp; rfl)
  have hv₀ : m'.toPoints.app (op ⦋0⦌) (nerveEquiv.symm (d 0)) =
      pointsVertex (T.obj l) p := by
    refine (CompatibleVertices.toPoints_app_vertex m' (d 0)).trans (congrArg (pointsVertex (T.obj l))
      ((hv (d 0)).trans ?_))
    have h₁ : σ.map (z (d 0)) = 𝟙 l :=
      (congrArg σ.map (ULift.ext (Subsingleton.elim _ _))).trans (σ.map_id _)
    refine (congrArg (fun a ↦ (P.toFunctor.map (T.map a)).app (op ⦋0⦌) p) h₁).trans ?_
    have h₂ : P.toFunctor.map (T.map (𝟙 l)) = 𝟙 _ :=
      (congrArg P.toFunctor.map (T.map_id l)).trans (P.toFunctor.map_id _)
    exact congrArg (fun a ↦ a.app (op ⦋0⦌) p) h₂
  have hv₁ : m'.toPoints.app (op ⦋0⦌) (nerveEquiv.symm (d 1)) =
      pointsVertex (T.obj l') ((P.toFunctor.map (T.map g)).app _ p) :=
    (CompatibleVertices.toPoints_app_vertex m' (d 1)).trans (congrArg (pointsVertex (T.obj l'))
      (hv (d 1)))
  let ε := ((nerve.edgeMk (z (d 1))).map m'.toPoints).ofEq hv₀ hv₁
  obtain ⟨e, he, rfl⟩ := h
  obtain ⟨c, hc⟩ := homMk_surjective (homMk e ≫ homMk ε)
  have hρ : m'.toPoints ≫ ρ.pointsMap = nerveMap σ ≫ m.toPoints := by
    rw [CompatibleVertices.toPoints_comp_pointsMap, hm,
      CompatibleVertices.nerveMap_comp_toPoints]
  have hε : (ε.map ρ.pointsMap).edge = ((nerve.edgeMk g).map m.toPoints).edge := by
    have h₁ := (Edge.map_edge _ _).symm.trans ((congrArg Edge.edge
      (nerve.edgeMk_map_nerveMap σ (z (d 1)))).trans (Edge.ofEq_edge _ _ _))
    refine (congrArg (ρ.pointsMap.app (op ⦋1⦌)) ((Edge.ofEq_edge _ hv₀ hv₁).trans
      (Edge.map_edge _ _))).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hρ (op ⦋1⦌)) _).trans ?_
    exact congrArg (m.toPoints.app (op ⦋1⦌)) h₁
  have hy : ρ.pointsMap.app _ (pointsVertex _ ((P.toFunctor.map (T.map g)).app _ p)) =
      m.toPoints.app (op ⦋0⦌) (nerveEquiv.symm l') := by
    rw [← (ε.map ρ.pointsMap).tgt_eq, hε, ((nerve.edgeMk g).map m.toPoints).tgt_eq]
  refine ⟨c, hy, (homMk_comp_homMk_eq_of_edge_eq (Edge.ofEq_edge (e.map ρ.pointsMap) rfl he).symm
    hε (Edge.ofEq_edge (c.map ρ.pointsMap) rfl hy).symm ?_).symm⟩
  rw [← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk,
    ← mapHomotopyCategory_map_homMk, hc]
  exact (CategoryTheory.Functor.map_comp _ _ _).symm

end CategoryTheory.SimplicialCopresheaf

end
