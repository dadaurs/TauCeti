/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialNerve.CographHomotopy
public import TauCeti.AlgebraicTopology.Quasicategory.CorepresentableDiagram
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CorepresentedPoint
import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.InitialSection
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory

/-!
# Strict association of corepresentable diagrams

Let `Θ` be a contravariant diagram on `L` of simplicial copresheaves on `D`, weakly corepresented by
elements `r l` of `Θ(l)(a l)`, and let `E : I ⥤ L` be a functor. A functor `s : N(I) ⟶ N(D)` with a
section `t` of coherent points of `Θ` along `s` is strictly associated with `Θ` if the coherent
points of `t` at the identities of the objects `E i` are initial. We prove that such pairs exist,
and that `s` then corepresents `E ⋙ Θ`.

## Main definitions

* `CategoryTheory.CopresheafDiagram.ConeSection.IsInitial`: the values of the section at the
  identities are initial.

## Main results

* `CategoryTheory.CopresheafDiagram.exists_coneSection_isInitial`
* `CategoryTheory.CopresheafDiagram.ConeSection.IsInitial.corepresents`

## References

* J. Lurie, *Higher Topos Theory*, Propositions 2.4.4.9 and 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Simplicial
  Opposite SimplicialNerve SSet SimplicialCopresheaf SimplicialCategory HomotopyCategory

universe v u

namespace CategoryTheory.CopresheafDiagram

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]
  {I : Type (max u v)} [SmallCategory I]

/-- The coherent points of the copresheaves of a diagram. -/
@[expose, simps]
def pointsFunctor (Θ : CopresheafDiagram L D) : Lᵒᵖ ⥤ SSet.{max u v} where
  obj l := points (Θ.obj l.unop)
  map f := (Θ.map f.unop).pointsMap
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨F, a⟩ ↦
    congrArg (Sigma.mk F) (CoherentPoint.ext fun i ↦
      (congrArg (a.app i ≫ ·) (Θ.map_id _ _)).trans (Category.comp_id _)))
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun ⟨F, a⟩ ↦
    congrArg (Sigma.mk F) (CoherentPoint.ext fun i ↦
      (congrArg (a.app i ≫ ·) (Θ.map_comp _ _ _)).trans (Category.assoc _ _ _).symm))

variable {Θ : CopresheafDiagram L D} {E : I ⥤ L}

/-- The values of the section at the identities are initial coherent points. -/
@[expose]
def ConeSection.IsInitial {s : nerve I ⟶ SimplicialNerve D} (t : ConeSection Θ E s) : Prop :=
  ∀ i, (points (Θ.obj (E.obj i))).IsInitialVertex
    ((t.app (E.obj i)).app _ (nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i)))))

variable [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] {a : L → D}
  {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}

variable (E) in
/-- **Existence of strictly associated functors.** -/
theorem exists_coneSection_isInitial (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (Cograph.corepMap Θ (r l) Y)) :
    ∃ (s : nerve I ⟶ SimplicialNerve D) (t : ConeSection Θ E s), t.IsInitial := by
  let p : Θ.pointsFunctor ⟶ (Functor.const _).obj (SimplicialNerve D) :=
    { app l := pointsπ (Θ.obj l.unop)
      naturality _ _ _ := rfl }
  obtain ⟨s, t, h₁, h₂, h₃⟩ := exists_section_of_exists_isInitialVertex (E := E) (p := p)
    fun i ↦ ⟨pointsVertex _ (r (E.obj i)), isInitialVertex_pointsVertex (hΘ _) _ fun Y ↦ by
      exact (congrArg IsWeakHomotopyEquivalence (Cograph.corepMap_eq _ Y)).mp (hr _ Y)⟩
  exact ⟨s, ⟨t, h₁, fun f ↦ h₂ f⟩, h₃⟩

private lemma homMk_comp_eq {N J : SSet.{u}} [Quasicategory N] [Quasicategory J] (G : N ⟶ J)
    {x x' : J _⦋0⦌} {d y z : N _⦋0⦌} {ρ : Edge x (G.app _ d)} {g : Edge d y}
    {η : Edge x (G.app _ y)} {c : Edge x' (G.app _ z)}
    (h : homMk ρ ≫ homMk (g.map G) = homMk η) (hx : x = x') (hy : y = z)
    (hc : c.edge = η.edge) :
    homMk (ρ.ofEq hx rfl) ≫ homMk ((g.ofEq rfl hy).map G) = homMk c := by
  subst hx hy
  obtain rfl : c = η := Edge.ext hc
  exact h

/-- **Strictly associated functors corepresent the diagram.** -/
theorem ConeSection.IsInitial.corepresents {s : nerve I ⟶ SimplicialNerve D}
    {t : ConeSection Θ E s} (ht : t.IsInitial) (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (Cograph.corepMap Θ (r l) Y)) :
    Cograph.Corepresents Θ r E s := by
  obtain ⟨U, hU⟩ := t.exists_homotopy
  have := Cograph.kanComplex_sHom hΘ
  have key (i : I) : ∃ e : Edge ((vertexEquiv D).symm (a (E.obj i)))
      (s.app _ (nerveEquiv.symm i)), e.IsEquivalence ∧
      homMk ((Cograph.elementEdge (r (E.obj i))).ofEq
        (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ Cograph.inl Θ) i).symm rfl) ≫
          homMk (e.map (simplicialNerveMap (Cograph.inr Θ))) =
            homMk (U.component (nerveEquiv.symm i)) := by
    let x : (nerve (StructuredArrow (E.obj i) E)) _⦋0⦌ :=
      nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i)))
    let p := (t.app (E.obj i)).app _ x
    have hp : pointsVertex _ _ = p := pointsVertex_vertex p
    have hr' : (points (Θ.obj (E.obj i))).IsInitialVertex (pointsVertex _ (r (E.obj i))) :=
      isInitialVertex_pointsVertex (hΘ _) _ fun Y ↦ by
        exact (congrArg IsWeakHomotopyEquivalence (Cograph.corepMap_eq _ Y)).mp (hr _ Y)
    have hp' : (points (Θ.obj (E.obj i))).IsInitialVertex (pointsVertex _ p.2.vertex) := by
      rw [hp]
      exact ht i
    obtain ⟨e⟩ := hr'.nonempty_edge (pointsVertex _ p.2.vertex)
    have he : e.IsEquivalence := (hr'.nonempty_invStruct hp' e).some.isEquivalence
    obtain ⟨g, hg, h⟩ := exists_edge_act e
    have hs : (vertexEquiv D).symm (p.1.obj ⟨⟨0⟩⟩) = s.app (op ⦋0⦌) (nerveEquiv.symm i) := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (t.app_π (E.obj i)) (op ⦋0⦌)) x
      have h₂ := congrArg ((pointsπ _).app (op ⦋0⦌)) hp
      refine (pointsπ_app_pointsVertex _ _).symm.trans (h₂.trans (h₁.trans ?_))
      exact congrArg (s.app (op ⦋0⦌)) (nerveMap_app_nerveEquiv_symm _ _)
    refine ⟨(edgeMk g).ofEq rfl hs, ?_, ?_⟩
    · refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (he.map (pointsπ _))
      exact ((Edge.map_edge _ _).trans hg).trans (Edge.ofEq_edge _ _ _).symm
    · refine homMk_comp_eq _ (Cograph.homMk_elementEdge_comp_edgeMk (y := p.2.vertex) hΘ ?_) _
        hs ?_
      · rw [Cograph.corepMap_eq]
        exact h
      · refine (hU i).trans ?_
        exact congrArg (fun z ↦ (Cograph.elementEdge z).edge) (CoherentPoint.vertex_eq p.2).symm
  choose e he using key
  exact ⟨U, e, he⟩

end CategoryTheory.CopresheafDiagram
