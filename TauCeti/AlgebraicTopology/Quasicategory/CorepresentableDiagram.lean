/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialCategory.Cograph
public import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTransport
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Comma
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Criterion
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalTransformation
import TauCeti.AlgebraicTopology.Quasicategory.PointwiseEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.AdjointLift
import TauCeti.AlgebraicTopology.SimplicialNerve.HomotopicMorphisms
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialNerve.WeakComma

/-!
# Coherent diagrams of corepresenting objects

Let `D` be a locally Kan simplicial category and let `Θ` be a contravariant diagram on a category
`L` of Kan-valued simplicial copresheaves on `D`. Suppose that each `Θ(l)` is weakly corepresented
by an object `a l` of `D`: there is an element `r l` of `Θ(l)(a l)` such that the maps `Hom(a l, Y)
⟶ Θ(l)(Y)` are weak homotopy equivalences. Then the objects `a l` are the values, up to equivalence,
of a functor from the nerve of `L` to the simplicial nerve of `D`.

We prove this relative to a category `B`. Let `πD : D ⥤ B` be a locally constant functor inducing a
categorical fibration of nerves, let `πL : L ⥤ B` be a functor, and let `deg` be a compatible degree
of the elements of `Θ`, for which the elements `r l` are isomorphisms. Then the diagram can be
chosen strictly over that given by `πL`. This produces sections of coCartesian fibrations, such as
algebras in a symmetric monoidal `∞`-category, from strict diagrams of functors.

## Main definitions

* `CategoryTheory.CopresheafDiagram.Cograph.corepMap Θ r Y`: the map `Hom(d, Y) ⟶ Θ(l)(Y)` given by
  an element `r` of `Θ(l)(d)`.

## Main results

* `CategoryTheory.CopresheafDiagram.Cograph.exists_isInitialVertex_comma_inr`: the inclusion of `D`
  in the cograph of `Θ` has a left adjoint.
* `CategoryTheory.CopresheafDiagram.Cograph.exists_diagram_of_isWeakHomotopyEquivalence`.
* `CategoryTheory.CopresheafDiagram.Cograph.Corepresents.exists_edges`: the values of such a diagram
  on morphisms.

## References

* J. Lurie, *Higher Topos Theory*, §2.3.1 and Proposition 5.2.4.2.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial SimplicialNerve SSet

universe v u

namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {I : Type (max u v)}
  [SmallCategory I] (T : I ⥤ C)

lemma nerveToSimplicialNerve_app_apply (n : SimplexCategoryᵒᵖ) (σ : (nerve I).obj n) :
    (nerveToSimplicialNerve T).app n σ =
      (fromNerve C).app n ((show Fin (n.unop.len + 1) ⥤ I from σ) ⋙ T) :=
  (fromNerve_app_apply _ _ _).symm

/-- The values of `nerveToSimplicialNerve` on vertices. -/
lemma nerveToSimplicialNerve_app_nerveEquiv_symm (i : I) :
    (nerveToSimplicialNerve T).app (op ⦋0⦌) (nerveEquiv.symm i) =
      (vertexEquiv C).symm (T.obj i) := by
  rw [vertexEquiv_symm_apply]
  exact (nerveToSimplicialNerve_app_apply T _ _).trans
    (congrArg ((fromNerve C).app _) (ComposableArrows.ext₀ rfl))

/-- The values of `nerveToSimplicialNerve` on edges. -/
lemma edgeMk_map_nerveToSimplicialNerve_edge {i j : I} (f : i ⟶ j) :
    ((nerve.edgeMk f).map (nerveToSimplicialNerve T)).edge = (edgeMk (T.map f)).edge := by
  rw [edgeMk_edge]
  refine (Edge.map_edge _ _).trans ((congrArg _ (nerve.edgeMk_edge f)).trans ?_)
  exact (nerveToSimplicialNerve_app_apply T _ _).trans (congrArg ((fromNerve C).app _)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- The projection of `nerveToSimplicialNerve T` to the nerve of a category. -/
lemma nerveToSimplicialNerve_projection {B : Type (max u v)} [SmallCategory B] (π : C ⥤ B)
    [IsLocallyConstant π] : nerveToSimplicialNerve T ≫ projection π = nerveMap (T ⋙ π) := by
  ext n σ
  refine (congrArg ((projection π).app n) (nerveToSimplicialNerve_app_apply T n σ)).trans ?_
  exact projection_app_fromNerve π _ _

end

namespace CopresheafDiagram.Cograph

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]
  (Θ : CopresheafDiagram L D)

lemma simplicialNerveMap_inr_app_vertexEquiv_symm (d : D) :
    (simplicialNerveMap (inr Θ)).app _ ((vertexEquiv D).symm d) =
      (vertexEquiv _).symm (right d) :=
  simplicialNerveMap_app_vertexEquiv_symm _ _

lemma edgeMk_map_simplicialNerveMap_inr_edge {d d' : D} (f : d ⟶ d') :
    ((edgeMk f).map (simplicialNerveMap (inr Θ))).edge =
      (edgeMk (x := (right d : Cograph Θ)) (y := right d') (homEquiv' _ _ f)).edge := by
  rw [edgeMk_map_simplicialNerveMap]
  rfl

variable {Θ} {B : Type (max u v)} [SmallCategory B] {πL : L ⥤ B} {πD : D ⥤ B}
  [IsLocallyConstant πD] {deg : ∀ (l : L) (d : D), ((Θ.obj l).obj d) _⦋0⦌ → (πL.obj l ⟶ πD.obj d)}

lemma simplicialNerveMap_inr_projection (h₁) (h₂) [IsLocallyConstant (desc πL πD deg h₁ h₂)] :
    simplicialNerveMap (inr Θ) ≫ projection (desc πL πD deg h₁ h₂) = projection πD := by
  ext n G
  change (projection (desc πL πD deg h₁ h₂)).app n ((simplicialNerveMap (inr Θ)).app n G) = _
  rw [simplicialNerveMap_app]
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change πD.map _ = πD.map _
  refine congrArg πD.map ((Equiv.symm_apply_eq _).2 ?_)
  refine Eq.trans ?_ (homEquiv'_toFunctor_map G _).symm
  exact (homEquiv'_apply _).symm.trans (homEquiv'_toFunctor_map _ _)

variable (Θ) in
/-- The map from the mapping simplicial sets of `D` to the values of `Θ(l)` given by an element. -/
noncomputable def corepMap {l : L} {d : D} (r : ((Θ.obj l).obj d) _⦋0⦌) (Y : D) :
    (d ⟶[SSet] Y) ⟶ (Θ.obj l).obj Y :=
  lift (SSet.const r) (𝟙 _) ≫ (Θ.obj l).act d Y

lemma corepMap_eq {l : L} {d : D} (r : ((Θ.obj l).obj d) _⦋0⦌) (Y : D) :
    corepMap Θ r Y = lift (SSet.const r) (𝟙 _) ≫ (Θ.obj l).act d Y := (rfl)

lemma corepMap_app_apply {l : L} {d : D} (r : ((Θ.obj l).obj d) _⦋0⦌) (Y : D)
    {n : SimplexCategoryᵒᵖ} (f : (d ⟶[SSet] Y).obj n) :
    (corepMap Θ r Y).app n f = ((Θ.obj l).act d Y).app n
      (((Θ.obj l).obj d).map (SimplexCategory.const n.unop ⦋0⦌ 0).op r, f) := by
  have : (SSet.const r : (d ⟶[SSet] Y) ⟶ _).app n f =
      ((Θ.obj l).obj d).map (SimplexCategory.const n.unop ⦋0⦌ 0).op r := by
    simp
  exact congrArg (fun a ↦ ((Θ.obj l).act d Y).app n (a, f)) this

lemma corepMap_app_homEquiv' {l : L} {d : D} (r : ((Θ.obj l).obj d) _⦋0⦌) {Y : D} (f : d ⟶ Y) :
    (corepMap Θ r Y).app _ (homEquiv' d Y f) =
      (homOfElement r ≫ (homEquiv' d Y f : (right d : Cograph Θ) ⟶ right Y) :
        (left l : Cograph Θ) ⟶ right Y) := by
  have : (SSet.const r : (d ⟶[SSet] Y) ⟶ _).app _ (homEquiv' d Y f) = r := by
    simp
  exact congrArg (fun a ↦ ((Θ.obj l).act d Y).app _ (a, homEquiv' d Y f)) this

lemma inr_map_comp_eHomWhiskerRight {l : L} {d : D} (r : ((Θ.obj l).obj d) _⦋0⦌) (Y : D) :
    (inr Θ).map d Y ≫ eHomWhiskerRight SSet (homOfElement r) (right Y) = corepMap Θ r Y := by
  ext n x
  rfl

section

variable [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] {a : L → D}
  {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}

/-- If the copresheaves of a diagram are weakly corepresentable, the inclusion of `D` in the cograph
has a left adjoint after passing to simplicial nerves. -/
theorem exists_isInitialVertex_comma_inr
    (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (corepMap Θ (r l) Y))
    (x : (SimplicialNerve (Cograph Θ)) _⦋0⦌) :
    ∃ z, (comma (simplicialNerveMap (inr Θ)) x).IsInitialVertex z := by
  obtain ⟨x, rfl⟩ := (vertexEquiv _).symm.surjective x
  have := kanComplex_sHom hΘ
  rcases x with l | d
  · obtain ⟨z, hz, -⟩ := exists_isInitialVertex_comma_of_isWeakHomotopyEquivalence (inr Θ)
      (X := left l) (S := a l) (fun Y ↦ hΘ l Y) (homOfElement (r l)) fun Y ↦ by
        exact (congrArg IsWeakHomotopyEquivalence
          (inr_map_comp_eHomWhiskerRight (r l) Y)).mpr (hr l Y)
    exact ⟨z, hz⟩
  · obtain ⟨z, hz, -⟩ := exists_isInitialVertex_comma_of_isWeakHomotopyEquivalence (inr Θ)
      (X := right d) (S := d) (fun Y ↦ inferInstance) (𝟙 _) fun Y ↦ by
        have h : (inr Θ).map d Y ≫ eHomWhiskerRight SSet (𝟙 (right d : Cograph Θ)) (right Y) =
            𝟙 _ := (congrArg (_ ≫ ·) (eHomWhiskerRight_id SSet _ _)).trans (Category.comp_id _)
        exact (congrArg IsWeakHomotopyEquivalence h).mpr
          (inferInstanceAs (IsWeakHomotopyEquivalence (𝟙 (d ⟶[SSet] Y))))
    exact ⟨z, hz⟩

/-- The edge of the nerve of the cograph given by an element, with the target in the image of the
nerve of `D`. -/
@[expose]
noncomputable def elementEdge {l : L} {d : D} (x : ((Θ.obj l).obj d) _⦋0⦌) :
    Edge ((vertexEquiv (Cograph Θ)).symm (left l))
      ((simplicialNerveMap (inr Θ)).app _ ((vertexEquiv D).symm d)) :=
  (edgeMk (homOfElement x)).ofEq rfl (simplicialNerveMap_inr_app_vertexEquiv_symm Θ d).symm

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
lemma elementEdge_edge {l : L} {d : D} (x : ((Θ.obj l).obj d) _⦋0⦌) :
    (elementEdge x).edge = (edgeMk (homOfElement x)).edge :=
  Edge.ofEq_edge _ rfl (simplicialNerveMap_inr_app_vertexEquiv_symm Θ d).symm

open HomotopyCategory

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
private lemma homMk_elementEdge_comp {l : L} {d Y : D} (x : ((Θ.obj l).obj d) _⦋0⦌) (f : d ⟶ Y) :
    homMk (elementEdge x) ≫ homMk ((edgeMk f).map (simplicialNerveMap (inr Θ))) =
      homMk (elementEdge ((corepMap Θ x Y).app _ (homEquiv' d Y f))) := by
  have h : (edgeMk f).map (simplicialNerveMap (inr Θ)) =
      (edgeMk (x := (right d : Cograph Θ)) (y := right Y) (homEquiv' _ _ f)).ofEq
        (simplicialNerveMap_inr_app_vertexEquiv_symm Θ d).symm
        (simplicialNerveMap_inr_app_vertexEquiv_symm Θ Y).symm :=
    Edge.ext ((edgeMk_map_simplicialNerveMap_inr_edge Θ f).trans (Edge.ofEq_edge _ _ _).symm)
  rw [h, elementEdge, elementEdge, Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff]
  exact (homMk_edgeMk_comp (C := Cograph Θ) (homOfElement x) (z := right Y) _).trans
    (congrArg (fun f ↦ homMk (edgeMk f)) (corepMap_app_homEquiv' x f).symm)

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
private lemma homMk_edgeMk_comp_elementEdge {l l' : L} {d : D} (f : l ⟶ l')
    (x : ((Θ.obj l').obj d) _⦋0⦌) :
    homMk (edgeMk ((inl Θ).map f)) ≫ homMk (elementEdge x) =
      homMk (elementEdge (((Θ.map f).app d).app _ x)) :=
  (Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff (edgeMk ((inl Θ).map f)) (edgeMk (homOfElement x))
    (edgeMk (homOfElement (((Θ.map f).app d).app _ x))) rfl rfl _).2 (homMk_edgeMk_comp _ _)

private lemma homMk_elementEdge_eq_iff (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X)) {l : L}
    {d : D} {x y : ((Θ.obj l).obj d) _⦋0⦌} :
    homMk (elementEdge x) = homMk (elementEdge y) ↔ Nonempty (Edge x y) := by
  have := kanComplex_sHom hΘ
  have key : homMk (elementEdge x) = homMk (elementEdge y) ↔
      homMk (edgeMk (homOfElement x)) = homMk (edgeMk (homOfElement y)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ homMk_ofEq_congr h _ _⟩
    exact homMk_ofEq_congr h rfl (simplicialNerveMap_inr_app_vertexEquiv_symm Θ d)
  refine key.trans ((homMk_edgeMk_eq_iff (C := Cograph Θ)).trans ?_)
  rw [homEquiv'_apply, homEquiv'_apply]
  rfl

/-- An element homotopic to the image of another under a morphism is the composite with this
morphism, in the homotopy category of the nerve of the cograph. -/
lemma homMk_elementEdge_comp_edgeMk (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X)) {l : L}
    {d Y : D} {x : ((Θ.obj l).obj d) _⦋0⦌} {f : d ⟶ Y} {y : ((Θ.obj l).obj Y) _⦋0⦌}
    (h : Nonempty (Edge y ((corepMap Θ x Y).app _ (homEquiv' d Y f)))) :
    homMk (elementEdge x) ≫ homMk ((edgeMk f).map (simplicialNerveMap (inr Θ))) =
      homMk (elementEdge y) :=
  (homMk_elementEdge_comp x f).trans ((homMk_elementEdge_eq_iff hΘ).2 h).symm

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
private lemma elementEdge_surjective {l : L} {d : D}
    (e : Edge ((vertexEquiv (Cograph Θ)).symm (left l))
      ((simplicialNerveMap (inr Θ)).app _ ((vertexEquiv D).symm d))) :
    ∃ x : ((Θ.obj l).obj d) _⦋0⦌, elementEdge x = e := by
  obtain ⟨x, hx⟩ := edgeMk_surjective
    (e.ofEq rfl (simplicialNerveMap_inr_app_vertexEquiv_symm Θ d))
  refine ⟨x, Edge.ext ?_⟩
  refine (elementEdge_edge x).trans ?_
  exact (congrArg Edge.edge hx).trans (Edge.ofEq_edge _ _ _)

private lemma bijective_homMk_elementEdge (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X)) {l : L}
    {d : D} (x : ((Θ.obj l).obj d) _⦋0⦌) (hx : ∀ Y, IsWeakHomotopyEquivalence (corepMap Θ x Y))
    (y : (SimplicialNerve D) _⦋0⦌) : Function.Bijective
      fun f : HomotopyCategory.mk ((vertexEquiv D).symm d) ⟶ HomotopyCategory.mk y ↦
        homMk (elementEdge x) ≫ (mapHomotopyCategory (simplicialNerveMap (inr Θ))).map f := by
  obtain ⟨Y, rfl⟩ := (vertexEquiv D).symm.surjective y
  have := kanComplex_sHom hΘ
  have := hx Y
  have := hΘ l Y
  have hπ := IsWeakHomotopyEquivalence.bijective_mapπ₀ (corepMap Θ x Y)
  refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := homMk_surjective f
    obtain ⟨g, rfl⟩ := homMk_surjective g
    obtain ⟨f, rfl⟩ := edgeMk_surjective f
    obtain ⟨g, rfl⟩ := edgeMk_surjective g
    have h' := (homMk_elementEdge_comp x f).symm.trans (h.trans (homMk_elementEdge_comp x g))
    rw [homMk_elementEdge_eq_iff hΘ, ← π₀.mk_eq_mk_iff_nonempty_edge] at h'
    rw [homMk_edgeMk_eq_iff, ← π₀.mk_eq_mk_iff_nonempty_edge]
    exact hπ.1 h'
  · obtain ⟨g, rfl⟩ := homMk_surjective g
    obtain ⟨g, rfl⟩ := elementEdge_surjective g
    obtain ⟨c, hc⟩ := hπ.2 (π₀.mk g)
    obtain ⟨c, rfl⟩ := π₀.mk_surjective c
    obtain ⟨f, rfl⟩ := (homEquiv' d Y).surjective c
    refine ⟨homMk (edgeMk f), (homMk_elementEdge_comp x f).trans ?_⟩
    refine (homMk_elementEdge_eq_iff hΘ).2 ?_
    rw [← π₀.mk_eq_mk_iff_nonempty_edge]
    exact hc

private lemma bijective_ofEq {X Y : SSet.{u}} (G : X ⟶ Y) {v v' : Y _⦋0⦌} {d : X _⦋0⦌}
    (e : Edge v (G.app _ d)) (h : v = v') (y : X _⦋0⦌) (hb : Function.Bijective
      fun f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y ↦
        homMk e ≫ (mapHomotopyCategory G).map f) : Function.Bijective
      fun f : HomotopyCategory.mk d ⟶ HomotopyCategory.mk y ↦
        homMk (e.ofEq h rfl) ≫ (mapHomotopyCategory G).map f := by
  subst h
  exact hb

omit [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)] in
variable (Θ r) in
/-- A functor `s : I ⟶ D` of `∞`-categories *corepresents* the diagram `E ⋙ Θ` of copresheaves,
weakly corepresented by elements `r l` of `Θ(l)(a l)`, if there is a natural transformation from
the diagram `E`, viewed in the cograph, to `s`, whose components are the elements `r l` up to
equivalences `a (E i) ≃ s i`. -/
@[expose]
def Corepresents {I : Type (max u v)} [SmallCategory I] (E : I ⥤ L)
    (s : nerve I ⟶ SimplicialNerve D) : Prop :=
  ∃ (U : Homotopy (nerveToSimplicialNerve (E ⋙ inl Θ)) (s ≫ simplicialNerveMap (inr Θ)))
    (e : ∀ i, Edge ((vertexEquiv D).symm (a (E.obj i))) (s.app _ (nerveEquiv.symm i))),
    ∀ i, (e i).IsEquivalence ∧
      homMk ((elementEdge (r (E.obj i))).ofEq
        (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm rfl) ≫
          homMk ((e i).map (simplicialNerveMap (inr Θ))) = homMk (U.component (nerveEquiv.symm i))

/-- A morphism `g : a i ⟶ a j` for which the elements `r i · g` and `f^* (r j)` are homotopic
represents `f` in the homotopy category of the nerve of the cograph. -/
private lemma homMk_elementEdge_comp_eq (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌} {I : Type (max u v)} [SmallCategory I] (E : I ⥤ L)
    {i j : I} (f : i ⟶ j) {g : a (E.obj i) ⟶ a (E.obj j)}
    (hg : Nonempty (Edge ((corepMap Θ (r (E.obj i)) _).app _ (homEquiv' _ _ g))
      (((Θ.map (E.map f)).app _).app _ (r (E.obj j))))) :
    homMk ((elementEdge (r (E.obj i))).ofEq
        (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm rfl) ≫
          (mapHomotopyCategory (simplicialNerveMap (inr Θ))).map (homMk (edgeMk g)) =
      homMk ((nerve.edgeMk f).map (nerveToSimplicialNerve (E ⋙ inl Θ))) ≫
        homMk ((elementEdge (r (E.obj j))).ofEq
          (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) j).symm rfl) := by
  have hT (i) := (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm
  have h₅ := (Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff _ _ _ (hT i) rfl
    rfl).2 (homMk_elementEdge_comp (r (E.obj i)) g)
  have h₆ := (Edge.homMk_ofEq_comp_homMk_ofEq_eq_iff _ _ _ (hT i) (hT j) rfl).2
    (homMk_edgeMk_comp_elementEdge (E.map f) (r (E.obj j)))
  have h₇ : (nerve.edgeMk f).map (nerveToSimplicialNerve (E ⋙ inl Θ)) =
      (edgeMk ((inl Θ).map (E.map f))).ofEq (hT i) (hT j) :=
    Edge.ext ((edgeMk_map_nerveToSimplicialNerve_edge _ f).trans (Edge.ofEq_edge _ _ _).symm)
  rw [h₇]
  refine h₅.trans (Eq.trans ?_ h₆.symm)
  exact homMk_ofEq_congr ((homMk_elementEdge_eq_iff hΘ).2 hg) _ _

private lemma comp_map_comp_eq {A : Type*} [Category* A] {B : Type*} [Category* B] (G : A ⥤ B)
    {x y : B} {c c' d d' : A} {ρ : x ⟶ G.obj c} {ρ' : y ⟶ G.obj c'} {e : c ⟶ d} {e' : c' ⟶ d'}
    {v : x ⟶ G.obj d} {v' : y ⟶ G.obj d'} (h : ρ ≫ G.map e = v) (h' : ρ' ≫ G.map e' = v')
    {t : x ⟶ y} {g : c ⟶ c'} (hg : ρ ≫ G.map g = t ≫ ρ') {s : d ⟶ d'}
    (hs : v ≫ G.map s = t ≫ v') : ρ ≫ G.map (e ≫ s) = ρ ≫ G.map (g ≫ e') := by
  rw [G.map_comp, G.map_comp, reassoc_of% h, reassoc_of% hg, h', hs]

/-- The value of a functor that corepresents a diagram on a morphism `f` is given, up to the
equivalences `e`, by each morphism `g : a i ⟶ a j` for which the elements `r i · g` and `f^* (r j)`
are homotopic. -/
theorem Corepresents.exists_edges (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (corepMap Θ (r l) Y))
    {I : Type (max u v)} [SmallCategory I] {E : I ⥤ L} {s : nerve I ⟶ SimplicialNerve D}
    (hs : Corepresents Θ r E s) :
    ∃ e : ∀ i, Edge ((vertexEquiv D).symm (a (E.obj i))) (s.app _ (nerveEquiv.symm i)),
      (∀ i, (e i).IsEquivalence) ∧
      ∀ ⦃i j : I⦄ (f : i ⟶ j) (g : a (E.obj i) ⟶ a (E.obj j)),
        Nonempty (Edge ((corepMap Θ (r (E.obj i)) _).app _ (homEquiv' _ _ g))
          (((Θ.map (E.map f)).app _).app _ (r (E.obj j)))) →
        homMk (e i) ≫ homMk ((nerve.edgeMk f).map s) = homMk (edgeMk g) ≫ homMk (e j) := by
  have := kanComplex_sHom hΘ
  obtain ⟨U, e, he⟩ := hs
  refine ⟨e, fun i ↦ (he i).1, fun i j f g hg ↦ ?_⟩
  refine (bijective_ofEq _ _ (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm _
    (bijective_homMk_elementEdge hΘ (r (E.obj i)) (hr _) _)).1 ?_
  exact comp_map_comp_eq (mapHomotopyCategory (simplicialNerveMap (inr Θ)))
    (ρ := homMk ((elementEdge (r (E.obj i))).ofEq
      (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm rfl))
    (ρ' := homMk ((elementEdge (r (E.obj j))).ofEq
      (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) j).symm rfl))
    (e := homMk (e i)) (e' := homMk (e j)) (s := homMk ((nerve.edgeMk f).map s))
    (g := homMk (edgeMk g)) (he i).2 (he j).2 (homMk_elementEdge_comp_eq hΘ E f hg)
    (U.homMk_component_naturality (nerve.edgeMk f)).symm

/-- Pointwise equivalent functors are equivalent. -/
private lemma equivalentFunctors_of_homotopy {K Y : SSet.{u}} [Quasicategory Y] {f g : K ⟶ Y}
    (H : Homotopy f g) (h : ∀ x, (H.component x).IsEquivalence) : EquivalentFunctors f g := by
  refine EquivalentFunctors.iff_exists_edge.2 ⟨(ihomEdgeEquiv _ _).symm H, ?_⟩
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
  have hx := h x
  rwa [Homotopy.component_eq_ofEq_map_evalAt, Edge.isEquivalence_ofEq_iff] at hx

/-- **Uniqueness of functors corepresenting a diagram.** -/
theorem Corepresents.equivalentFunctors (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    {r : ∀ l, ((Θ.obj l).obj (a l)) _⦋0⦌}
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (corepMap Θ (r l) Y))
    {I : Type (max u v)} [SmallCategory I] {E : I ⥤ L} {s s' : nerve I ⟶ SimplicialNerve D}
    (hs : Corepresents Θ r E s) (hs' : Corepresents Θ r E s') : EquivalentFunctors s s' := by
  have := kanComplex_sHom hΘ
  let N : QCat.{max u v} := ⟨SimplicialNerve D, inferInstance⟩
  let J : QCat.{max u v} := ⟨SimplicialNerve (Cograph Θ), inferInstance⟩
  let G : N ⟶ J := ObjectProperty.homMk (simplicialNerveMap (inr Θ))
  obtain ⟨F, ⟨adj⟩⟩ := QCat.exists_adjunction_of_forall_isInitialVertex G
    (exists_isInitialVertex_comma_inr hΘ hr)
  have key {s : nerve I ⟶ SimplicialNerve D} (hs : Corepresents Θ r E s) :
      EquivalentFunctors (nerveToSimplicialNerve (E ⋙ inl Θ) ≫ F.hom) s := by
    obtain ⟨U, e, he⟩ := hs
    obtain ⟨H, hH⟩ := adj.exists_homotopy_of_isUniversalArrow U fun x ↦ by
      obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
      refine IsUniversalArrow.comp_isIso (m := (elementEdge (r (E.obj i))).ofEq
        (nerveToSimplicialNerve_app_nerveEquiv_symm (E ⋙ inl Θ) i).symm rfl) (fun y ↦ ?_)
          (homMk (e i)) (he i).1.isIso_homotopyCategoryHomMk (he i).2
      exact bijective_ofEq _ _ _ _ (bijective_homMk_elementEdge hΘ _ (hr _) y)
    exact equivalentFunctors_of_homotopy H hH
  exact (key hs).symm.trans (key hs')

/-- **Diagrams of weakly corepresentable copresheaves.** Let `Θ` be a contravariant diagram of
Kan-valued simplicial copresheaves on `D`, weakly corepresented by elements `r l` of `Θ(l)(a l)`,
with a degree in a category `B` for which the elements `r l` are isomorphisms. There is a functor
`s` to the simplicial nerve of `D`, strictly over the diagram of `B` given by `πL`, with
equivalences `e i : a i ≃ s i` whose degree is the inverse of that of `r i`. Its value on a morphism
`f` is given by each morphism `g : a i ⟶ a j` for which the elements `r i · g` and `f^* (r j)` are
homotopic. -/
theorem exists_diagram_of_isWeakHomotopyEquivalence
    (hΘ : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X))
    (hr : ∀ l Y, IsWeakHomotopyEquivalence (corepMap Θ (r l) Y))
    (h₁ : ∀ {l l' : L} (f : l ⟶ l') (d : D) (x : ((Θ.obj l').obj d) _⦋0⦌),
      deg l d (((Θ.map f).app d).app _ x) = πL.map f ≫ deg l' d x)
    (h₂ : ∀ (l : L) {d d' : D} (x : ((Θ.obj l).obj d) _⦋0⦌) (g : d ⟶ d'),
      deg l d' (((Θ.obj l).act d d').app _ (x, homEquiv' d d' g)) = deg l d x ≫ πD.map g)
    (h₃ : ∀ (l : L) (d : D) (x : ((Θ.obj l).obj d) _⦋1⦌),
      deg l d (((Θ.obj l).obj d).δ 1 x) = deg l d (((Θ.obj l).obj d).δ 0 x))
    (h₄ : ∀ l, IsIso (deg l (a l) (r l))) [CategoricalFibration (projection πD)]
    {I : Type (max u v)} [SmallCategory I] (E : I ⥤ L) :
    ∃ (s : nerve I ⟶ SimplicialNerve D)
      (e : ∀ i, Edge ((vertexEquiv D).symm (a (E.obj i))) (s.app _ (nerveEquiv.symm i))),
      s ≫ projection πD = nerveMap (E ⋙ πL) ∧ (∀ i, (e i).IsEquivalence) ∧
      (∀ i, ∃ u : πD.obj (a (E.obj i)) ⟶ πL.obj (E.obj i), deg _ _ (r (E.obj i)) ≫ u = 𝟙 _ ∧
        ((e i).map (projection πD)).edge = (nerve.edgeMk u).edge) ∧
      (∀ ⦃i j : I⦄ (f : i ⟶ j) (g : a (E.obj i) ⟶ a (E.obj j)),
        Nonempty (Edge ((corepMap Θ (r (E.obj i)) _).app _ (homEquiv' _ _ g))
          (((Θ.map (E.map f)).app _).app _ (r (E.obj j)))) →
        homMk (e i) ≫ homMk ((nerve.edgeMk f).map s) = homMk (edgeMk g) ≫ homMk (e j)) ∧
      Corepresents Θ r E s := by
  have := kanComplex_sHom hΘ
  have := isLocallyConstant_desc h₁ h₂ h₃
  let N : QCat.{max u v} := ⟨SimplicialNerve D, inferInstance⟩
  let J : QCat.{max u v} := ⟨SimplicialNerve (Cograph Θ), inferInstance⟩
  let G : N ⟶ J := ObjectProperty.homMk (simplicialNerveMap (inr Θ))
  obtain ⟨F, ⟨adj⟩⟩ := QCat.exists_adjunction_of_forall_isInitialVertex G
    (exists_isInitialVertex_comma_inr hΘ hr)
  let P := projection (desc πL πD deg h₁ h₂)
  have hP : G.hom ≫ P = projection πD := simplicialNerveMap_inr_projection h₁ h₂
  have : CategoricalFibration (G.hom ≫ P) := by rwa [hP]
  let T : nerve I ⟶ SimplicialNerve (Cograph Θ) := nerveToSimplicialNerve (E ⋙ inl Θ)
  have hT (x : (nerve I) _⦋0⦌) : T.app _ x =
      (vertexEquiv _).symm (left (E.obj (nerveEquiv x))) := by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective x
    exact nerveToSimplicialNerve_app_nerveEquiv_symm _ _
  let r' (x : (nerve I) _⦋0⦌) : Edge (T.app _ x)
      (G.hom.app _ ((vertexEquiv D).symm (a (E.obj (nerveEquiv x))))) :=
    (elementEdge (r (E.obj (nerveEquiv x)))).ofEq (hT x).symm rfl
  have hrP (x) : ((r' x).map P).edge =
      (nerve.edgeMk (deg _ _ (r (E.obj (nerveEquiv x))))).edge := by
    refine (congrArg (P.app _)
      ((Edge.ofEq_edge _ (hT x).symm rfl).trans (elementEdge_edge _))).trans ?_
    exact projection_app_edgeMk_edge _ _
  obtain ⟨s, e, hs, he, hc, hf, U, hU⟩ := QCat.exists_diagram_of_universalArrows adj P T
    (fun x ↦ (vertexEquiv D).symm (a (E.obj (nerveEquiv x)))) r'
    (fun x y ↦ bijective_ofEq _ _ _ _ (bijective_homMk_elementEdge hΘ _ (hr _) y)) fun x ↦ by
      refine (Edge.isEquivalence_iff_of_edge_eq (hrP x)).2 ?_
      rw [nerve.isEquivalence_edgeMk_iff]
      exact h₄ _
  have hs' : s ≫ projection πD = nerveMap (E ⋙ πL) := by
    rw [← hP, hs]
    exact nerveToSimplicialNerve_projection _ _
  refine ⟨s, fun i ↦ e (nerveEquiv.symm i), hs', fun i ↦ he _, fun i ↦ ?_, fun i j f g hg ↦ ?_,
    U, fun i ↦ e (nerveEquiv.symm i), fun i ↦ ⟨he _, hU _⟩⟩
  · have hv : (projection πD).app (op ⦋0⦌) (s.app (op ⦋0⦌) (nerveEquiv.symm i)) =
        nerveEquiv.symm (πL.obj (E.obj i)) := by
      refine (congrArg (fun t ↦ t.app (op ⦋0⦌) (nerveEquiv.symm i)) hs').trans ?_
      exact ComposableArrows.ext₀ rfl
    obtain ⟨u, hu⟩ := nerve.edgeMk_surjective (((e (nerveEquiv.symm i)).map (projection πD)).ofEq
      (projection_app_vertexEquiv_symm πD _) hv)
    have hu' : ((e (nerveEquiv.symm i)).map (projection πD)).edge = (nerve.edgeMk u).edge :=
      ((congrArg Edge.edge hu).trans
        (Edge.ofEq_edge _ (projection_app_vertexEquiv_symm πD _) hv)).symm
    refine ⟨u, ?_, hu'⟩
    obtain ⟨c, hc₁, hc₂⟩ := hc (nerveEquiv.symm i)
    rw [homMk_comp_homMk_eq_iff] at hc₂
    obtain ⟨t⟩ := hc₂
    refine (nerve.nonempty_compStruct_iff _ _ _).1 ⟨.mk t.simplex ?_ ?_ ?_⟩
    · exact t.d₂.trans (hrP (nerveEquiv.symm i))
    · refine t.d₀.trans (Eq.trans ?_ hu')
      exact congrArg (fun q ↦ q.app _ (e (nerveEquiv.symm i)).edge) hP
    · refine t.d₁.trans (hc₁.trans ?_)
      refine Eq.trans (congrArg ((nerve B).σ 0) ?_) ((congrArg Edge.edge
        (nerve.edgeMk_id (πL.obj (E.obj i)))).trans (Edge.id_edge _)).symm
      exact (congrArg (P.app _) (hT _)).trans (projection_app_vertexEquiv_symm _ _)
  · exact hf (nerve.edgeMk f) (homMk (edgeMk g)) (homMk_elementEdge_comp_eq hΘ E f hg)

end

end CopresheafDiagram.Cograph

end CategoryTheory
