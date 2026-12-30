/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidAlgebra
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors

/-!
# Families of homotopy commutative monoids

Let `T` be a small category and let `M` be a functor from the product of the category of finite
pointed sets with `T` to quasicategories, such that every functor `M(-, t)` is a homotopy
commutative monoid whose operations of several variables preserve certain colimits in each
variable, and such that the functors `M(⟨1⟩, f)` preserve these colimits. We show that `M` gives a
functor from the nerve of `T` to the `∞`-category of commutative algebra objects in the symmetric
monoidal `∞`-category of multilinear functors.

## Main definitions

* `SSet.monoidFamily M`: the diagram with the inert projections.
* `SSet.IsMultilinearFamily K M`: the operations and the maps of the family preserve colimits.
* `SSet.commAlgebras.toDiagram`: the diagram on `Fin_* × T` of a functor `N(T) ⟶ CAlg`.
* `SSet.IsMultilinearFamily.IsAssociated`: the functor to commutative algebras is associated with
  `M`.

## Main results

* `SSet.IsMultilinearFamily.exists_isAssociated`

## References

* J. Lurie, *Higher Algebra*, Proposition 2.4.2.5 and §4.8.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  SimplicialCategory SimplicialNerve TauCeti
open scoped Prod

namespace SSet

open MultilinearOperators HomotopyCategory InfinityOperad

attribute [local instance] uliftCategory

section

variable {ι : Type w'} (K : ι → SSet.{u}) {T : Type u} [SmallCategory T]
  (M : FinPointed.{u} × T ⥤ SSet.{u})

/-- A functor from the product of finite pointed sets with `T`, with the projections
`M(⟨n⟩, t) ⟶ M(⟨1⟩, t)` given by the inert maps. -/
@[expose, simps]
def monoidFamily : MultilinearDiagram (FinPointed.{u} × T) where
  index := CategoryTheory.Prod.fst _ _
  functor := M
  factor l _ := M.obj (.mk 1, l.2)
  proj l i := M.map (FinPointed.ρ i ×ₘ 𝟙 l.2)

instance [∀ l, Quasicategory (M.obj l)] (l : FinPointed.{u} × T) (i) :
    Quasicategory ((monoidFamily M).factor l i) :=
  inferInstanceAs (Quasicategory (M.obj (.mk 1, l.2)))

instance [∀ l, Quasicategory (M.obj l)] (l : FinPointed.{u} × T) :
    Quasicategory ((monoidFamily M).functor.obj l) :=
  inferInstanceAs (Quasicategory (M.obj l))

/-- The members `M(-, t)` of a family. -/
abbrev monoidFamily.member (t : T) : FinPointed.{u} ⥤ SSet.{u} :=
  CategoryTheory.Prod.sectL _ t ⋙ M

instance [∀ l, Quasicategory (M.obj l)] (t : T) (n : FinPointed.{u}) :
    Quasicategory ((monoidFamily.member M t).obj n) :=
  inferInstanceAs (Quasicategory (M.obj (n, t)))

/-- The map `M(⟨1⟩, f)` between the underlying quasicategories of two members. -/
abbrev monoidFamily.transition {t t' : T} (f : t ⟶ t') :
    M.obj (FinPointed.mk 1, t) ⟶ M.obj (FinPointed.mk 1, t') :=
  M.map (𝟙 (FinPointed.mk.{u} 1) ×ₘ f)

/-- The members of the family are multilinear, and the maps `M(⟨1⟩, f)` between them preserve
colimits of the shapes `K`. -/
structure IsMultilinearFamily : Prop where
  isMultilinearMonoid (t : T) : IsMultilinearMonoid K (monoidFamily.member M t)
  preservesColimitsOfShapes {t t' : T} (f : t ⟶ t') :
    PreservesColimitsOfShapes K (monoidFamily.transition M f)

variable {K M}

lemma IsMultilinearFamily.isMultilinear (hM : IsMultilinearFamily K M) :
    (monoidFamily M).IsMultilinear K := by
  rintro ⟨m, t⟩ ⟨n, t'⟩ ⟨β, f⟩ j
  obtain ⟨g, hg, hg'⟩ := (isMultilinearMonoid_iff K _).1 (hM.isMultilinearMonoid t) β j
  refine ⟨g ≫ monoidFamily.transition M f, fun i φ hφ ↦ ?_, ?_⟩
  · exact (congrArg IsColimitCocone (Category.assoc _ _ _)).mp
      (hM.preservesColimitsOfShapes f i _ (hg i φ hφ))
  · have h : M.map (β ×ₘ f) ≫ M.map (FinPointed.ρ j ×ₘ 𝟙 t') =
        (M.map (β ×ₘ 𝟙 t) ≫ M.map (FinPointed.ρ j ×ₘ 𝟙 t)) ≫ monoidFamily.transition M f := by
      simp only [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
    have h' := (EquivalentFunctors.comp_right hg' (monoidFamily.transition M f))
    exact (EquivalentFunctors.of_eq h).trans (h'.trans (.of_eq (Category.assoc _ _ _)))

end

/-- The product decomposition of the nerve of a product of categories, on edges. -/
lemma nerve.prodIso_hom_app_edgeMk_edge {C D : Type u} [SmallCategory C] [SmallCategory D]
    {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') :
    (nerve.prodIso C D).hom.app _ (nerve.edgeMk (f ×ₘ g)).edge =
      ((nerve.edgeMk f).edge, (nerve.edgeMk g).edge) :=
  Prod.ext
    ((congrArg (fun k ↦ k.app _ (nerve.edgeMk (f ×ₘ g)).edge) (nerve.prodIso_hom_fst C D)).trans
      ((Edge.map_edge _ _).symm.trans ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap
        (CategoryTheory.Prod.fst C D) (f ×ₘ g))).trans (Edge.ofEq_edge _ _ _))))
    ((congrArg (fun k ↦ k.app _ (nerve.edgeMk (f ×ₘ g)).edge) (nerve.prodIso_hom_snd C D)).trans
      ((Edge.map_edge _ _).symm.trans ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap
        (CategoryTheory.Prod.snd C D) (f ×ₘ g))).trans (Edge.ofEq_edge _ _ _))))

/-- The diagram on `Fin_* × T` of a functor from the nerve of `T` to the `∞`-category of commutative
algebra objects. -/
noncomputable def commAlgebras.toDiagram {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {T : Type u}
    [SmallCategory T] (Φ : nerve T ⟶ commAlgebras q) : nerve (FinPointed.{u} × T) ⟶ X :=
  (nerve.prodIso _ _).hom ≫ (ihomOver.homEquiv (Φ ≫ (commAlgebras q).ι)).val

namespace commAlgebras

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {T : Type u} [SmallCategory T]

lemma toDiagram_def (Φ : nerve T ⟶ commAlgebras q) :
    toDiagram Φ = (nerve.prodIso _ _).hom ≫ (ihomOver.homEquiv (Φ ≫ (commAlgebras q).ι)).val :=
  (rfl)

@[reassoc]
lemma toDiagram_comp (Φ : nerve T ⟶ commAlgebras q) :
    toDiagram Φ ≫ q = nerveMap (CategoryTheory.Prod.fst _ _) := by
  refine (Category.assoc _ _ _).trans ?_
  rw [(ihomOver.homEquiv (Φ ≫ (commAlgebras q).ι)).property, ← Category.assoc, Category.comp_id]
  exact nerve.prodIso_hom_fst _ _

/-- The inclusion of `Fin_* × {t}` in terms of the product of the nerves. -/
lemma nerveMap_sectL_prodIso_hom (t : T) :
    nerveMap (CategoryTheory.Prod.sectL FinPointed.{u} t) ≫ (nerve.prodIso _ _).hom =
      CartesianMonoidalCategory.lift (𝟙 _) (const (nerveEquiv.symm t)) := by
  ext1
  · rw [Category.assoc, nerve.prodIso_hom_fst, lift_fst]
    rfl
  · rw [Category.assoc, nerve.prodIso_hom_snd, lift_snd]
    ext n x
    rfl

private lemma nerveMap_sectL_homEquiv (F : nerve T ⟶ ihomOver q (𝟙 _)) (t : T) :
    nerveMap (CategoryTheory.Prod.sectL _ t) ≫ (nerve.prodIso _ _).hom ≫
      (ihomOver.homEquiv F).val =
        (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm t))).val := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (nerveMap_sectL_prodIso_hom t)).trans ?_)
  exact (ihomOver.obj₀Equiv_app_coe _ _).symm

/-- The restriction of a diagram to `Fin_* × {t}`, on morphisms. -/
lemma edgeMk_map_sectL (t : T) (s : nerve (FinPointed.{u} × T) ⟶ X) {m n : FinPointed.{u}}
    (β : m ⟶ n) : ((nerve.edgeMk β).map (nerveMap (CategoryTheory.Prod.sectL _ t) ≫ s)).edge =
      ((nerve.edgeMk (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t))).map s).edge := by
  refine (Edge.map_edge _ _).trans (Eq.trans ?_ (Edge.map_edge _ _).symm)
  exact congrArg (s.app _) ((Edge.map_edge _ _).symm.trans ((congrArg Edge.edge
    (nerve.edgeMk_map_nerveMap (CategoryTheory.Prod.sectL _ t) β)).trans (Edge.ofEq_edge _ _ _)))

/-- The commutative algebra at an object `t` is the restriction of the diagram to `Fin_* × {t}`. -/
lemma nerveMap_sectL_toDiagram (Φ : nerve T ⟶ commAlgebras q) (t : T) :
    nerveMap (CategoryTheory.Prod.sectL _ t) ≫ toDiagram Φ =
      (ihomOver.obj₀Equiv (Φ.app (op ⦋0⦌) (nerveEquiv.symm t)).val).val :=
  nerveMap_sectL_homEquiv _ _

/-- A diagram on `Fin_* × T` over the projection to `Fin_*` whose restriction to `Fin_* × {t}`
preserves inert maps, for every `t`, is given by a functor to commutative algebra objects. -/
lemma exists_toDiagram_eq {s : nerve (FinPointed.{u} × T) ⟶ X}
    (hs : s ≫ q = nerveMap (CategoryTheory.Prod.fst _ _))
    (h : ∀ (t : T) ⦃x y : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge x y), FinPointed.inert e.edge.hom →
      (e.map (nerveMap (CategoryTheory.Prod.sectL _ t) ≫ s)).IsCoCartesian q) :
    ∃ Φ : nerve T ⟶ commAlgebras q, toDiagram Φ = s := by
  have hs' : ((nerve.prodIso _ _).inv ≫ s) ≫ q = fst _ _ ≫ 𝟙 _ := by
    rw [Category.assoc, hs, ← nerve.prodIso_hom_fst, Iso.inv_hom_id_assoc, Category.comp_id]
  let F : nerve T ⟶ ihomOver q (𝟙 _) := ihomOver.homEquiv.symm ⟨_, hs'⟩
  have hF : (nerve.prodIso _ _).hom ≫ (ihomOver.homEquiv F).val = s := by
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
  have hF' : Subcomplex.range F ≤ commAlgebras q := by
    rw [commAlgebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
    intro t x y e he
    obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
    rw [← nerveMap_sectL_homEquiv, hF]
    exact h t e he
  exact ⟨Subcomplex.lift F hF', hF⟩

end commAlgebras

/-- A functor `E` between categories in different universes, on products with the category of finite
pointed sets. -/
@[expose, simps]
def familyIndex {T : Type u} [SmallCategory T] {T' : Type (u + 1)} [SmallCategory T']
    (E : T' ⥤ ULift.{u + 1} T) :
    FinPointed.{u + 1} × T' ⥤ ULift.{u + 1} (FinPointed.{u} × T) where
  obj n := .up (.mk n.1.len, (E.obj n.2).down)
  map {m n} f := show ((FinPointed.mk m.1.len, (E.obj m.2).down) : FinPointed.{u} × T) ⟶
    (.mk n.1.len, (E.obj n.2).down) from
      (FinPointed.Hom.mk f.1.toFun f.1.map_zero) ×ₘ (E.map f.2)
  map_id n := Prod.ext rfl (E.map_id n.2)
  map_comp f g := Prod.ext rfl (E.map_comp f.2 g.2)

namespace IsMultilinearFamily

variable {ι : Type w'} {K : ι → SSet.{u}} {T : Type u} [SmallCategory T]
  {M : FinPointed.{u} × T ⥤ SSet.{u}} [∀ l, Quasicategory (M.obj l)]
  {P : SSet.{u} → Prop} [IsColimitClass K P] {T' : Type (u + 1)} [SmallCategory T']

/-- A functor `Φ` from the nerve of `T'` to commutative algebra objects in the symmetric monoidal
`∞`-category of multilinear functors is *associated* with the restriction of the family `M` along
`E` if the diagram of `Φ` on `Fin_* × T'` corepresents the functors out of `M(⟨n⟩, E t)` which are
multilinear over the inert projections, coherently in `⟨n⟩` and `t`. -/
@[expose]
def IsAssociated (hM : IsMultilinearFamily K M) (hP : ∀ t, P (M.obj (.mk 1, t)))
    (E : T' ⥤ ULift.{u + 1} T)
    (Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))) : Prop :=
  hM.isMultilinear.IsAssociated (fun l _ ↦ hP l.2) (familyIndex E) (commAlgebras.toDiagram Φ)

variable {hM : IsMultilinearFamily K M} in
/-- The value on `(β, f)` of the diagram of an associated functor is given, up to equivalences of
its values with the sequences of underlying quasicategories, by each multilinear operation that
represents `(β, f)`. -/
theorem IsAssociated.exists_edges {hP : ∀ t, P (M.obj (.mk 1, t))}
    (h₀ : ∀ t, ∃ a, (M.obj (.mk 1, t)).IsInitialVertex a)
    (hS : ∀ t (n : FinPointed.{u}), QCat.IsCategoricalEquivalence
      (X := ⟨(monoidFamily.member M t).obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ (monoidFamily.member M t).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk
          (piObj.lift fun i ↦ (monoidFamily.member M t).map (FinPointed.ρ i))))
    {E : T' ⥤ ULift.{u + 1} T}
    {Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P))} (hΦ : hM.IsAssociated hP E Φ) :
    ∃ e : ∀ i : FinPointed.{u + 1} × T', Edge
        ((vertexEquiv _).symm (MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2)
          ((familyIndex E).obj i).down))
        ((commAlgebras.toDiagram Φ).app _ (nerveEquiv.symm i)),
      (∀ i, (e i).IsEquivalence) ∧
      ∀ ⦃i j : FinPointed.{u + 1} × T'⦄ (f : i ⟶ j)
        (g : MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2)
            ((familyIndex E).obj i).down ⟶
          MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2)
            ((familyIndex E).obj j).down),
        MultilinearDiagram.Represents (M := monoidFamily M) (fun l _ ↦ hP l.2)
          (l := ((familyIndex E).obj i).down) (l' := ((familyIndex E).obj j).down)
          ((familyIndex E).map f) g →
        homMk (e i) ≫ homMk ((nerve.edgeMk f).map (commAlgebras.toDiagram Φ)) =
          homMk (edgeMk g) ≫ homMk (e j) :=
  MultilinearDiagram.IsMultilinear.IsAssociated.exists_edges (M := monoidFamily M)
    (fun l _ ↦ h₀ l.2) (fun l ↦ hS l.2 l.1) hΦ

/-- **Families of homotopy commutative monoids are functors to commutative algebras.** Let `M` be a
multilinear family of commutative monoids indexed by `T`. There is a functor `Φ` from the nerve of
`T'` to the commutative algebra objects in the symmetric monoidal `∞`-category of multilinear
functors which is associated with the restriction of `M` to `T'`. Its value at `t` consists of the
sequences `(A, …, A)`, where `A = M(⟨1⟩, E t)`, up to equivalence, and its value on a morphism is
given by each morphism of sequences that represents the map of the family. -/
theorem exists_isAssociated (hM : IsMultilinearFamily K M) (hP : ∀ t, P (M.obj (.mk 1, t)))
    (h₀ : ∀ t, ∃ a, (M.obj (.mk 1, t)).IsInitialVertex a)
    (hS : ∀ t (n : FinPointed.{u}), QCat.IsCategoricalEquivalence
      (X := ⟨(monoidFamily.member M t).obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ (monoidFamily.member M t).obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk
          (piObj.lift fun i ↦ (monoidFamily.member M t).map (FinPointed.ρ i))))
    [CoCartesianFibration (projection (toFinPointed K P))] (E : T' ⥤ ULift.{u + 1} T) :
    ∃ (Φ : nerve T' ⟶ commAlgebras (projection (toFinPointed K P)))
      (e : ∀ i : FinPointed.{u + 1} × T', Edge
        ((vertexEquiv _).symm (MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2)
          ((familyIndex E).obj i).down))
        ((commAlgebras.toDiagram Φ).app _ (nerveEquiv.symm i))),
      (∀ i, (e i).IsEquivalence) ∧
      (∀ i, ((e i).map (projection (toFinPointed K P))).edge =
        (nerve.edgeMk (𝟙 (FinPointed.mk.{u + 1} i.1.len))).edge) ∧
      (∀ ⦃i j : FinPointed.{u + 1} × T'⦄ (f : i ⟶ j)
        (g : MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2)
            ((familyIndex E).obj i).down ⟶
          MultilinearDiagram.sequence K (monoidFamily M) (fun l _ ↦ hP l.2)
            ((familyIndex E).obj j).down),
        MultilinearDiagram.Represents (M := monoidFamily M) (fun l _ ↦ hP l.2)
          (l := ((familyIndex E).obj i).down) (l' := ((familyIndex E).obj j).down)
          ((familyIndex E).map f) g →
        homMk (e i) ≫ homMk ((nerve.edgeMk f).map (commAlgebras.toDiagram Φ)) =
          homMk (edgeMk g) ≫ homMk (e j)) ∧
      hM.IsAssociated hP E Φ := by
  obtain ⟨s, e, hs, he, hu, h, hR⟩ := hM.isMultilinear.exists_isAssociated
    (P := P) (fun l _ ↦ hP l.2) (fun l _ ↦ h₀ l.2) (fun l ↦ hS l.2 l.1) (familyIndex E)
  obtain ⟨Φ, rfl⟩ := commAlgebras.exists_toDiagram_eq
    (q := projection (toFinPointed K P)) hs fun t x y ε hε ↦ by
      refine IsMultilinearMonoid.isCoCartesian_map_of_isInert
        (K := K) (M := monoidFamily.member M (E.obj t).down) (hP _)
        (s := nerveMap (CategoryTheory.Prod.sectL _ t) ≫ s)
        (e := fun n ↦ e (n, t)) (fun n ↦ he (n, t)) (fun m n β g hg ↦ ?_) ε hε
      let β' : FinPointed.mk.{u} m.len ⟶ .mk n.len := .mk β.toFun β.map_zero
      have h₁ : (familyIndex E).map (β ×ₘ 𝟙 t : (m, t) ⟶ (n, t)) =
          (β' ×ₘ 𝟙 (E.obj t).down :
            (FinPointed.mk.{u} m.len, (E.obj t).down) ⟶ (.mk n.len, (E.obj t).down)) :=
        Prod.ext rfl (E.map_id t)
      refine Eq.trans ?_ (h (i := (m, t)) (j := (n, t)) (β ×ₘ 𝟙 t) g
        ((congrArg (fun γ ↦ MultilinearDiagram.Represents (M := monoidFamily M)
          (fun l _ ↦ hP l.2) (l := (.mk m.len, (E.obj t).down)) (l' := (.mk n.len, (E.obj t).down))
            γ g) h₁).mpr hg))
      refine congrArg (homMk (e (m, t)) ≫ homMk ·) (Edge.ext ?_)
      exact commAlgebras.edgeMk_map_sectL t s β
  exact ⟨Φ, e, he, hu, h, hR⟩

end IsMultilinearFamily

end SSet

end
