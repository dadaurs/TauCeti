/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.HoFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Telescope
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.EquivalentFunctors
public import TauCeti.AlgebraicTopology.SimplicialSet.CategoryOfSimplices
import TauCeti.AlgebraicTopology.Quasicategory.StrictModel.Factorization

/-!
# Functors out of a homotopy coherent nerve from functors on strict models

Let `C` be a simplicial category whose objects have underlying simplicial sets with marked maps.
We prove that a functor to a quasicategory from the ordinary category of simplicial sets with marked
maps extends to the homotopy coherent nerve of `C` when it is homotopy invariant, that is when it
sends the two inclusions of each simplicial set into its cylinder to equivalences. The proof uses
the telescopes of the simplices of the homotopy coherent nerve, which are strict models of their
last vertices.

## Main definitions

* `SSet.Marking.model`: the telescopes, as a functor on the category of simplices of the homotopy
  coherent nerve.

## Main results

* `SSet.Marking.exists_equivalentFunctors`: homotopy invariant functors factor through the homotopy
  coherent nerve.

## References

* J. Lurie, *Higher Algebra*, Theorem 1.3.4.20.
-/

public section

open CategoryTheory Opposite Simplicial SimplicialCategory

universe w

namespace SSet.Marking

variable {ι : Type w} {T : ι → SSet.{w}} {C : Type (w + 1)} [Category.{w} C]
  [SimplicialCategory C] {U : EnrichedFunctor SSet C SSet.{w}} (𝓜 : Marking U T)
  {i₀ : ι} (e₀ : T i₀ ≅ Δ[1])

section

variable {J J' : Type w} [LinearOrder J] [LinearOrder J']

/-- Morphisms to a telescope are determined by the underlying map of simplicial sets. -/
lemma telescope_hom_ext {F : EnrichedFunctor SSet (SimplicialThickening J) C} {A : ShapeMarked T}
    {f g : A ⟶ 𝓜.telescope e₀ F} (h : f.right = g.right) : f = g :=
  ShapeMarked.hom_ext h fun _ m ↦ Subtype.ext
    ((ShapeMarked.marked_comp f m).symm.trans ((congrArg (A.marked m ≫ ·) h).trans
      (ShapeMarked.marked_comp g m)))

/-- Morphisms to the simplicial set of an object of `C` are determined by the underlying map of
simplicial sets. -/
lemma functor_hom_ext {Y : C} {A : ShapeMarked T}
    {f g : A ⟶ 𝓜.functor.obj Y} (h : f.right = g.right) : f = g :=
  ShapeMarked.hom_ext h fun _ m ↦ Subtype.ext
    ((ShapeMarked.marked_comp f m).symm.trans ((congrArg (A.marked m ≫ ·) h).trans
      (ShapeMarked.marked_comp g m)))

/-- The functoriality of the telescope for a homotopy coherent diagram that is propositionally the
restriction of another one. -/
@[expose]
def telescopeMapOfEq {F' : EnrichedFunctor SSet (SimplicialThickening J') C}
    {F : EnrichedFunctor SSet (SimplicialThickening J) C} (θ : J' →o J)
    (h : (SimplicialThickening.functor θ).comp SSet F = F') :
    𝓜.telescope e₀ F' ⟶ 𝓜.telescope e₀ F :=
  eqToHom (congrArg _ h.symm) ≫ 𝓜.telescopeMap e₀ F θ

lemma telescopeMapOfEq_right_app {F' : EnrichedFunctor SSet (SimplicialThickening J') C}
    {F : EnrichedFunctor SSet (SimplicialThickening J) C} (θ : J' →o J)
    (h : (SimplicialThickening.functor θ).comp SSet F = F') {n : SimplexCategory} {i : J'}
    (x' : (U.obj (F'.obj ⟨i⟩)).obj (op n)) (x : (U.obj (F.obj ⟨θ i⟩)).obj (op n)) (hx : HEq x' x)
    (r : RayChain i n) :
    (𝓜.telescopeMapOfEq e₀ θ h).right.app (op n) ((action U F').simplexMk x' r) =
      (action U F).simplexMk x (r.image θ) := by
  subst h
  obtain rfl := eq_of_heq hx
  rw [telescopeMapOfEq, eqToHom_refl, Category.id_comp]
  rfl

end

/-- The order-preserving map of the vertices of a simplicial operator. -/
abbrev vertexMap {n m : SimplexCategory} (f : n ⟶ m) :
    ULift.{w} (Fin (n.len + 1)) →o ULift.{w} (Fin (m.len + 1)) :=
  f.toOrderHom.uliftMap

/-- The telescopes of the simplices of the homotopy coherent nerve. -/
@[expose]
def model : (SimplicialNerve C).Elementsᵒᵖ ⥤ ShapeMarked T where
  obj x := 𝓜.telescope e₀ x.unop.val
  map f := 𝓜.telescopeMapOfEq e₀ (vertexMap f.unop.hom.unop) f.unop.map_val
  map_id := by
    rintro ⟨⟨x⟩⟩
    refine 𝓜.telescope_hom_ext e₀ (CoherentAction.telescope_hom_ext _ fun {n i} s r ↦ ?_)
    refine (𝓜.telescopeMapOfEq_right_app e₀ (F := x) (vertexMap (𝟙 _)) _ s s HEq.rfl r).trans ?_
    exact congrArg _ (RayChain.ext fun _ ↦ Set.image_id _)
  map_comp := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨z⟩⟩ ⟨⟨g, hg⟩⟩ ⟨⟨h, hh⟩⟩
    dsimp only at g h
    obtain rfl : (SimplicialNerve C).map h z = y := hh
    obtain rfl : (SimplicialNerve C).map g ((SimplicialNerve C).map h z) = x := hg
    refine 𝓜.telescope_hom_ext e₀ (CoherentAction.telescope_hom_ext _ fun {n i} s r ↦ ?_)
    refine (𝓜.telescopeMapOfEq_right_app e₀ (F := z) (vertexMap (g.unop ≫ h.unop))
      ((SimplicialNerve C).map_comp_apply h g z) s s
      HEq.rfl r).trans (.symm ?_)
    refine (congrArg _ (𝓜.telescopeMapOfEq_right_app e₀ (F := (SimplicialNerve C).map h z)
      (vertexMap g.unop) rfl s s HEq.rfl r)).trans
      ((𝓜.telescopeMapOfEq_right_app e₀ (F' := (SimplicialNerve C).map h z) (F := z)
        (i := vertexMap g.unop i) (vertexMap h.unop) rfl s s HEq.rfl _).trans ?_)
    exact congrArg _ (RayChain.ext fun _ ↦ Set.image_image _ _ _)

/-- The last vertex. -/
abbrev lastVertex (n : SimplexCategory) : ULift.{w} (Fin (n.len + 1)) := ⟨Fin.last _⟩

lemma isTop_lastVertex (n : SimplexCategory) : IsTop (lastVertex.{w} n) :=
  fun i ↦ Fin.le_last i.down

section retraction

variable {𝓜 e₀}

/-- The action of the paths of a strict diagram. -/
lemma act_ofFunctor {J : Type w} [LinearOrder J] (G : J ⥤ C) {i j : J} {n : SimplexCategory}
    (x : (U.obj (G.obj i)).obj (op n)) (p : PathChain i j n) (h : i ⟶ j) :
    (action U (SimplicialThickening.ofFunctor G)).act x p =
      ((underlyingFunctor U).map (G.map h)).app (op n) x :=
  (underlyingFunctor_map_app U (G.map h) x).symm

variable (h𝓜 : 𝓜.EdgesMarked e₀)

/-- The retractions of the telescopes of the simplices of the ordinary nerve to their last
vertices. -/
@[expose]
def modelRetraction : (NatTrans.mapElements (SimplicialNerve.fromNerve C)).op ⋙ 𝓜.model e₀ ⟶
    nerve.lastObject C ⋙ 𝓜.functor where
  app x := retraction _ (isTop_lastVertex _) h𝓜
  naturality := by
    rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨g, hg⟩⟩
    dsimp only at g
    obtain rfl : (nerve C).map g y = x := hg
    refine 𝓜.functor_hom_ext (CoherentAction.telescope_hom_ext _ fun {n i} s r ↦ ?_)
    let G : ULift.{w} (Fin (_ + 1)) ⥤ C :=
      Monotone.functor (f := (ULift.down : ULift.{w} (Fin _) → _)) (fun _ _ h ↦ h) ⋙ y
    let G' : ULift.{w} (Fin (_ + 1)) ⥤ C :=
      Monotone.functor (f := (ULift.down : ULift.{w} (Fin _) → _)) (fun _ _ h ↦ h) ⋙
        (nerve C).map g y
    let θ := vertexMap.{w} g.unop
    have h₁ := 𝓜.telescopeMapOfEq_right_app e₀ (F := SimplicialThickening.ofFunctor G)
      (F' := SimplicialThickening.ofFunctor G') θ
      (ConcreteCategory.congr_hom ((SimplicialNerve.fromNerve C).naturality g) y).symm
      s s HEq.rfl r
    refine (congrArg ((action U (SimplicialThickening.ofFunctor G)).retraction
      (isTop_lastVertex _) |>.app (op n)) h₁).trans ?_
    refine (act_ofFunctor G s _ (homOfLE (isTop_lastVertex _ (θ i)))).trans ?_
    refine .trans ?_ (congrArg (((underlyingFunctor U).map _).app (op n))
      (act_ofFunctor G' s _ (homOfLE (isTop_lastVertex _ i))).symm)
    have h₂ : G.map (homOfLE (isTop_lastVertex _ (θ i))) =
        G'.map (homOfLE (isTop_lastVertex _ i)) ≫ (nerve.lastObject C).map
          (Quiver.Hom.op (X := { obj := _, val := y })
            (Y := { obj := _, val := (nerve C).map g y }) ⟨g, rfl⟩) := by
      refine .trans ?_ (congrArg (_ ≫ ·) (Category.id_comp _).symm)
      exact y.map_comp (homOfLE (g.unop.toOrderHom.monotone (Fin.le_last i.down)))
        (homOfLE (Fin.le_last (g.unop.toOrderHom (Fin.last _))))
    refine (congrArg (fun a ↦ ((underlyingFunctor U).map a).app (op n) s) h₂).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((underlyingFunctor U).map_comp _ _) (op n)) s

variable {D : SSet.{w + 1}} [Quasicategory D] {Φ : nerve (ShapeMarked T) ⟶ D}
  (h₀ : ∀ A, nerveInverted Φ (ShapeMarked.cylinderι e₀ A (stdSimplex.obj₀Equiv.symm 0)))
  (h₁ : ∀ A, nerveInverted Φ (ShapeMarked.cylinderι e₀ A (stdSimplex.obj₀Equiv.symm 1)))

include h𝓜 h₀ h₁

/-- Homotopy invariant functors invert the inclusion of the last object into the telescope. -/
lemma nerveInverted_incl {J : Type w} [LinearOrder J]
    (F : EnrichedFunctor SSet (SimplicialThickening J) C) {k : J} (hk : IsTop k) :
    nerveInverted Φ (𝓜.incl e₀ F k) := by
  have h := MorphismProperty.of_precomp _ _ _ (h₀ _)
    ((congrArg (fun a ↦ nerveInverted Φ a) (cylinderι_zero_homotopy F hk h𝓜)).mpr
      (MorphismProperty.id_mem _ _))
  have h' := (congrArg (fun a ↦ nerveInverted Φ a) (cylinderι_one_homotopy F hk h𝓜)).mp
    (MorphismProperty.comp_mem _ _ _ (h₁ _) h)
  rw [← isIso_nerveHoFunctor_map_iff, Functor.map_comp] at h'
  have hi : (nerveHoFunctor Φ).map (𝓜.incl e₀ F k) ≫
      (nerveHoFunctor Φ).map (retraction F hk h𝓜) = 𝟙 _ := by
    rw [← Functor.map_comp, incl_retraction, CategoryTheory.Functor.map_id]
  refine (isIso_nerveHoFunctor_map_iff _ _).1 ⟨_, hi, ?_⟩
  rw [← cancel_epi ((nerveHoFunctor Φ).map (retraction F hk h𝓜) ≫
    (nerveHoFunctor Φ).map (𝓜.incl e₀ F k)), Category.comp_id, Category.assoc, reassoc_of% hi]

/-- Homotopy invariant functors invert the retraction of the telescope to the last object. -/
lemma nerveInverted_retraction {J : Type w} [LinearOrder J]
    (F : EnrichedFunctor SSet (SimplicialThickening J) C) {k : J} (hk : IsTop k) :
    nerveInverted Φ (retraction F hk h𝓜) :=
  MorphismProperty.of_precomp _ _ _ (nerveInverted_incl h𝓜 h₀ h₁ F hk)
    ((congrArg (fun a ↦ nerveInverted Φ a) (incl_retraction F hk h𝓜)).mpr
      (MorphismProperty.id_mem _ _))

/-- **Homotopy invariant functors factor through the homotopy coherent nerve.** Let `Φ` be a functor
from simplicial sets with marked maps to a quasicategory that inverts the inclusions of the ends of
all cylinders. Then its restriction to the ordinary category underlying `C` extends to the homotopy
coherent nerve of `C`, up to equivalence. The extension is characterized by its composite with the
last vertex map. -/
theorem exists_equivalentFunctors : ∃ R : SimplicialNerve C ⟶ D,
    EquivalentFunctors (SimplicialNerve.fromNerve C ≫ R) (nerveMap 𝓜.functor ≫ Φ) ∧
      EquivalentFunctors (TauCeti.SSet.lastVertexMap.app (SimplicialNerve C) ≫ R)
        (nerveMapHetero.{0, w, w + 1} (𝓜.model e₀) ≫ Φ) := by
  refine exists_equivalentFunctors_of_simplexModel (SimplicialNerve.fromNerve C) 𝓜.functor Φ
    (𝓜.model e₀) ?_ (modelRetraction h𝓜) fun x ↦
      nerveInverted_retraction h𝓜 h₀ h₁ _ (isTop_lastVertex _)
  rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ ⟨⟨g, hg⟩⟩ hf
  dsimp only at g
  obtain rfl : (SimplicialNerve C).map g y = x := hg
  have hk : IsTop (vertexMap g.unop (lastVertex.{w} _)) := by
    have : vertexMap g.unop (lastVertex.{w} _) = lastVertex _ := congrArg ULift.up
      ((TauCeti.SimplexCategory.preservesTop_iff _).1 hf)
    exact this ▸ isTop_lastVertex _
  refine MorphismProperty.of_precomp (nerveInverted Φ) (𝓜.incl e₀ _ (lastVertex _)) _
    (nerveInverted_incl h𝓜 h₀ h₁ _ (isTop_lastVertex _)) ?_
  refine (congrArg (fun a ↦ nerveInverted Φ a) ?_).mpr (nerveInverted_incl h𝓜 h₀ h₁ y hk)
  refine 𝓜.telescope_hom_ext e₀ (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext (C := Type w) _ _ fun s ↦ ?_))
  refine (𝓜.telescopeMapOfEq_right_app e₀ (F' := (SimplicialNerve C).map g y) (F := y)
    (vertexMap g.unop) rfl (n := n.unop) s s HEq.rfl _).trans ?_
  exact congrArg _ (RayChain.ext fun _ ↦ Set.image_singleton)

end retraction

end SSet.Marking
