/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialCategory.Collage
public import TauCeti.AlgebraicTopology.SimplicialNerve.Projection

/-!
# The cograph of a diagram of simplicial copresheaves

Let `L` be a category, `D` a simplicial category and `Θ` a contravariant diagram on `L` of
simplicial copresheaves on `D`. The *cograph* of `Θ` is the simplicial category whose objects are
those of `L` and those of `D`. Its mapping simplicial sets are the discrete ones of `L`, those of
`D`, the simplicial sets `Θ(l)(d)` from `l` to `d`, and there are no morphisms from `d` to `l`. It
is the collage of `Θ`, regarded as a bimodule. If the copresheaves `Θ(l)` are weakly
corepresentable, the inclusion of `D` has a left adjoint after passing to simplicial nerves, whose
restriction to `L` is the functor of corepresenting objects.

## Main definitions

* `CategoryTheory.CopresheafDiagram L D`: the contravariant diagrams of simplicial copresheaves.
* `CategoryTheory.CopresheafDiagram.Cograph Θ`: the cograph, with the inclusions
  `CategoryTheory.CopresheafDiagram.Cograph.inr` and
  `CategoryTheory.CopresheafDiagram.Cograph.inl` of `D` and `L`.
* `CategoryTheory.CopresheafDiagram.Cograph.desc`: functors from the cograph to a category, in terms
  of a degree of the elements of `Θ`.

## References

* J. Lurie, *Higher Topos Theory*, §2.3.1.
-/

@[expose] public section

open CategoryTheory EnrichedCategory SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial SimplicialNerve SSet

universe v u w' u' v'

namespace CategoryTheory

/-- A contravariant diagram, indexed by a category `L`, of simplicial copresheaves on a simplicial
category `D`. -/
structure CopresheafDiagram (L : Type u) [Category.{v} L] (D : Type u) [Category.{v} D]
    [SimplicialCategory D] where
  /-- The copresheaves of the diagram. -/
  obj : L → SimplicialCopresheaf D
  /-- The transition morphisms. -/
  map {l l' : L} (f : l ⟶ l') : SimplicialCopresheaf.Hom (obj l') (obj l)
  map_id (l : L) (X : D) : (map (𝟙 l)).app X = 𝟙 _
  map_comp {l l' l'' : L} (f : l ⟶ l') (g : l' ⟶ l'') (X : D) :
    (map (f ≫ g)).app X = (map g).app X ≫ (map f).app X

namespace CopresheafDiagram

variable {L : Type u} [Category.{v} L] {D : Type u} [Category.{v} D] [SimplicialCategory D]

/-- The objects of the cograph. -/
@[nolint unusedArguments]
inductive Cograph (_ : CopresheafDiagram L D) : Type u
  /-- An object of `L`. -/
  | left (l : L)
  /-- An object of `D`. -/
  | right (d : D)

namespace Cograph

variable (Θ : CopresheafDiagram L D)

/-- The mapping simplicial sets of the cograph. -/
def mapObj : Cograph Θ → Cograph Θ → SSet.{v}
  | left l, left l' => (Functor.const _).obj (l ⟶ l')
  | left l, right d => (Θ.obj l).obj d
  | right _, left _ => (Functor.const _).obj PEmpty
  | right d, right d' => d ⟶[SSet] d'

/-- The composition of the cograph. -/
def comp : ∀ x y z : Cograph Θ, mapObj Θ x y ⊗ mapObj Θ y z ⟶ mapObj Θ x z
  | left _, left _, left _ => { app _ := ↾fun x ↦ x.1 ≫ x.2 }
  | left _, left _, right d =>
    { app n := ↾fun x ↦ ((Θ.map x.1).app d).app n x.2
      naturality _ _ f := by
        ext x
        exact NatTrans.naturality_apply ((Θ.map x.1).app d) f x.2 }
  | _, right _, left _ =>
    { app _ := ↾fun x ↦ x.2.elim, naturality _ _ _ := by ext x; exact x.2.elim }
  | left l, right d, right d' => (Θ.obj l).act d d'
  | right _, left _, _ =>
    { app _ := ↾fun x ↦ x.1.elim, naturality _ _ _ := by ext x; exact x.1.elim }
  | right d, right d', right d'' => eComp SSet d d' d''

/-- The identities of the cograph. -/
def id : ∀ x : Cograph Θ, 𝟙_ SSet ⟶ mapObj Θ x x
  | left l => { app _ := ↾fun _ ↦ 𝟙 l }
  | right d => eId SSet d

instance : EnrichedCategory SSet.{v} (Cograph Θ) where
  Hom := mapObj Θ
  id := id Θ
  comp := comp Θ
  id_comp
    | left _, left _ => by ext n x; exact Category.id_comp (show _ ⟶ _ from x)
    | left l, right d => by
      ext n x
      exact congrArg (fun f ↦ f.app n x) (Θ.map_id l d)
    | right _, left _ => by ext n x; exact x.elim
    | right X, right Y => e_id_comp SSet X Y
  comp_id
    | left _, left _ => by ext n x; exact Category.comp_id (show _ ⟶ _ from x)
    | left l, right d => (Θ.obj l).act_id d
    | right _, left _ => by ext n x; exact x.elim
    | right X, right Y => e_comp_id SSet X Y
  assoc
    | left _, left _, left _, left _ => by
      ext n x
      exact Category.assoc (show _ ⟶ _ from x.1) (show _ ⟶ _ from x.2.1) (show _ ⟶ _ from x.2.2)
    | left _, left _, left _, right d => by
      ext n x
      exact congrArg (fun f ↦ f.app n x.2.2) (Θ.map_comp x.1 x.2.1 d)
    | left _, left _, right d, right d' => by
      ext n x
      exact congrArg (fun f ↦ f.app n (x.2.1, x.2.2)) ((Θ.map x.1).naturality d d').symm
    | left l, right X, right Y, right Z => (Θ.obj l).act_comp X Y Z
    | right W, right X, right Y, right Z => e_assoc SSet W X Y Z
    | right _, left _, _, _ => by ext n x; exact x.1.elim
    | left _, right _, left _, _ => by ext n x; exact x.2.1.elim
    | right _, right _, left _, _ => by ext n x; exact x.2.1.elim
    | left _, left _, right _, left _ => by ext n x; exact x.2.2.elim
    | left _, right _, right _, left _ => by ext n x; exact x.2.2.elim
    | right _, right _, right _, left _ => by ext n x; exact x.2.2.elim

/-- Morphisms are the vertices of the mapping simplicial sets. -/
@[simps]
instance : Category (Cograph Θ) where
  Hom x y := (mapObj Θ x y) _⦋0⦌
  id x := (id Θ x).app _ PUnit.unit
  comp {x y z} f g := (comp Θ x y z).app _ (f, g)
  id_comp {x y} f := congrArg (fun φ ↦ φ.app (op ⦋0⦌) f) (e_id_comp SSet x y)
  comp_id {x y} f := congrArg (fun φ ↦ φ.app (op ⦋0⦌) f) (e_comp_id SSet x y)
  assoc {w x y z} f g h := congrArg (fun φ ↦ φ.app (op ⦋0⦌) (f, g, h)) (e_assoc SSet w x y z)

instance : SimplicialCategory (Cograph Θ) where
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id x := (Equiv.symm_apply_eq _).2 rfl
  homEquiv_comp {x y z} f g := by
    apply (SSet.unitHomEquiv _).injective
    refine ((SSet.unitHomEquiv _).apply_symm_apply _).trans ?_
    exact congrArg₂ (fun a b ↦ (comp Θ x y z).app _ (a, b))
      ((SSet.unitHomEquiv _).apply_symm_apply f).symm
      ((SSet.unitHomEquiv _).apply_symm_apply g).symm

variable {Θ}

lemma homEquiv'_apply {x y : Cograph Θ} (f : x ⟶ y) : homEquiv' x y f = f :=
  (SSet.unitHomEquiv _).apply_symm_apply _

lemma homEquiv'_symm_apply {x y : Cograph Θ} (f : (sHom x y) _⦋0⦌) : (homEquiv' x y).symm f = f :=
  (Equiv.symm_apply_eq _).2 (homEquiv'_apply _).symm

/-- The mapping simplicial sets of the cograph are Kan complexes if those of `D` and the values of
the copresheaves are. -/
theorem kanComplex_sHom [∀ X Y : D, SSet.KanComplex (X ⟶[SSet] Y)]
    (h : ∀ l X, SSet.KanComplex ((Θ.obj l).obj X)) (x y : Cograph Θ) :
    SSet.KanComplex (x ⟶[SSet] y) := by
  rcases x with l | X <;> rcases y with l' | Y
  · exact inferInstanceAs (SSet.KanComplex ((Functor.const _).obj (l ⟶ l')))
  · exact h l Y
  · exact inferInstanceAs (SSet.KanComplex ((Functor.const _).obj PEmpty))
  · exact inferInstanceAs (SSet.KanComplex (X ⟶[SSet] Y))

variable (Θ)

/-- The inclusion of `D` in the cograph, as a simplicial functor. -/
def inr : EnrichedFunctor SSet.{v} D (Cograph Θ) where
  obj := right
  map X Y := 𝟙 (X ⟶[SSet] Y)
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    ext n x
    rfl

/-- The inclusion of `L` in the cograph. -/
def inl : L ⥤ Cograph Θ where
  obj := left
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

variable {Θ}

/-- An element of `Θ(l)(d)` is a morphism of the cograph. -/
def homOfElement {l : L} {d : D} (x : ((Θ.obj l).obj d) _⦋0⦌) :
    (left l : Cograph Θ) ⟶ right d := x

section desc

variable {B : Type u'} [Category.{v'} B] (πL : L ⥤ B) (πD : D ⥤ B)
  (deg : ∀ (l : L) (d : D), ((Θ.obj l).obj d) _⦋0⦌ → (πL.obj l ⟶ πD.obj d))

/-- The functor from the cograph to a category given by functors on `L` and on `D` and a compatible
degree of the elements of the copresheaves. -/
def desc (h₁ : ∀ {l l' : L} (f : l ⟶ l') (d : D) (x : ((Θ.obj l').obj d) _⦋0⦌),
      deg l d (((Θ.map f).app d).app _ x) = πL.map f ≫ deg l' d x)
    (h₂ : ∀ (l : L) {d d' : D} (x : ((Θ.obj l).obj d) _⦋0⦌) (g : d ⟶ d'),
      deg l d' (((Θ.obj l).act d d').app _ (x, homEquiv' d d' g)) = deg l d x ≫ πD.map g) :
    Cograph Θ ⥤ B where
  obj
    | left l => πL.obj l
    | right d => πD.obj d
  map {x y} := match x, y with
    | left _, left _ => fun f ↦ πL.map f
    | left l, right d => fun f ↦ deg l d f
    | right _, left _ => fun f ↦ f.elim
    | right d, right d' => fun f ↦ πD.map ((homEquiv' d d').symm f)
  map_id
    | left l => πL.map_id l
    | right d => by
      refine Eq.trans (congrArg πD.map ?_) (πD.map_id d)
      exact (Equiv.symm_apply_eq _).2 (congrArg (unitHomEquiv _) (eHomEquiv_id SSet d)).symm
  map_comp {x y z} f g := match x, y, z with
    | left _, left _, left _ => πL.map_comp f g
    | left _, left _, right d => h₁ f d g
    | _, right _, left _ => g.elim
    | right _, left _, _ => f.elim
    | left l, right d, right d' =>
      Eq.trans (congrArg (fun a ↦ deg l d' (((Θ.obj l).act d d').app _ (f, a)))
        ((homEquiv' d d').apply_symm_apply g).symm) (h₂ l f ((homEquiv' d d').symm g))
    | right d, right d', right d'' => by
      refine Eq.trans (congrArg πD.map ?_) (πD.map_comp _ _)
      refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_
        (congrArg (unitHomEquiv _) (eHomEquiv_comp SSet _ _)).symm)
      exact congrArg₂ (fun a b ↦ (eComp SSet d d' d'').app _ (a, b))
        ((homEquiv' d d').apply_symm_apply f).symm ((homEquiv' d' d'').apply_symm_apply g).symm

variable {πL πD deg}

/-- The functor given by a degree is locally constant if the degree is. -/
lemma isLocallyConstant_desc [IsLocallyConstant πD] (h₁) (h₂)
    (h₃ : ∀ (l : L) (d : D) (x : ((Θ.obj l).obj d) _⦋1⦌),
      deg l d (((Θ.obj l).obj d).δ 1 x) = deg l d (((Θ.obj l).obj d).δ 0 x)) :
    IsLocallyConstant (desc πL πD deg h₁ h₂) where
  map_eq {x y} s := by
    rw [homEquiv'_symm_apply, homEquiv'_symm_apply]
    rcases x with l | X <;> rcases y with l' | Y
    · rfl
    · exact h₃ l Y s
    · exact PEmpty.elim s
    · exact IsLocallyConstant.map_eq (π := πD) s

end desc

end Cograph

end CopresheafDiagram

end CategoryTheory
