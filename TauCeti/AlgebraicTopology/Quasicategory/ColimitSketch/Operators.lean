/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Multilinear
public import TauCeti.AlgebraicTopology.SimplicialNerve.Projection
public import TauCeti.CategoryTheory.Category.Pointed.Fin
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory

/-!
# The simplicial category of multilinear functors

Let `P` be a class of simplicial sets and `K` a family of shapes. We construct a simplicial category
`MultilinearOperators K P`. An object is a finite sequence `A₁, …, Aₘ` of simplicial sets in `P`. A
morphism to `B₁, …, Bₙ` is a map of finite pointed sets `α : ⟨m⟩ ⟶ ⟨n⟩` together with, for
`l = 1, …, n`, a functor `∏ (α i = l), A i ⟶ B l` which preserves colimits of the shapes `K` in each
variable. The mapping simplicial sets are the coproducts over `α` of the products over `l` of the
spaces of multilinear functors. If the objects of `P` are quasicategories, they are Kan complexes.

The projection to finite pointed sets is locally constant, so that it induces a map from the
simplicial nerve to the nerve of the category of finite pointed sets. For the small quasicategories
with `κ`-small colimits it is the symmetric monoidal structure given by the tensor product.

## Main definitions

* `SSet.MultilinearOperators K P`: the simplicial category.
* `SSet.MultilinearOperators.toFinPointed`: the projection to finite pointed sets.

## References

* J. Lurie, *Higher Algebra*, Notation 4.8.1.2 and Proposition 4.8.1.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet

variable {ι : Type w'}

/-- The objects of the class `P` are quasicategories with colimits of the shapes `K`. -/
class IsColimitClass (K : ι → SSet.{u}) (P : SSet.{u} → Prop) : Prop where
  quasicategory {X : SSet.{u}} (hX : P X) : X.Quasicategory
  hasColimitsOfShapes {X : SSet.{u}} (hX : P X) : HasColimitsOfShapes K X

/-- Finite sequences of simplicial sets in the class `P`. -/
@[nolint unusedArguments]
structure MultilinearOperators (_ : ι → SSet.{u}) (P : SSet.{u} → Prop) : Type (u + 1) where
  /-- The length of the sequence, as a finite pointed set. -/
  idx : FinPointed.{u}
  /-- The terms of the sequence. -/
  fam : Fin idx.len → SSet.{u}
  prop (i : Fin idx.len) : P (fam i)

/-- The elements of `⟨m⟩` over a given element of `⟨n⟩` other than the base point. -/
abbrev _root_.TauCeti.FinPointed.Hom.Over {m n : FinPointed.{u}} (α : m ⟶ n) (l : Fin n.len) :
    Type :=
  {i : Fin m.len // α.toFun i.succ = l.succ}

namespace MultilinearOperators

variable {K : ι → SSet.{u}} {P : SSet.{u} → Prop}

/-- The functors in the component `l` of a morphism over `α`. -/
abbrev component (X Y : MultilinearOperators K P) (α : X.idx ⟶ Y.idx) (l : Fin Y.idx.len) :
    SSet.{u} :=
  multilinear K (fun i : FinPointed.Hom.Over α l ↦ X.fam i.val) (Y.fam l)

/-- The mapping simplicial sets. -/
abbrev mapping (X Y : MultilinearOperators K P) : SSet.{u} :=
  sigmaObj fun α : X.idx ⟶ Y.idx ↦ piObj (component X Y α)

/-- The inclusion of fibers of `α` into the fibers of `α ≫ β`. -/
abbrev overIncl {l m n : FinPointed.{u}} (α : l ⟶ m) (β : m ⟶ n) (k : Fin n.len)
    (j : FinPointed.Hom.Over β k) (i : FinPointed.Hom.Over α j.val) :
    FinPointed.Hom.Over (α ≫ β) k :=
  ⟨i.val, (congrArg β.toFun i.property).trans j.property⟩

lemma bijective_overIncl {l m n : FinPointed.{u}} (α : l ⟶ m) (β : m ⟶ n) (k : Fin n.len) :
    Function.Bijective fun p : Σ j, FinPointed.Hom.Over α (j : FinPointed.Hom.Over β k).val ↦
      overIncl α β k p.1 p.2 := by
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨j', hj'⟩, ⟨i', hi'⟩⟩ h
    obtain rfl : i = i' := congrArg Subtype.val h
    obtain rfl : j = j' := Fin.succ_injective _ (hi.symm.trans hi')
    rfl
  · obtain ⟨j, hj⟩ := FinPointed.exists_eq_succ_of_toFun_ne_zero (g := β) (x := α.toFun i.succ)
      (by rw [← FinPointed.comp_toFun, hi]; exact Fin.succ_ne_zero k)
    exact ⟨⟨⟨j, by rw [← hj, ← FinPointed.comp_toFun, hi]⟩, ⟨i, hj⟩⟩, rfl⟩

/-- The composite of simplices of the mapping simplicial sets. -/
@[expose]
def compSimplex {X Y Z : MultilinearOperators K P} {n : SimplexCategoryᵒᵖ}
    (f : (mapping X Y).obj n) (g : (mapping Y Z).obj n) : (mapping X Z).obj n :=
  ⟨f.1 ≫ g.1, fun l ↦ ⟨(multiComp (overIncl f.1 g.1 l) (fun i ↦ X.fam i.val)
      (fun j ↦ Y.fam j.val) (Z.fam l)).app n (fun j ↦ (f.2 j.val).val, (g.2 l).val),
    multiComp_mem _ (bijective_overIncl f.1 g.1 l) (fun j ↦ (f.2 j.val).property)
      (g.2 l).property⟩⟩

/-- Composition. -/
@[expose]
def mappingComp (X Y Z : MultilinearOperators K P) :
    mapping X Y ⊗ mapping Y Z ⟶ mapping X Z where
  app n := ↾fun x ↦ compSimplex x.1 x.2
  naturality m n f := by
    ext x
    refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Subtype.ext ?_))
    exact (map_multiComp_app (overIncl x.1.1 x.2.1 l) (fun i ↦ X.fam i.val)
      (fun j ↦ Y.fam j.val) (Z.fam l) f (fun j ↦ (x.1.2 j.val).val) (x.2.2 l).val).symm

/-- The projection to a factor, as a constant simplex of the function complex. -/
@[expose]
def projSimplex {I : Type} (A : I → SSet.{u}) (i : I) (n : SimplexCategoryᵒᵖ) :
    ((ihom (piObj A)).obj (A i)).obj n :=
  show Functor.HomObj _ _ _ from { app _ _ := ↾fun x ↦ x i }

lemma ihomObj₀Equiv_projSimplex {I : Type} (A : I → SSet.{u}) (i : I) :
    ihomObj₀Equiv _ _ (projSimplex A i (op ⦋0⦌)) = piObj.proj A i := by
  rw [ihomObj₀Equiv_apply]
  rfl

lemma projSimplex_mem {I : Type} [Subsingleton I] (A : I → SSet.{u}) (i : I)
    (n : SimplexCategoryᵒᵖ) : projSimplex A i n ∈ (multilinear K A (A i)).obj n := by
  have h : projSimplex A i n = ((ihom (piObj A)).obj (A i)).map
      ((SimplexCategory.const n.unop ⦋0⦌ 0).op) (projSimplex A i (op ⦋0⦌)) := rfl
  rw [h]
  refine (multilinear K A (A i)).map _ ((mem_multilinear_obj_zero_iff _).2 ?_)
  refine (congrArg (ColimitSketch.IsContinuous _) (ihomObj₀Equiv_projSimplex A i)).mpr ?_
  rintro k φ ⟨j, hj, -⟩
  obtain rfl := Subsingleton.elim i j
  exact hj

instance {m : FinPointed.{u}} (l : Fin m.len) : Subsingleton (FinPointed.Hom.Over (𝟙 m) l) :=
  ⟨fun i j ↦ Subtype.ext (Fin.succ_injective _ (i.property.trans j.property.symm))⟩

/-- The identity morphisms. -/
@[expose]
def mappingId (X : MultilinearOperators K P) : 𝟙_ SSet.{u} ⟶ mapping X X where
  app n := ↾fun _ ↦ ⟨𝟙 _, fun l ↦
    ⟨projSimplex (fun i : FinPointed.Hom.Over (𝟙 X.idx) l ↦ X.fam i.val) ⟨l, rfl⟩ n,
      projSimplex_mem (fun i : FinPointed.Hom.Over (𝟙 X.idx) l ↦ X.fam i.val) ⟨l, rfl⟩ n⟩⟩

/-- Simplices of the mapping simplicial sets over the same map are equal if their components are. -/
lemma mapping_ext {X Y : MultilinearOperators K P} {n : SimplexCategoryᵒᵖ}
    {α : X.idx ⟶ Y.idx} {f g : ∀ l, (component X Y α l).obj n}
    (h : ∀ l, (f l).val = (g l).val) :
    (⟨α, f⟩ : (mapping X Y).obj n) = ⟨α, g⟩ :=
  congrArg (Sigma.mk α) (funext fun l ↦ Subtype.ext (h l))

/-- Morphisms are the vertices of the mapping simplicial sets. -/
@[simps]
instance : Category (MultilinearOperators K P) where
  Hom X Y := (mapping X Y) _⦋0⦌
  id X := (mappingId X).app _ PUnit.unit
  comp f g := compSimplex f g
  id_comp _ := mapping_ext fun _ ↦ rfl
  comp_id _ := mapping_ext fun _ ↦ rfl
  assoc _ _ _ := mapping_ext fun _ ↦ rfl

instance : EnrichedCategory SSet.{u} (MultilinearOperators K P) where
  Hom := mapping
  id := mappingId
  comp := mappingComp
  id_comp X Y := by
    ext n x
    exact mapping_ext fun _ ↦ rfl
  comp_id X Y := by
    ext n x
    exact mapping_ext fun _ ↦ rfl
  assoc W X Y Z := by
    ext n x
    exact mapping_ext fun _ ↦ rfl

instance : SimplicialCategory (MultilinearOperators K P) where
  homEquiv := (SSet.unitHomEquiv _).symm
  homEquiv_id _ := rfl
  homEquiv_comp f g := by
    apply (SSet.unitHomEquiv _).injective
    refine ((SSet.unitHomEquiv _).apply_symm_apply (compSimplex f g)).trans ?_
    exact congrArg₂ compSimplex ((SSet.unitHomEquiv _).apply_symm_apply f).symm
      ((SSet.unitHomEquiv _).apply_symm_apply g).symm

lemma sHom_eq (X Y : MultilinearOperators K P) : sHom X Y = mapping X Y := rfl

lemma homEquiv'_apply {X Y : MultilinearOperators K P} (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv _).apply_symm_apply _

lemma homEquiv'_symm_apply {X Y : MultilinearOperators K P} (f : (sHom X Y) _⦋0⦌) :
    (homEquiv' X Y).symm f = f :=
  (Equiv.symm_apply_eq _).2 (homEquiv'_apply _).symm

variable (K P) in
/-- The projection to the category of finite pointed sets, in the universe of the category of
sequences. -/
@[expose]
def toFinPointed : MultilinearOperators K P ⥤ FinPointed.{u + 1} where
  obj X := .mk X.idx.len
  map f := .mk f.1.toFun f.1.map_zero

instance : IsLocallyConstant (toFinPointed K P) where
  map_eq s := by
    rw [homEquiv'_symm_apply, homEquiv'_symm_apply]
    rfl

/-- If the objects are quasicategories, the mapping simplicial sets are Kan complexes. -/
instance [IsColimitClass K P] (X Y : MultilinearOperators K P) : KanComplex (X ⟶[SSet] Y) := by
  have (l : Fin Y.idx.len) : (Y.fam l).Quasicategory := IsColimitClass.quasicategory K (Y.prop l)
  exact inferInstanceAs (KanComplex (mapping X Y))

end MultilinearOperators

end SSet

end
