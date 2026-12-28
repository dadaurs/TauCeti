/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty.Subcategory
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.FunctorEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Operators
public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Unary
public import TauCeti.AlgebraicTopology.SimplicialCategory.Power
public import TauCeti.AlgebraicTopology.SimplicialNerve.Embedding

/-!
# The fibers of the simplicial category of multilinear functors

Let `Q` be the quasicategory of quasicategories in a class `P` with colimits of the shapes `K` and
of functors preserving them. We show that the fiber over `⟨m⟩` of the projection from the
simplicial nerve of `MultilinearOperators K P` to the nerve of the category of finite pointed sets
is the `m`-fold power of `Q`.

## Main definitions

* `SSet.MultilinearOperators.embedding`: the simplicial functor from a power.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SimplicialCategory SimplicialNerve

namespace SSet.MultilinearOperators

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop}

variable (K P) in
/-- The objects of the class `PQ` are the quasicategories in `P`, and the functors in the class `W`
between them are the functors which preserve colimits of the shapes `K`. -/
class IsLinearPart (PQ : ObjectProperty QCat.{u}) (W : QCat.FunctorProperty.{u}) : Prop where
  of_prop {X : QCat.{u}} (hX : PQ X) : P X.obj
  exists_prop {X : SSet.{u}} (hX : P X) : ∃ h : X.Quasicategory, PQ ⟨X, h⟩
  functor_iff {X Y : QCat.{u}} (hX : PQ X) (hY : PQ Y) (f : X ⟶ Y) :
    W f ↔ PreservesColimitsOfShapes K f.hom

variable (PQ : ObjectProperty QCat.{u}) (W : QCat.FunctorProperty.{u}) [W.IsMultiplicative]

/-- The simplicial category of quasicategories with colimits. -/
abbrev Linear := CatInftyΔ.subcategory PQ W

variable {PQ W}

/-- The simplicial set underlying an object. -/
abbrev Linear.toSSet (A : Linear PQ W) : SSet.{u} := A.obj.obj.obj.toSSet

/-- The inclusion of the mapping simplicial sets into the function complexes. -/
abbrev Linear.incl (A B : Linear PQ W) : sHom A B ⟶ (ihom A.toSSet).obj B.toSSet where
  app n := ↾fun x ↦ x.val.val

/-- The simplices of the mapping simplicial sets. -/
lemma IsLinearPart.mem_iff (hL : IsLinearPart K P PQ W) (A B : Linear PQ W) {n : SimplexCategoryᵒᵖ}
    (x : ((ihom A.toSSet).obj B.toSSet).obj n) :
    (∃ y, (Linear.incl A B).app n y = x) ↔
      x ∈ ((ihom A.toSSet).obj B.toSSet).core.obj n ∧ ∀ v : ⦋0⦌ ⟶ n.unop,
        PreservesColimitsOfShapes K
          (ihomObj₀Equiv _ _ (((ihom A.toSSet).obj B.toSSet).map v.op x)) := by
  have key (z : (sHom A.obj.obj B.obj.obj) _⦋0⦌) :
      (W.inverseImage CatInftyΔ.toQCat) ((homEquiv' _ _).symm z) ↔
        PreservesColimitsOfShapes K (ihomObj₀Equiv _ _ z.val) := by
    refine Iff.trans (hL.functor_iff A.property B.property _) ?_
    refine Iff.of_eq (congrArg (PreservesColimitsOfShapes K) ?_)
    refine (congrArg (·.hom) (CatInftyΔ.toQCat_map_symm_homEquiv' _ _ z)).trans ?_
    exact QCat.homEquiv'_symm_hom _
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val.property, fun v ↦ (key _).1 ((mem_fullEnhancedSubcategory_obj_iff _ _).1
      y.property v)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨⟨x, h₁⟩, (mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ (key _).2 (h₂ v)⟩, rfl⟩

variable [hL : IsLinearPart K P PQ W]

include hL in
lemma unary_mem {I : Type} [Subsingleton I] (A : I → Linear PQ W) (B : Linear PQ W) (i : I)
    {n : SimplexCategoryᵒᵖ} (x : (sHom (A i) B).obj n) :
    (unary (fun j ↦ (A j).toSSet) i B.toSSet).app n x.val.val ∈
      (multilinear K (fun j ↦ (A j).toSSet) B.toSSet).obj n :=
  (unary_app_mem_multilinear_iff K _).2 ((hL.mem_iff (A i) B _).1 ⟨x, rfl⟩)

/-- The sequence of simplicial sets given by an object of the power. -/
abbrev ofPower (m : FinPointed.{u}) (A : Power (Fin m.len) (Linear PQ W)) :
    MultilinearOperators K P where
  idx := m
  fam l := (A.obj l).toSSet
  prop l := hL.of_prop (A.obj l).property

/-- The components of the embedding of the power. -/
@[expose]
noncomputable def ofPowerMap (m : FinPointed.{u}) (A B : Power (Fin m.len) (Linear PQ W)) :
    (A ⟶[SSet] B) ⟶ piObj (component (K := K) (P := P) (ofPower m A) (ofPower m B) (𝟙 m)) where
  app n := ↾fun x l ↦ ⟨(unary (fun i : FinPointed.Hom.Over (𝟙 m) l ↦ (A.obj i.val).toSSet)
    ⟨l, rfl⟩ (B.obj l).toSSet).app n (x l).val.val,
      unary_mem (P := P) (fun i : FinPointed.Hom.Over (𝟙 m) l ↦ A.obj i.val) (B.obj l) ⟨l, rfl⟩
        (x l)⟩
  naturality _ _ _ := rfl

/-- The embedding of the power. -/
@[expose, simps obj]
noncomputable def embedding (m : FinPointed.{u}) :
    EnrichedFunctor SSet.{u} (Power (Fin m.len) (Linear PQ W)) (MultilinearOperators K P) where
  obj := ofPower m
  map A B := ofPowerMap m A B ≫ sigmaObj.ι
    (fun α : m ⟶ m ↦ piObj (component (K := K) (P := P) (ofPower m A) (ofPower m B) α)) (𝟙 m)
  map_id A := by
    ext n x
    refine congrArg (Sigma.mk (𝟙 m)) (funext fun l ↦ Subtype.ext ?_)
    rfl
  map_comp A B C := by
    ext n x
    refine congrArg (Sigma.mk (𝟙 m)) (funext fun l ↦ Subtype.ext ?_)
    rfl

omit [W.IsMultiplicative] hL in
lemma Linear.toSSet_injective [W.IsMultiplicative] :
    Function.Injective (Linear.toSSet (PQ := PQ) (W := W)) := by
  rintro ⟨⟨⟨⟨A⟩, hA⟩⟩, hA'⟩ ⟨⟨⟨⟨B⟩, hB⟩⟩, hB'⟩ (rfl : A = B)
  rfl

lemma embedding_injective (m : FinPointed.{u}) :
    Function.Injective (embedding (K := K) (P := P) (PQ := PQ) (W := W) m).obj := by
  rintro ⟨A⟩ ⟨B⟩ h
  have h' : (fun l ↦ (A l).toSSet) = fun l ↦ (B l).toSSet :=
    eq_of_heq (MultilinearOperators.mk.inj h).2
  exact congrArg _ (funext fun l ↦ Linear.toSSet_injective (congrFun h' l))

instance (m : FinPointed.{u}) (A B : Power (Fin m.len) (Linear PQ W)) :
    Mono ((embedding (K := K) (P := P) m).map A B) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun n ↦ (mono_iff_injective _).2 fun x y h ↦ funext fun l ↦ ?_
  have h' := congrFun (eq_of_heq (Sigma.mk.inj h).2) l
  have h'' := (isIso_iff_bijective ((unary (fun i : FinPointed.Hom.Over (𝟙 m) l ↦
    (A.obj i.val).toSSet) ⟨l, rfl⟩ (B.obj l).toSSet).app n)).1 inferInstance
  exact Subtype.ext (Subtype.ext (h''.1 (congrArg Subtype.val h')))

/-- **The fiber over `⟨m⟩`.** The simplicial nerve of the power is the fiber of the projection. -/
theorem exists_iso_fiber (m : FinPointed.{u}) :
    ∃ e : SimplicialNerve (Power (Fin m.len) (Linear PQ W)) ≅
        fiber (projection (toFinPointed K P)) (nerveEquiv.symm (.mk m.len)),
      e.hom ≫ (fiber (projection (toFinPointed K P)) (nerveEquiv.symm (.mk m.len))).ι =
        simplicialNerveMap (embedding m) := by
  refine SimplicialNerve.exists_iso_fiber (toFinPointed K P) (I := embedding m) (fun _ ↦ rfl)
    (embedding_injective m) ?_ ?_ ?_
  · rintro ⟨⟨k⟩, A, hA⟩ h
    obtain rfl : k = m.len := congrArg (fun a : FinPointed.{u + 1} ↦ a.len) h
    choose h hh using fun l ↦ hL.exists_prop (hA l)
    exact ⟨⟨fun l ↦ CatInftyΔ.objMk PQ W ⟨A l, h l⟩ (hh l)⟩, rfl⟩
  · rintro A B n ⟨α, x⟩ hx
    obtain rfl : α = 𝟙 m := by
      have h := hx (SimplexCategory.const _ _ 0)
      rw [homEquiv'_symm_apply] at h
      have h' := congrArg (fun β : FinPointed.mk.{u + 1} m.len ⟶ .mk m.len ↦ β.toFun) h
      exact FinPointed.Hom.ext h'
    have h (l : Fin m.len) : ∃ y : (sHom (A.obj l) (B.obj l)).obj n,
        (unary (fun i : FinPointed.Hom.Over (𝟙 m) l ↦ (A.obj i.val).toSSet) ⟨l, rfl⟩
          (B.obj l).toSSet).app n y.val.val = (x l).val := by
      obtain ⟨z, hz⟩ := ((isIso_iff_bijective ((unary (fun i : FinPointed.Hom.Over (𝟙 m) l ↦
        (A.obj i.val).toSSet) ⟨l, rfl⟩ (B.obj l).toSSet).app n)).1 inferInstance).2 (x l).val
      obtain ⟨y, hy⟩ := (hL.mem_iff (A.obj l) (B.obj l) z).2
        ((unary_app_mem_multilinear_iff
          (A := fun i : FinPointed.Hom.Over (𝟙 m) l ↦ (A.obj i.val).toSSet) (i := ⟨l, rfl⟩) K z).1
          (hz ▸ (x l).property))
      exact ⟨y, (congrArg _ hy).trans hz⟩
    choose y hy using h
    exact ⟨y, congrArg (Sigma.mk (𝟙 m)) (funext fun l ↦ Subtype.ext (hy l))⟩
  · intro A B y
    rw [homEquiv'_symm_apply]
    rfl

end SSet.MultilinearOperators

end
