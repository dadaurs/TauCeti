/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Operators
public import TauCeti.AlgebraicTopology.SimplicialNerve.CoCartesian

/-!
# CoCartesian edges in the simplicial category of multilinear functors

Let `f` be a morphism in `MultilinearOperators K P` over a map `α` of finite pointed sets. Its
component at `j` is a functor `∏ (α i = j), X i ⟶ Y j` which preserves colimits in each variable. If
every component is universal with this property, then the edge given by `f` in the simplicial nerve
is coCartesian over the nerve of the category of finite pointed sets.

## Main results

* `SSet.MultilinearOperators.isCoCartesian_edgeMk`.

## References

* J. Lurie, *Higher Algebra*, Proposition 4.8.1.3.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
  TauCeti SimplicialCategory SimplicialNerve

namespace SSet.MultilinearOperators

variable {ι : Type w'} {K : ι → SSet.{u}} {P : SSet.{u} → Prop} {X Y Z : MultilinearOperators K P}

/-- The functor given by a component of a morphism. -/
@[expose]
def functor (f : X ⟶ Y) (j : Fin Y.idx.len) :
    (piObj fun i : FinPointed.Hom.Over f.1 j ↦ X.fam i.val) ⟶ Y.fam j :=
  ihomObj₀Equiv _ _ (f.2 j).val

/-- The functor given by the components of a morphism over an element of a finite pointed set. -/
abbrev piFunctor (f : X ⟶ Y) {n : FinPointed.{u}} (β : Y.idx ⟶ n) (l : Fin n.len) :
    (piObj fun i : FinPointed.Hom.Over (f.1 ≫ β) l ↦ X.fam i.val) ⟶
      piObj fun j : FinPointed.Hom.Over β l ↦ Y.fam j.val :=
  piObj.lift fun j ↦ piObj.reindex (overIncl f.1 β l j) (fun i ↦ X.fam i.val) ≫ functor f j.val

/-- Precomposition with a morphism is componentwise precomposition with functors. -/
lemma eHomWhiskerRight_app_val (f : X ⟶ Y) (Z : MultilinearOperators K P) {n : SimplexCategoryᵒᵖ}
    (β : Y.idx ⟶ Z.idx) (g : (piObj (component Y Z β)).obj n) :
    ∃ g' : (piObj (component X Z (f.1 ≫ β))).obj n,
      (eHomWhiskerRight SSet f Z).app n ((sigmaObj.ι _ β).app n g) =
        (sigmaObj.ι (fun α : X.idx ⟶ Z.idx ↦ piObj (component X Z α)) (f.1 ≫ β)).app n g' ∧
      ∀ l, (g' l).val = ((pre (piFunctor f β l)).app (Z.fam l)).app n (g l).val :=
  ⟨(compSimplex ((mapping X Y).map (SimplexCategory.const n.unop ⦋0⦌ 0).op f)
      ((sigmaObj.ι (fun β : Y.idx ⟶ Z.idx ↦ piObj (component Y Z β)) β).app n g)).2, rfl,
    fun l ↦ multiComp_app_const (overIncl f.1 β l) (fun i ↦ X.fam i.val) (fun j ↦ Y.fam j.val)
      (Z.fam l) (fun j ↦ (f.2 j.val).val) (g l).val⟩

/-- The components of a morphism are universal. -/
@[expose]
def IsUniversal (f : X ⟶ Y) : Prop :=
  ∀ j, ColimitSketch.IsLocalEquivalence
    (X := .pi fun i : FinPointed.Hom.Over f.1 j ↦ .ofSSet K (X.fam i.val))
    (Y := .ofSSet K (Y.fam j)) (functor f j)

lemma IsUniversal.piFunctor {f : X ⟶ Y} (hf : IsUniversal f) {n : FinPointed.{u}} (β : Y.idx ⟶ n)
    (l : Fin n.len) : ColimitSketch.IsLocalEquivalence
      (X := .pi fun i : FinPointed.Hom.Over (f.1 ≫ β) l ↦ .ofSSet K (X.fam i.val))
      (Y := .pi fun j : FinPointed.Hom.Over β l ↦ .ofSSet K (Y.fam j.val)) (piFunctor f β l) :=
  have h₁ := ColimitSketch.isLocalEquivalence_sigma (overIncl f.1 β l) (bijective_overIncl f.1 β l)
    fun i ↦ .ofSSet K (X.fam i.val)
  have h₂ := ColimitSketch.IsLocalEquivalence.pi
    (X := fun j : FinPointed.Hom.Over β l ↦
      .pi fun i : FinPointed.Hom.Over f.1 j.val ↦ .ofSSet K (X.fam i.val))
    (Y := fun j ↦ .ofSSet K (Y.fam j.val)) (k := fun j ↦ functor f j.val) fun j ↦ hf j.val
  h₁.comp h₂

/-- A map of finite pointed sets, in the universe of the category of sequences. -/
abbrev ofFinPointed (β : (toFinPointed K P).obj Y ⟶ (toFinPointed K P).obj Z) : Y.idx ⟶ Z.idx :=
  .mk β.toFun β.map_zero

/-- The simplices over a map of finite pointed sets. -/
lemma index_eq_of_mem {β : (toFinPointed K P).obj Y ⟶ (toFinPointed K P).obj Z}
    {n : SimplexCategoryᵒᵖ} {x : (mapping Y Z).obj n}
    (hx : x ∈ (sHomOver (toFinPointed K P) β).obj n) : x.1 = ofFinPointed β := by
  have h := (mem_fullEnhancedSubcategory_obj_iff _ _).1 hx (SimplexCategory.const _ _ 0)
  rw [homEquiv'_symm_apply] at h
  have h' := congrArg FinPointed.Hom.toFun h
  exact FinPointed.Hom.ext h'

/-- The simplices over a map of finite pointed sets. -/
lemma range_ι_le (β : (toFinPointed K P).obj Y ⟶ (toFinPointed K P).obj Z) :
    Subcomplex.range (sigmaObj.ι (fun β : Y.idx ⟶ Z.idx ↦ piObj (component Y Z β))
      (ofFinPointed β)) ≤ sHomOver (toFinPointed K P) β := by
  refine (range_le_sHomOver_iff (toFinPointed K P) (X := Y) (Y := Z) _).2 fun x ↦ ?_
  rw [homEquiv'_symm_apply]
  rfl

private lemma exists_factor {T : SSet.{u}}
    {β : (toFinPointed K P).obj Y ⟶ (toFinPointed K P).obj Z}
    (t : T ⟶ (sHomOver (toFinPointed K P) β : SSet)) :
    ∃ t' : T ⟶ piObj (component Y Z (ofFinPointed β)),
      t' ≫ sigmaObj.ι (fun β : Y.idx ⟶ Z.idx ↦ piObj (component Y Z β)) _ =
        t ≫ (sHomOver (toFinPointed K P) β).ι :=
  sigmaObj.exists_comp_ι_eq _ _ fun _ x ↦ index_eq_of_mem (t.app _ x).property

variable [IsColimitClass K P]

/-- **Universal multilinear functors are coCartesian.** -/
theorem isCoCartesian_edgeMk (f : X ⟶ Y) (hf : IsUniversal f) :
    (SimplicialNerve.edgeMk f).IsCoCartesian (projection (toFinPointed K P)) := by
  refine SimplicialNerve.isCoCartesian_edgeMk _ f fun Z β S T j hj ↦ ⟨fun {t b} sq ↦ ⟨?_⟩⟩
  have : Mono j := hj
  obtain ⟨t', ht'⟩ := exists_factor t
  obtain ⟨b', hb'⟩ := exists_factor (β := (toFinPointed K P).map f ≫ β) b
  have key (n) (s : S.obj n) (l : Fin Z.idx.len) :
      ((pre (piFunctor f (ofFinPointed β) l)).app (Z.fam l)).app n ((t'.app n s) l).val =
        ((b'.app n (j.app n s)) l).val := by
    obtain ⟨g', hg', hg''⟩ := eHomWhiskerRight_app_val f Z (ofFinPointed β) (t'.app n s)
    have h₁ : t ≫ (sHomOver (toFinPointed K P) β).ι ≫ eHomWhiskerRight SSet f Z =
        j ≫ b ≫ (sHomOver (toFinPointed K P) ((toFinPointed K P).map f ≫ β)).ι := by
      rw [← precompOver_ι, reassoc_of% sq.w]
    rw [← hb', reassoc_of% ht'.symm] at h₁
    have h₂ := hg'.symm.trans (congrArg (fun k ↦ k.app n s) h₁)
    have h₃ : g' = b'.app n (j.app n s) := eq_of_heq (Sigma.mk.inj h₂).2
    rw [← hg'', h₃]
  have hq (l : Fin Z.idx.len) :
      ∃ q : T ⟶ component Y Z (ofFinPointed β) l, j ≫ q = t' ≫ piObj.proj _ l ∧
        q ≫ Subcomplex.ι _ ≫ (pre (piFunctor f (ofFinPointed β) l)).app (Z.fam l) =
          (b' ≫ piObj.proj _ l) ≫ Subcomplex.ι _ := by
    have := IsColimitClass.quasicategory K (Z.prop l)
    refine exists_lift_multilinear_pre (hf.piFunctor _ l)
      (IsColimitClass.hasColimitsOfShapes (Z.prop l)) j _ _ ?_
    ext n s
    exact key n s l
  choose q hq₁ hq₂ using hq
  let r : T ⟶ sHomOver (toFinPointed K P) β := Subcomplex.lift (piObj.lift q ≫
    sigmaObj.ι (fun β : Y.idx ⟶ Z.idx ↦ piObj (component Y Z β)) (ofFinPointed β))
      ((Subfunctor.range_comp_le _ _).trans (range_ι_le β))
  have hr : r ≫ (sHomOver (toFinPointed K P) β).ι = piObj.lift q ≫
      sigmaObj.ι (fun β : Y.idx ⟶ Z.idx ↦ piObj (component Y Z β)) (ofFinPointed β) :=
    Subcomplex.lift_ι _ _
  refine ⟨r, ?_, ?_⟩
  · rw [← cancel_mono (sHomOver (toFinPointed K P) β).ι, Category.assoc, hr, ← ht']
    rw [← Category.assoc]
    exact congrArg (· ≫ sigmaObj.ι _ _) (piObj.hom_ext hq₁)
  · rw [← cancel_mono (sHomOver (toFinPointed K P) _).ι, Category.assoc, precompOver_ι,
      reassoc_of% hr, ← hb']
    ext n s
    obtain ⟨g', hg', hg''⟩ := eHomWhiskerRight_app_val f Z (ofFinPointed β)
      ((piObj.lift q).app n s)
    refine hg'.trans (congrArg (Sigma.mk _) (funext fun l ↦ Subtype.ext ((hg'' l).trans ?_)))
    exact congrArg (fun k ↦ k.app n s) (hq₂ l)

end SSet.MultilinearOperators

end
