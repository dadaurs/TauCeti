/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CoherentGlue

/-!
# Coherent points at an object, and their values in cotensors

A coherent point of a simplicial copresheaf `M` along a homotopy coherent diagram indexed by the
single vertex `0`, that is along an object `X`, is a vertex of `M X`. For the cotensor
`X ↦ Fun(K, M X)^≃` such a vertex is a map `K ⟶ M X`.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.CoherentPoint.vertex`, `.ofVertex`: coherent points at an
  object and vertices.
* `CategoryTheory.SimplicialCopresheaf.CoherentPoint.value`, `.ofValue`: coherent points of
  `X ↦ Fun(K, M X)^≃` at an object and maps out of `K`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.CoherentPoint.value_postcomp`: restriction along `K ⟶ K'` is
  precomposition.
* `CategoryTheory.SimplicialCopresheaf.cotensorMap_comp_pointsMap`: the functoriality of the
  coherent points of `X ↦ Fun(K, M X)^≃` in `K`.

## References

* J. Lurie, *Higher Topos Theory*, §4.2.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet SimplicialNerve

universe v u

namespace CategoryTheory.SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M N : SimplicialCopresheaf C}

section vertex

variable {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C}

/-- The only set with greatest element `0`. -/
private def bot : TopSet (⟨0⟩ : ULift.{v} (Fin 1)) :=
  ⟨{⟨0⟩}, rfl, fun _ hk ↦ hk.le⟩

private instance : Subsingleton (TopSet (⟨0⟩ : ULift.{v} (Fin 1))) :=
  ⟨fun S T ↦ Subtype.ext (Set.ext fun l ↦ by
    obtain rfl : l = ⟨0⟩ := Subsingleton.elim _ _
    exact ⟨fun _ ↦ T.property.1, fun _ ↦ S.property.1⟩)⟩

private lemma eq_const_bot {Y : SSet.{v}}
    (f : nerve (TopSet (⟨0⟩ : ULift.{v} (Fin 1))) ⟶ Y) :
    f = const (f.app _ (nerveEquiv.symm bot)) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  let k : n.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  refine .trans (congrArg (f.app n) (nerve.ext_of_isThin (C := TopSet _)
    (funext fun t ↦ Subsingleton.elim _ _))) (NatTrans.naturality_apply f k.op _)

namespace CoherentPoint

/-- The vertex given by a coherent point at an object. -/
def vertex (a : CoherentPoint M F) : (M.obj (F.obj ⟨⟨0⟩⟩)) _⦋0⦌ :=
  (a.app ⟨0⟩).app _ (nerveEquiv.symm bot)

lemma vertex_eq (a : CoherentPoint M F) :
    a.vertex = (a.app ⟨0⟩).app (op ⦋0⦌)
      (nerveEquiv.symm ⟨{⟨0⟩}, rfl, fun _ hk ↦ hk.le⟩) := (rfl)

lemma vertex_postcomp (a : CoherentPoint M F) (φ : Hom M N) :
    (a.postcomp φ).vertex = (φ.app _).app _ a.vertex := by
  rfl

lemma vertex_injective : Function.Injective (vertex : CoherentPoint M F → _) := by
  intro a a' h
  refine CoherentPoint.ext fun ⟨i⟩ ↦ ?_
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (eq_const_bot _).trans ((congrArg _ h).trans (eq_const_bot _).symm)

/-- The coherent point at an object given by a vertex. -/
def ofVertex (x : (M.obj (F.obj ⟨⟨0⟩⟩)) _⦋0⦌) : CoherentPoint M F where
  app i := const (show (M.obj (F.obj ⟨i⟩)) _⦋0⦌ from
    (Subsingleton.elim (⟨0⟩ : ULift.{v} (Fin 1)) i) ▸ x)
  comp := by
    rintro ⟨i⟩ ⟨j⟩ h
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
    let X := F.obj ⟨⟨0⟩⟩
    let z : (M.obj X).obj n := (const x : Δ[0] ⟶ M.obj X).app n (stdSimplex.const 0 0 n)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (M.act_id X) n) z
    refine h₁.symm.trans (congrArg (fun b ↦ (M.act X X).app n (z, b)) ?_)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id ⟨⟨0⟩⟩) n) PUnit.unit
    refine h₂.symm.trans (congrArg ((F.map ⟨⟨0⟩⟩ ⟨⟨0⟩⟩).app n) ?_)
    refine nerve.ext_of_isThin (C := SimplicialThickening.Path (⟨0⟩ : ULift.{v} (Fin 1)) ⟨0⟩)
      (funext fun t ↦ SimplicialThickening.Path.ext (Set.ext fun ⟨l⟩ ↦ ?_))
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact iff_of_true (SimplicialThickening.Path.left _) (SimplicialThickening.Path.left _)

lemma vertex_ofVertex (x : (M.obj (F.obj ⟨⟨0⟩⟩)) _⦋0⦌) : (ofVertex x).vertex = x := by
  change (const x : _ ⟶ M.obj _).app _ _ = x
  simp

end CoherentPoint

end vertex

variable [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] {K K' K'' : SSet.{v}}

lemma cotensorMap_comp_app (k : K ⟶ K') (k' : K' ⟶ K'') (X : C) :
    (M.cotensorMap k').app X ≫ (M.cotensorMap k).app X = (M.cotensorMap (k ≫ k')).app X :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Functor.functorHom_ext fun c a ↦ by
      ext y
      exact (M.cotensorMap_app_app k X _ a y).trans ((M.cotensorMap_app_app k' X x a _).trans
        (M.cotensorMap_app_app (k ≫ k') X x a y).symm)))

lemma cotensorMap_id_app (X : C) : (M.cotensorMap (𝟙 K)).app X = 𝟙 _ :=
  NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Functor.functorHom_ext fun c a ↦ by
      ext y
      exact M.cotensorMap_app_app (𝟙 K) X x a y))

/-- The coherent points of `X ↦ Fun(K, M X)^≃` are functorial in `K`. -/
@[reassoc]
lemma cotensorMap_comp_pointsMap (k : K ⟶ K') (k' : K' ⟶ K'') :
    (M.cotensorMap k').pointsMap ≫ (M.cotensorMap k).pointsMap =
      (M.cotensorMap (k ≫ k')).pointsMap :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Sigma.mk x.1) (CoherentPoint.ext fun i ↦ (Category.assoc _ _ _).trans
      (congrArg (x.2.app i ≫ ·) (cotensorMap_comp_app k k' _))))

lemma cotensorMap_id_pointsMap : (M.cotensorMap (𝟙 K)).pointsMap = 𝟙 _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    congrArg (Sigma.mk x.1) (CoherentPoint.ext fun i ↦
      (congrArg (x.2.app i ≫ ·) (cotensorMap_id_app _)).trans (Category.comp_id _)))

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
@[reassoc]
lemma pointsMap_π (φ : Hom M N) : φ.pointsMap ≫ pointsπ N = pointsπ M :=
  rfl

namespace CoherentPoint

variable {F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C}

/-- The map given by a coherent point of `X ↦ Fun(K, M X)^≃` at an object. -/
def value (a : CoherentPoint (M.cotensor K) F) : K ⟶ M.obj (F.obj ⟨⟨0⟩⟩) :=
  ihomObj₀Equiv K _ (show (((ihom K).obj (M.obj _)).core : SSet) _⦋0⦌ from a.vertex).val

lemma value_eq (a : CoherentPoint (M.cotensor K) F) : a.value = ihomObj₀Equiv K _
    (show (((ihom K).obj (M.obj _)).core : SSet) _⦋0⦌ from a.vertex).val := (rfl)

/-- The coherent point of `X ↦ Fun(K, M X)^≃` at an object given by a map. -/
def ofValue (g : K ⟶ M.obj (F.obj ⟨⟨0⟩⟩)) : CoherentPoint (M.cotensor K) F :=
  ofVertex (show (((ihom K).obj (M.obj _)).core : SSet) _⦋0⦌ from
    ⟨(ihomObj₀Equiv K _).symm g, mem_core_obj_zero _⟩)

@[simp]
lemma value_ofValue (g : K ⟶ M.obj (F.obj ⟨⟨0⟩⟩)) :
    (ofValue g : CoherentPoint (M.cotensor K) F).value = g :=
  (congrArg (fun x : (((ihom K).obj (M.obj _)).core : SSet) _⦋0⦌ ↦ ihomObj₀Equiv K _ x.val)
    (vertex_ofVertex (M := M.cotensor K) (F := F) _)).trans ((ihomObj₀Equiv K _).apply_symm_apply g)

lemma value_injective : Function.Injective (value : CoherentPoint (M.cotensor K) F → _) :=
  fun _ _ h ↦ vertex_injective (Subtype.ext ((ihomObj₀Equiv K _).injective h))

/-- Restriction along `K ⟶ K'` is precomposition. -/
lemma value_postcomp (k : K ⟶ K') (a : CoherentPoint (M.cotensor K') F) :
    (a.postcomp (M.cotensorMap k)).value = k ≫ a.value :=
  (congrArg (ihomObj₀Equiv K _) (cotensorMap_app_val k _ a.vertex)).trans
    (ihomObj₀Equiv_pre_app k _)

end CoherentPoint

end CategoryTheory.SimplicialCopresheaf
