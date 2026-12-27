/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Tuple.SegalMap

/-!
# The ∞-operad of correspondences

Let `(C, E)` be a geometric setup. We prove that `Corr(C, E)^⊗ ⟶ N(Fin_*)` is an `∞`-operad
(`SSet.corrOperad.infinityOperad`). Its colors are the objects of `C`, and its objects over `⟨n⟩`
are the `n`-tuples of objects of `C` (`SSet.corrOperad.exists_inertProjectionLifts`). The Segal
condition is `SSet.corrOperad.isWeakHomotopyEquivalence_segalMap`.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Definition 2.3.2 and
  Proposition 2.3.3.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Simplicial SimplexCategory TauCeti

namespace SSet.corrOperad

open corr tuple

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} [Quasicategory C]

private lemma ext_zero {F F' : Index.{u} ⦋0⦌ ⥤ FinPointed.{u}ᵒᵖ} (hF : IsLocal F)
    (hF' : IsLocal F') (h : F.obj (interval 0 0 le_rfl) = F'.obj (interval 0 0 le_rfl)) :
    F = F' := by
  have h' : (localDiagram.chain _).app (op ⦋0⦌) ⟨F, hF⟩ =
      (localDiagram.chain _).app (op ⦋0⦌) ⟨F', hF'⟩ :=
    ComposableArrows.ext₀ (congrArg unop h)
  exact congrArg Subtype.val (((localDiagram.ofNerve_chain_app_zero _).symm.trans
    (congrArg ((localDiagram.ofNerve _).app _) h')).trans (localDiagram.ofNerve_chain_app_zero _))

/-- Every finite family of objects over `⟨1⟩` is the family of entries of a tuple. -/
theorem exists_inertProjectionLifts (hE : IsGeometricSetup C E) (k : FinPointed.{u})
    (c : Fin k.len → (corrOperad C E) _⦋0⦌)
    (hc : ∀ i, (proj C E).app _ (c i) = (FinPointed.mk 1).vertex) :
    ∃ (y : (corrOperad C E) _⦋0⦌) (L : InertProjectionLifts (proj C E) k y), L.color = c := by
  let B : Index.{u} ⦋0⦌ ⥤ FinPointed.{u}ᵒᵖ := (Functor.const _).obj (op k)
  have hB : IsLocal B := fun _ _ _ ↦ inferInstanceAs (IsIso (𝟙 (op k)))
  have hk : B.obj (interval (Fin.last _) (Fin.last _) le_rfl) = op k := rfl
  have he {n : SimplexCategoryᵒᵖ} (s : (avoid (containsLast.{u} ⦋0⦌) : SSet.{u}).obj n) : False :=
    s.property 0 (containsLast_zero _)
  let G₀ : (avoid (containsLast.{u} ⦋0⦌) : SSet.{u}) ⟶ tuple C :=
    { app _ := ↾fun s ↦ (he s).elim
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun s ↦ (he s).elim }
  have hG₀ {D : SSet.{u}} (f g : (avoid (containsLast.{u} ⦋0⦌) : SSet.{u}) ⟶ D) : f = g :=
    NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ (he s).elim)
  have hG (i : Fin k.len) : base (c i).val = entryDiagram hB hk i :=
    ext_zero (isLocal_base _) (isLocal_entryDiagram hB hk i)
      ((base_obj_of_app_eq (hc i) _).trans (entryDiagram_obj hB hk i rfl).symm)
  obtain ⟨F, hF, -, hFG⟩ := exists_eq_entry (isEntryCover hB hk) G₀ (hG₀ _ _)
    (fun i ↦ (c i).val) (fun i ↦ (nerveMap_functorOfDiagram _).symm.trans
      (congrArg nerveMap (hG i))) fun _ ↦ hG₀ _ _
  have hb : base F = B := by
    refine corr.nerveMap_injective ?_
    rw [nerveMap_functorOfDiagram]
    exact hF
  let y := (corr.objEquiv (tuple.isGeometricSetup_edges hE)).symm
    (F.app _ (ComposableArrows.mk₀ (interval 0 0 le_rfl)))
  have hyF : y.val = F := (shape_zero_hom_eq_const F).symm
  have hy : (proj C E).app _ y = k.vertex := by
    refine ComposableArrows.ext₀ ?_
    refine congrArg (fun F : Index.{u} ⦋0⦌ ⥤ FinPointed.{u}ᵒᵖ ↦
      (F.obj (interval 0 0 le_rfl)).unop) ((congrArg base hyF).trans hb)
  refine ⟨y, inertProjectionLifts hE hy, funext fun i ↦ Subtype.ext ?_⟩
  have key (s : shape.{u}.obj ⦋0⦌ ⟶ tuple C) (hs : s = F) (hB' : IsLocal (base s))
      (ha : IsLastElement (base s) (i + 1)) : lastEntry hB' (isLast_id ⦋0⦌) ha = (c i).val := by
    subst hs
    exact (entry_base_congr hb _ hF (congrArg (fun B ↦ lastElement B (i + 1)) hb) _ _).trans (hFG i)
  exact key y.val hyF (isLocal_base y) (isEntryAt_of_app_eq hy i)

/-- The Segal maps of `Corr(C, E)^⊗ ⟶ N(Fin_*)` are weak homotopy equivalences. -/
theorem hasSegalEquivalences_proj (hE : IsGeometricSetup C E) :
    haveI := innerFibration_proj hE
    HasSegalEquivalences (proj C E) :=
  haveI := innerFibration_proj hE
  .of_exists _ fun _ _ hy ↦
    ⟨inertProjectionLifts hE hy, fun _ e ↦ isWeakHomotopyEquivalence_segalMap hE hy e⟩

/-- **Correspondences form an `∞`-operad**: for a geometric setup `(C, E)`, the projection
`Corr(C, E)^⊗ ⟶ N(Fin_*)` is an `∞`-operad (Heyer–Mann, Proposition 2.3.3). -/
theorem infinityOperad (hE : IsGeometricSetup C E) : InfinityOperad (proj C E) :=
  haveI := innerFibration_proj hE
  haveI := hasInertCoCartesianLifts_proj hE
  haveI := hasSegalEquivalences_proj hE
  .of_hasSegalEquivalences _ (exists_inertProjectionLifts hE)

end SSet.corrOperad
