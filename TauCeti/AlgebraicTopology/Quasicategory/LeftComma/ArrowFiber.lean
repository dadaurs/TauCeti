/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ArrowFiber
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.TerminalComparison
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Detection
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.Quasicategory.Slice

/-!
# Two models of comma categories

Let `f : A ⟶ X` be a functor to a quasicategory and let `x` be an object of `X`. The comma category
of pairs of an object `a` of `A` and an arrow `f a ⟶ x` has two models. The first one,
`SSet.leftComma f x`, is defined with joins: a map `Z ⟶ leftComma f x` is a map `Z ⟶ A` with a
cocone `Z ⋆ Δ[0] ⟶ X`. In the second one a map from `Z` is a map `Z ⟶ A` with a homotopy
`Z ⊗ Δ[1] ⟶ X` which ends at the constant map at `x`. A cocone defines a homotopy
(`SSet.coconeArrow`), and we show that the resulting map from the first model to the second one
preserves terminal objects (`SSet.leftComma.isTerminalVertex_of_coconeArrow`).

Both models are right fibrations over `A`, pulled back from `X`. Over `X` the map of the two models
preserves the terminal object given by the identity of `x`, so it is an equivalence on the fibres.

## Main definitions

* `SSet.coconeArrow c`: the family of arrows `Z ⟶ Fun(Δ[1], X)` of a cocone `c`.

## Main results

* `SSet.join.whiskerRight_cylinderToCocone`: the map from the cylinder to the cocone is natural.
* `SSet.leftComma.isTerminalVertex_of_coconeArrow`: the comparison of the two models preserves
  terminal objects.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.1.5.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

namespace SSet

variable {A X Z W : SSet.{u}}

/-- The map from the cylinder to the cocone lies over `Δ[1]`. -/
@[reassoc]
lemma join.cylinderToCocone_π (Z : SSet.{u}) :
    join.cylinderToCocone Z ≫ join.π _ _ = snd Z Δ[1] := by
  have h₀ : ι₀ ≫ join.cylinderToCocone Z ≫ join.π _ _ = ι₀ ≫ snd Z Δ[1] := by simp
  have h₁ : ι₁ ≫ join.cylinderToCocone Z ≫ join.π _ _ = ι₁ ≫ snd Z Δ[1] := by simp
  have key (z : Z _⦋0⦌) (s : (Δ[1] : SSet.{u}) _⦋0⦌) :
      (join.cylinderToCocone Z ≫ join.π _ _).app _ ((z, s) : (Z ⊗ Δ[1]) _⦋0⦌) = s := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    fin_cases i
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) z
  ext n ⟨z, s⟩
  induction n using Opposite.rec with | op n
  induction n using SimplexCategory.rec with | _ n
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have h₂ := key (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op z)
    ((Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s)
  have h₃ := (join.cylinderToCocone Z ≫ join.π _ _).naturality_apply
    (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op ((z, s) : (Z ⊗ Δ[1]).obj (op ⦋n⦌))
  exact congrArg (fun r : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ r 0) (h₃.symm.trans h₂)

/-- Maps from a cylinder to a join over `Δ[1]` agree when they agree at both ends. -/
private lemma cylinder_hom_ext {K L : SSet.{u}} {F G : Z ⊗ Δ[1] ⟶ join K L}
    (hF : F ≫ join.π _ _ = snd _ _) (h₀ : ι₀ ≫ F = ι₀ ≫ G) (h₁ : ι₁ ≫ F = ι₁ ≫ G) : F = G := by
  have hι (e : Fin 2) : (joinFiber (F ≫ join.π _ _) e).ι ≫ snd _ _ =
      const (stdSimplex.const 1 e _) :=
    (congrArg (_ ≫ ·) hF.symm).trans (joinFiber_ι_comp _ _)
  refine join.hom_ext_joinFiber (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have h : (joinFiber (F ≫ join.π _ _) 0).ι =
        ((joinFiber (F ≫ join.π _ _) 0).ι ≫ fst _ _) ≫ ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) ((hι 0).trans (by simp))
    rw [h, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₀]
  · have h : (joinFiber (F ≫ join.π _ _) 1).ι =
        ((joinFiber (F ≫ join.π _ _) 1).ι ≫ fst _ _) ≫ ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) ((hι 1).trans (by simp))
    rw [h, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₁]

/-- The map from the cylinder to the cocone is natural. -/
@[reassoc]
lemma join.whiskerRight_cylinderToCocone (f : Z ⟶ W) :
    f ▷ Δ[1] ≫ cylinderToCocone W = cylinderToCocone Z ≫ map f (𝟙 _) := by
  refine cylinder_hom_ext (by rw [Category.assoc, join.cylinderToCocone_π, whiskerRight_snd]) ?_ ?_
  · rw [ι₀_comp_assoc, ι₀_cylinderToCocone, ι₀_cylinderToCocone_assoc, inl_map]
  · rw [ι₁_comp_assoc, ι₁_cylinderToCocone, ι₁_cylinderToCocone_assoc, inr_map, Category.id_comp,
      ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (f ≫ _) (stdSimplex.isTerminalObj₀.from Z)]

/-- The family of arrows which a cocone defines: at an object `z` it is the leg of the cocone. -/
noncomputable def coconeArrow (c : join Z Δ[0] ⟶ X) : Z ⟶ (ihom Δ[1]).obj X :=
  curry ((β_ _ _).hom ≫ join.cylinderToCocone Z ≫ c)

/-- The family of arrows of a cocone is natural in the source. -/
lemma comp_coconeArrow (g : W ⟶ Z) (c : join Z Δ[0] ⟶ X) :
    g ≫ coconeArrow c = coconeArrow (join.map g (𝟙 _) ≫ c) := by
  rw [coconeArrow, coconeArrow, ← curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc, join.whiskerRight_cylinderToCocone_assoc]

/-- The family of arrows of a cocone is natural in the target. -/
lemma coconeArrow_comp {Y : SSet.{u}} (c : join Z Δ[0] ⟶ X) (f : X ⟶ Y) :
    coconeArrow c ≫ (ihom Δ[1]).map f = coconeArrow (c ≫ f) := by
  rw [coconeArrow, coconeArrow, ← curry_natural_right]
  simp only [Category.assoc]

/-- The arrows of a cocone start at the diagram. -/
@[reassoc]
lemma coconeArrow_evalAt_zero (c : join Z Δ[0] ⟶ X) :
    coconeArrow c ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X = join.inl _ _ ≫ c := by
  rw [coconeArrow, curry_evalAt, lift_braiding_hom_assoc, ← join.ι₀_cylinderToCocone_assoc]
  rfl

/-- The arrows of a cocone end at its vertex. -/
@[reassoc]
lemma coconeArrow_evalAt_one (c : join Z Δ[0] ⟶ X) :
    coconeArrow c ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) X =
      stdSimplex.isTerminalObj₀.from Z ≫ join.inr _ _ ≫ c := by
  rw [coconeArrow, curry_evalAt, lift_braiding_hom_assoc, ← join.ι₁_cylinderToCocone_assoc]
  rfl

/-- The arrows of a constant cocone are constant. -/
lemma coconeArrow_const (y : X _⦋0⦌) :
    coconeArrow (const y : join Z Δ[0] ⟶ X) = const ((ihomObj₀Equiv _ _).symm (const y)) := by
  rw [coconeArrow, const_ihomObj₀Equiv_symm]
  simp only [comp_const]

/-- The family of arrows of a cocone sends an object to the leg of the cocone. -/
lemma coconeArrow_app_of_comp_eq (c : join Z Δ[0] ⟶ X) (z : Z _⦋0⦌) {a b : X _⦋0⦌}
    (e : Edge a b) (h : join.map (yonedaEquiv.symm z) (𝟙 _) ≫ c =
      (join.stdSimplexIso 0 0).hom ≫ yonedaEquiv.symm e.edge) :
    (coconeArrow c).app _ z = (ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge) := by
  have h₁ : yonedaEquiv.symm z ≫ coconeArrow c =
      const ((ihomObj₀Equiv _ _).symm (yonedaEquiv.symm e.edge)) := by
    refine (comp_coconeArrow _ _).trans ?_
    rw [h, coconeArrow, const_ihomObj₀Equiv_symm,
      join.stdSimplexIso_zero_zero_hom, join.cylinderToCocone_π_assoc]
    simp
  have h₂ := congrArg yonedaEquiv h₁
  rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_const] at h₂

/-- The slice over an object has a terminal object with constant cocone. -/
private lemma exists_isTerminalVertex_slice [X.Quasicategory] (y : X _⦋0⦌) (p : Δ[0] ⟶ X)
    (hp : p = yonedaEquiv.symm y) :
    ∃ v : (slice p) _⦋0⦌, (slice p).IsTerminalVertex v ∧ (slice.objEquiv v).val = const y := by
  subst hp
  refine ⟨(sliceModelIso y).inv.app _ (sliceModelVertex y),
    (isTerminalVertex_iff_of_iso (sliceModelIso y).symm _).2 (isTerminalVertex_sliceModelVertex y),
    ?_⟩
  refine (sliceModelIso_inv_app_val _ _).trans ?_
  have h : yonedaEquiv.symm
      (X.map (SimplexCategory.const (SimplexCategory.joinVertex.obj ⦋0⦌) ⦋0⦌ 0).op y) =
        (const y : _ ⟶ X) := by
    rw [yonedaEquiv_symm_map, yonedaEquiv_symm_zero, comp_const]
  rw [sliceModelVertex_val, h, comp_const]

namespace leftComma

variable {f : A ⟶ X} {x : X _⦋0⦌} {P C : SSet.{u}} {a : P ⟶ (ihom Δ[1]).obj X} {t : P ⟶ Δ[0]}
  {p : C ⟶ A} {w : C ⟶ P}

/-- **The two models of a comma category have the same terminal objects.** Let `P` be
the category of arrows of `X` with target `x`, and let `C` be the pullback of `P` along `f : A ⟶ X`.
The map `leftComma f x ⟶ C` which sends a cocone to its family of arrows sends terminal objects to
terminal objects. -/
theorem isTerminalVertex_of_coconeArrow [X.Quasicategory]
    (h : IsPullback a t (evalAt (stdSimplex.obj₀Equiv.symm 1) X) (const x))
    (h' : IsPullback w p (a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X) f)
    (g : leftComma f x ⟶ C) (hg : g ≫ p = π f x) (hg' : g ≫ w ≫ a = coconeArrow (coconeMap f x))
    {z : (leftComma f x) _⦋0⦌} (hz : (leftComma f x).IsTerminalVertex z) :
    C.IsTerminalVertex (g.app _ z) := by
  have := rightFibration_comp_evalAt_zero h
  have : RightFibration p := .of_isPullback h'
  have : RightFibration (π f x) := .of_isPullback (isPullback f x).flip
  let c : join (slice (const x : Δ[0] ⟶ X)) Δ[0] ⟶ X := (slice.homEquiv (𝟙 _)).val
  have hc : join.inr _ _ ≫ c = const x := (slice.homEquiv (𝟙 _)).property
  let m : slice (const x : Δ[0] ⟶ X) ⟶ P := h.lift (coconeArrow c)
    (stdSimplex.isTerminalObj₀.from _) (by rw [coconeArrow_evalAt_one, hc])
  have hm : m ≫ a = coconeArrow c := h.lift_fst _ _ _
  have hmπ : m ≫ a ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) X = slice.π _ := by
    rw [reassoc_of% hm, coconeArrow_evalAt_zero, ← slice.comp_π, Category.id_comp]
  obtain ⟨v, hv, hv'⟩ := exists_isTerminalVertex_slice x (const x) (by rw [yonedaEquiv_symm_zero])
  have hmv : P.IsTerminalVertex (m.app _ v) := by
    refine isTerminalVertex_of_isPullback_evalAt_one h ?_
    have h₁ : yonedaEquiv.symm v ≫ m ≫ a = const ((ihomObj₀Equiv _ _).symm (const x)) := by
      rw [hm, comp_coconeArrow, ← coconeArrow_const, ← hv']
      congr 1
      rw [← slice.homEquiv_comp_coe, Category.comp_id, slice.objEquiv_apply]
    have h₂ := congrArg yonedaEquiv h₁
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h₂
    refine h₂.trans ?_
    rw [yonedaEquiv_const]
  have hs := RightFibration.isWeakHomotopyEquivalence_fiber_map_of_isTerminalVertex hmπ hv hmv
  have hcomm : g ≫ w = toSlice f x ≫ m := by
    refine h.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hg', Category.assoc, hm, comp_coconeArrow]
    congr 1
    rw [← slice.homEquiv_comp_coe, Category.comp_id, homEquiv_toSlice]
  obtain ⟨T, i, r, b, hir, hib, -, hr, -, hb⟩ :=
    RightFibration.exists_trivial_graph_factorization hg fun s ↦
      (fiber.isWeakHomotopyEquivalence_map_iff_of_isPullback m hmπ
        (isPullback f x).flip h' g hg hcomm s).1 (hs _)
  have hrz : r.app _ (i.app _ z) = z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hir (op ⦋0⦌)) z
  have hT : T.IsTerminalVertex (i.app _ z) :=
    (isTerminalVertex_iff_of_rlp_monomorphisms hr _).1 (hrz.symm ▸ hz)
  have := (isTerminalVertex_iff_of_rlp_monomorphisms hb _).2 hT
  rwa [← NatTrans.comp_app_apply, hib] at this

end leftComma

end SSet
