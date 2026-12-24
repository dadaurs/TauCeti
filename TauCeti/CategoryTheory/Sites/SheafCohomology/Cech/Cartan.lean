/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech

import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Over.Injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Detection
import TauCeti.CategoryTheory.Sites.SheafCohomology.DisjointSections
import TauCeti.CategoryTheory.Sites.SheafCohomology.LocalVanishing
import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Cartan's criterion on a site

Let `F` be a sheaf of abelian groups on a site and `B` a class of objects. Cartan's criterion says
that the cohomology of `F` vanishes in positive degrees on the objects of `B`, if these objects have
enough coverings whose fibre products belong to `B` and whose Čech complexes with coefficients in
`F` are exact in positive degrees
(`TauCeti.CategoryTheory.subsingleton_H'_succ_of_forall_cech_exactAt`).

In the classical statement every covering sieve `S` of an object `X` of `B` contains such a covering
`f i : T i ⟶ X`. Here it suffices that every `T i` is covered by objects `V k`, with `V k ⟶ X` in
`S`, such that the sections of every abelian sheaf over `T i` are the product of its sections over
the `V k`. This allows one to replace a finite covering `V k ⟶ X` in `S` by the single morphism
`T ⟶ X` from the disjoint union of the `V k`. In general this morphism does not belong to `S`.

The proof is by induction on the degree: a class of `Hⁿ⁺¹(X, F)` vanishes on some covering sieve,
hence on the `T i`, and as the lower cohomology groups of the fibre products vanish, such a class is
detected by the Čech complex
(`TauCeti.CategoryTheory.cohomologyPresheaf_eq_zero_of_cechExactAt_over`).

For the topology of a topological space and a basis of opens, see
`TauCeti.Topology.subsingleton_H'_succ_of_isCechAcyclicOn`.

## References

* The Stacks Project, Lemma 21.10.9 (tag 03F9), for the classical statement.
-/

public section

open CategoryTheory Limits Opposite

universe w v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]

/-- **Detection of cohomology classes by a covering of an object.** Let `f i : u i ⟶ X` be a
covering of an object `X`. Suppose that the cohomology of `F` vanishes in degrees `1, …, n` on the
fibre products of the `u i` over `X`, and that the Čech complex of the covering with coefficients in
`F` is exact in degree `n + 1`. Then a class of `Hⁿ⁺¹(X, F)` which vanishes on every `u i` is zero.

This is `cohomologyPresheaf_eq_zero_of_cechExactAt`, for the localized site over `X`. -/
theorem cohomologyPresheaf_eq_zero_of_cechExactAt_over {X : C} [HasFiniteProducts (Over X)]
    [HasSheafify (J.over X) AddCommGrpCat.{v}] {ι : Type v} {u : ι → C} (f : ∀ i, u i ⟶ X)
    (hf : Sieve.ofArrows u f ∈ J X) (n : ℕ) {F : Sheaf J AddCommGrpCat.{v}}
    (hF : ∀ (m : ℕ) (a : Fin (m + 1) → ι) (k : ℕ), k < n →
      Subsingleton (F.H' (k + 1) (∏ᶜ fun j ↦ Over.mk (f (a j))).left))
    (h : ((cechComplexFunctor fun i ↦ Over.mk (f i)).obj (F.over X).obj).ExactAt (n + 1))
    (x : (F.cohomologyPresheaf (n + 1)).obj (op X))
    (hx : ∀ i, (F.cohomologyPresheaf (n + 1)).map (f i).op x = 0) : x = 0 := by
  have := Over.enoughInjectives_sheaf_over J X
  have := Over.hasExt_sheaf_over.{v} J X
  -- Cohomology on the localized site over `X`, and the compatibility with restriction maps.
  let e (k : ℕ) (V : Over X) : F.H' k V.left ≅ (F.over X).H' k V :=
    ((J.cohomologyPresheafFunctorOverIso X k).app F).app (op V)
  have he {V W : Over X} (g : V ⟶ W) (y : (F.cohomologyPresheaf (n + 1)).obj (op W.left)) :
      ((F.over X).cohomologyPresheaf (n + 1)).map g.op ((e (n + 1) W).hom y) =
        (e (n + 1) V).hom ((F.cohomologyPresheaf (n + 1)).map g.left.op y) :=
    (NatTrans.naturality_apply ((J.cohomologyPresheafFunctorOverIso X (n + 1)).app F).hom
      g.op y).symm
  suffices hy : (e (n + 1) (Over.mk (𝟙 X))).hom x = 0 from
    (e (n + 1) (Over.mk (𝟙 X))).addCommGroupIsoToAddEquiv.injective (hy.trans (map_zero _).symm)
  refine cohomologyPresheaf_eq_zero_of_cechExactAt (fun i ↦ Over.mk (f i)) Over.mkIdTerminal
    ((J.coversTop_over_mk_iff f).2 hf) n (fun m a k hk ↦ ?_) h _ fun i ↦ ?_
  · have := hF m a k hk
    exact (e (k + 1) (∏ᶜ fun j ↦ Over.mk (f (a j)))).addCommGroupIsoToAddEquiv.symm.injective
      |>.subsingleton
  · have hfi : (Over.mkIdTerminal.from (Over.mk (f i))).left = f i := by simp
    refine (he (Over.mkIdTerminal.from (Over.mk (f i))) x).trans ?_
    rw [hfi]
    exact (congrArg _ (hx i)).trans (map_zero _)

/-- **Cartan's criterion on a site.** Let `F` be an abelian sheaf and `B` a class of objects.
Suppose that every covering sieve `S` of every object `X` of `B` admits a covering `f i : T i ⟶ X`
with the following properties:

* for every `i` there are morphisms `g k : V k ⟶ T i` whose composites with `f i` belong to `S`,
  such that the sections over `T i` of every abelian sheaf are the product of its sections over the
  `V k`;
* the fibre products `T (a 0) ×_X ⋯ ×_X T (a m)` belong to `B`;
* the Čech complex of the covering with coefficients in `F` is exact in positive degrees.

Then the cohomology of `F` vanishes in positive degrees on the objects of `B`. -/
theorem subsingleton_H'_succ_of_forall_cech_exactAt [∀ X : C, HasFiniteProducts (Over X)]
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{v}] (B : ObjectProperty C)
    (F : Sheaf J AddCommGrpCat.{v})
    (hcov : ∀ X, B X → ∀ S ∈ J X, ∃ (ι : Type v) (T : ι → C) (f : ∀ i, T i ⟶ X),
      Sieve.ofArrows T f ∈ J X ∧
      (∀ i, ∃ (κ : Type w) (V : κ → C) (g : ∀ k, V k ⟶ T i), (∀ k, S (g k ≫ f i)) ∧
        ∀ G : Sheaf J AddCommGrpCat.{v},
          Nonempty (IsLimit (Fan.mk (G.obj.obj (op (T i))) fun k ↦ G.obj.map (g k).op))) ∧
      (∀ (m : ℕ) (a : Fin (m + 1) → ι), B (∏ᶜ fun j ↦ Over.mk (f (a j))).left) ∧
      ∀ n : ℕ, ((cechComplexFunctor fun i ↦ Over.mk (f i)).obj (F.over X).obj).ExactAt (n + 1))
    (n : ℕ) (X : C) (hX : B X) : Subsingleton (F.H' (n + 1) X) := by
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨ι, T, f, hf, hV, hB, hC⟩ :=
    hcov X hX _ (Sheaf.cohomologyPresheaf_equalizerSieve_zero_mem F n x)
  refine cohomologyPresheaf_eq_zero_of_cechExactAt_over f hf n
    (fun m a k hk ↦ ih k hk _ (hB m a)) (hC n) x fun i ↦ ?_
  obtain ⟨κ, V, g, hg, hG⟩ := hV i
  refine (injectiveResolution F).cohomologyPresheaf_eq_zero_of_isLimit_restrictions n g
    (fun G ↦ (hG G).some) _ fun k ↦ ?_
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  exact (hg k).trans (map_zero _)

end TauCeti.CategoryTheory
