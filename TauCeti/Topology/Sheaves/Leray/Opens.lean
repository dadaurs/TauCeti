/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Coordinates
public import TauCeti.Topology.Sheaves.Leray.Basic

import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Over

/-!
# Vanishing of cohomology on an open subset from the Čech complex of a cover

Let `W` be an open subset of a topological space `X`, let `U` be a family of opens with union `W`,
and let `F` be a sheaf of abelian groups on `X` which has no cohomology in positive degrees on any
nonempty finite intersection of members of `U`. Then the Čech complex of `F` for `U` is exact in
degree `n` if and only if `Hⁿ(W, F) = 0`. Here the Čech complex is formed on `X` and the cohomology
is that of `F` at `W`, so `F` is not restricted to the space `W`. For `n > 0` the condition on the
Čech complex is stated in coordinates, as a condition on families of sections over the intersections
of members of `U`.

Only this criterion for vanishing is given here, not an isomorphism between the homology of the Čech
complex and `Hⁿ(W, F)`. The proof applies Leray's theorem
(`TauCeti.CategoryTheory.homologyCechComplexIsoH`) on the site of opens contained in `W`, in which
`U` covers the terminal object.

## Main results

* `TauCeti.Topology.exactAt_cechComplexFunctor_iff_subsingleton_H'`: the Čech complex of `F` for `U`
  is exact in degree `n` if and only if `Hⁿ(W, F) = 0`.
* `TauCeti.Topology.exact_cechDifferential_iff_subsingleton_H'`: the same in positive degrees, for
  the Čech complex in coordinates.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise III.4.11.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X} {W : Opens X}

/-- Nonempty finite intersections of opens contained in `W` are products among the opens contained
in `W`. -/
private theorem isIso_piComparison_over_forget (hW : ∀ i, U i ≤ W) (m : ℕ) (a : Fin (m + 1) → ι) :
    IsIso (piComparison (Over.forget W) fun j ↦ Over.mk (homOfLE (hW (a j)))) := by
  let l : Over.mk ((Pi.π (fun j ↦ U (a j)) 0) ≫ homOfLE (hW _)) ⟶
      ∏ᶜ fun j ↦ Over.mk (homOfLE (hW (a j))) :=
    Pi.lift fun j ↦ Over.homMk (Pi.π _ j)
  exact ⟨l.left, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- If `F` has no cohomology in positive degrees on the nonempty finite intersections of members of
`U`, then its restriction to the site of the opens contained in `W` satisfies the Leray condition
for `U`. -/
private theorem isLerayCovering_over (hW : ∀ i, U i ≤ W)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U))) :
    IsLerayCovering (fun i ↦ Over.mk (homOfLE (hW i))) (F.over W) := by
  refine (isLerayCovering_iff _ _).2 fun m a k ↦ ?_
  have := isIso_piComparison_over_forget hW m a
  have e : (∏ᶜ fun j ↦ Over.mk (homOfLE (hW (a j)))).left = ∏ᶜ fun j ↦ U (a j) :=
    (asIso (piComparison (Over.forget W) fun j ↦ Over.mk (homOfLE (hW (a j))))).to_eq
  have h := (isLerayCovering_iff _ _).1 (isLerayCovering_of_forall_finset_inf hF) m a k
  rw [← e] at h
  exact ((((Opens.grothendieckTopology X).cohomologyPresheafFunctorOverIso W (k + 1)).app F).app
    (op _)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.1 h

/-- **Vanishing criterion from Leray's theorem, for a cover of an open subset.** Let `U` be a family
of opens with union `W`, and let `F` be a sheaf of abelian groups with no cohomology in positive
degrees on any nonempty finite intersection of members of `U`. Then the Čech complex of `F` for `U`
is exact in degree `n` if and only if `Hⁿ(W, F) = 0`. -/
theorem exactAt_cechComplexFunctor_iff_subsingleton_H'
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (hW : ⨆ i, U i = W)
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U))) (n : ℕ) :
    ((cechComplexFunctor U).obj F.obj).ExactAt n ↔ Subsingleton (F.H' n W) := by
  have hle (i : ι) : U i ≤ W := hW ▸ le_iSup U i
  let V (i : ι) : Over W := Over.mk (homOfLE (hle i))
  have hcov : ((Opens.grothendieckTopology X).over W).CoversTop V :=
    (GrothendieckTopology.coversTop_over_mk_iff _ _).2 fun x hx ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hW ▸ hx)
      exact ⟨U i, homOfLE (hle i), Sieve.ofArrows_mk _ _ i, hi⟩
  -- the restriction of `F` to the opens contained in `W` is the composition with `Over.forget W`
  have h₁ : ((cechComplexFunctor V).obj (F.over W).obj).ExactAt n ↔
      ((cechComplexFunctor U).obj F.obj).ExactAt n :=
    Functor.exactAt_cechComplexFunctor_obj_comp_iff (Over.forget W) V F.obj
      (isIso_piComparison_over_forget hle) n
  have h₂ := (CategoryTheory.homologyCechComplexIsoH V Over.mkIdTerminal hcov (F.over W)
    (isLerayCovering_over hle hF) n).isZero_iff
  have h₃ := (F.cohomologyPresheafObjIsoOverH n W).isZero_iff
  rw [← h₁, HomologicalComplex.exactAt_iff_isZero_homology, h₂, ← h₃,
    AddCommGrpCat.isZero_iff_subsingleton]

/-- **The vanishing criterion in coordinates.** Let `U` be a family of opens with union `W`, and let
`F` be a sheaf of abelian groups with no cohomology in positive degrees on any nonempty finite
intersection of members of `U`. Then `Hⁿ⁺¹(W, F) = 0` if and only if every family of sections of
`F` over the intersections `⨅ k, U (σ k)`, for `σ : Fin (n + 2) → ι`, whose alternating sum of
restrictions vanishes is itself an alternating sum of restrictions. -/
theorem exact_cechDifferential_iff_subsingleton_H'
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (hW : ⨆ i, U i = W)
    (hF : ∀ s : Finset ι, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U))) (n : ℕ) :
    Function.Exact (cechDifferential F.obj U n) (cechDifferential F.obj U (n + 1)) ↔
      Subsingleton (F.H' (n + 1) W) := by
  rw [← exactAt_cechComplexFunctor_iff, exactAt_cechComplexFunctor_iff_subsingleton_H' F hW hF]

end TauCeti.Topology
