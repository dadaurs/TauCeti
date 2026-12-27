/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Final
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrow
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence.Presentable

/-!
# Right adjoints and categorical equivalences are final

If `G : D ⟶ C` is a right adjoint map of quasicategories, then for every vertex `x` of `C` the
comma quasicategory of `G` under `x` has an initial vertex, the unit of the adjunction. It is
therefore weakly contractible, so `G` is final (`SSet.QCat.isFinal_of_adjunction`). In particular
categorical equivalences are final (`SSet.QCat.IsCategoricalEquivalence.isFinal`), so that
restricting a diagram along a categorical equivalence does not change its colimit.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.1.1.9 and Theorem 4.1.3.1.
-/

public section

universe u

open CategoryTheory Simplicial

namespace SSet.QCat

variable {C D : QCat.{u}}

/-- A right adjoint map of quasicategories is final. -/
theorem isFinal_of_adjunction {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G) :
    IsFinal G.hom := by
  refine (isFinal_iff _).2 fun x ↦ ?_
  obtain ⟨z, hz, -⟩ := adj.exists_isInitialVertex_comma x
  exact hz.isWeaklyContractible

/-- A categorical equivalence of quasicategories is final. -/
theorem IsCategoricalEquivalence.isFinal {f : C ⟶ D} (hf : IsCategoricalEquivalence f) :
    IsFinal f.hom := by
  obtain ⟨_, _, _, ⟨b⟩⟩ := hf.exists_mutual_adjunction
  exact isFinal_of_adjunction b

end SSet.QCat
