/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
import TauCeti.AlgebraicGeometry.Descent.NoetherianInduction
import TauCeti.AlgebraicGeometry.Descent.Perfection.Blowup.Basic
import TauCeti.AlgebraicGeometry.Descent.Perfection.ClosedPair
import TauCeti.AlgebraicGeometry.Descent.Perfection.Prestack

/-!
# Effective descent on the perfection along finite type v-covers of Noetherian rings

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). This file proves that the pseudofunctor
`U ↦ Vect(U^perf)` of finite locally free modules on the perfection has effective descent along
`Spec B ⟶ Spec A` for every Noetherian ring `A` in which `p` vanishes and every v-cover `A ⟶ B`
of finite type: a vector bundle on `(Spec A)^perf` is the same as a vector bundle on
`(Spec B)^perf` with a descent datum
(`AlgebraicGeometry.QCQSCharPScheme.isStackFor_perfection_comp_vectPseudofunctor_of_finiteType`).

This is the case of the v-descent of vector bundles on perfect schemes of Bhatt and Scholze from
which the general one follows by approximation: every v-cover of rings in which `p` vanishes is a
filtered colimit of base changes of v-covers of finite type between finitely generated
`𝔽_p`-algebras, and these are Noetherian. The finiteness conditions are on `A` and `B`, not on
their perfections: `A_perf` need not be Noetherian and `A_perf ⟶ B_perf` need not be of finite
type.

The proof is the Noetherian dévissage
`AlgebraicGeometry.QCQSCharPScheme.isStackFor_singleton_specMap_of_isNoetherianRing_of_finiteType`.
It applies because `U ↦ Vect(U^perf)` is a prestack for the v-topology and has effective descent
for

* finite jointly surjective families of flat morphisms
  (`isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_flat`),
* pairs of closed subschemes `Spec (R ⧸ I)` and `Spec (R ⧸ J)` of `Spec R` with `I * J = 0`
  (`isStackFor_perfection_comp_vectPseudofunctor_quotientMk`),
* the blowup of `Spec R` in an ideal `I`, for `R` Noetherian, together with its centre
  `Spec (R ⧸ I)` (`isStackFor_perfection_comp_vectPseudofunctor_blowupToBase_specMap`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1.
-/

public section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ} [Fact p.Prime]

/-- **Effective descent on the perfection along finite type v-covers of Noetherian rings.** Let
`A` be a Noetherian ring in which the prime `p` vanishes and let `φ : A ⟶ B` be a v-cover of
finite type. Then the pseudofunctor `U ↦ Vect(U^perf)` of finite locally free modules on the
perfection has effective descent along `Spec B ⟶ Spec A`. -/
theorem isStackFor_perfection_comp_vectPseudofunctor_of_finiteType {A B : CommRingCat.{u}}
    [IsNoetherianRing A] (φ : A ⟶ B) (hA : (p : A) = 0) (hB : (p : B) = 0)
    (hφ : φ.hom.IsVCover) (hft : φ.hom.FiniteType) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsStackFor
      (.singleton (specMap φ hA hB)) :=
  isStackFor_singleton_specMap_of_isNoetherianRing_of_finiteType
    (fun _ hf _ hs ↦ isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_flat hf hs)
    (fun _ _ _ _ _ hR hI hJ hIJ ↦
      isStackFor_perfection_comp_vectPseudofunctor_quotientMk hR hI hJ (hIJ.trans_le bot_le))
    (fun R _ _ _ I hR hI _ _ ↦
      isStackFor_perfection_comp_vectPseudofunctor_blowupToBase_specMap R I hR hI)
    φ hA hB hφ hft

end AlgebraicGeometry.QCQSCharPScheme
