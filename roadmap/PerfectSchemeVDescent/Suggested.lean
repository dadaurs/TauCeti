import Mathlib
import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.Flat.Amitsur.Complex
import TauCeti.Algebra.Module.ProjectiveLattice

/-!
# v-descent on perfect schemes: suggested signatures

**This file is not the roadmap and is not exhaustive.** The definitive document is `README.md`.
It prototypes the targets that can be stated on existing Mathlib and Tau Ceti carriers:

* the augmented Amitsur sequence of §2.3 for Witt length one, on `TauCeti.Amitsur.complex` and
  `RingHom.IsVCover`;
* the unramified loop groups of `GLₙ` of §3.2, on each perfect ring;
* the pointwise lattice description of §3.3 over a perfect local ring, on
  `TauCeti.ProjectiveLattice`.

Layers 1 and 2 at the level of schemes, the ramified coefficients of Layer 3, and the
comparisons of Layer 4 use objects that other roadmaps construct (h- and v-sites, Witt schemes,
the bounded Witt Grassmannians and their determinant lines). They are stated in the README only.

Every `sorry` stands for a target. No definition here rests on an admitted proof.
-/

namespace TauCetiRoadmap.PerfectSchemeVDescent

open TauCeti

universe u

section Amitsur

variable (p : ℕ) [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [CharP A p] [PerfectRing A p] [CharP B p] [PerfectRing B p]
  (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] [Module.Projective A M]

-- The characteristic and perfectness instances depend on p. The maps alone do not mention p.
include p

/-- README §2.3, Witt length one. The augmentation is a monomorphism. -/
theorem injective_augmentation_of_isVCover (hv : (algebraMap A B).IsVCover) :
    Function.Injective (TensorProduct.mk A B M 1) := by
  sorry

/-- README §2.3, Witt length one, degree zero. The image of the augmentation equals the
kernel of the difference of the two face maps. Together with injectivity this gives the
equalizer, including for the nonflat normalization of the perfect node. -/
theorem exact_augmentation_of_isVCover (hv : (algebraMap A B).IsVCover) :
    Function.Exact (TensorProduct.mk A B M 1) (Amitsur.differential (R := A) B M 0) := by
  sorry

/-- README §2.3, Witt length one, positive degrees. The Amitsur complex of a v-cover
of perfect rings with finite projective coefficients is exact. Compare
`TauCeti.Amitsur.exactAt_complex_succ`, the faithfully flat case. -/
theorem exactAt_amitsur_succ_of_isVCover (hv : (algebraMap A B).IsVCover) (n : ℕ) :
    (Amitsur.complex (R := A) B M).ExactAt (n + 1) := by
  sorry

end Amitsur

section Loop

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (R : Type u) [CommRing R] [CharP R p] [PerfectRing R p]

/-- The ring `W(R)[1/p]` of README §3.2 for `K = W(k)[1/p]`. -/
abbrev WittLocalized : Type u :=
  Localization.Away (p : WittVector p R)

/-- The positive loop group `L⁺GLₙ(R) = GLₙ(W(R))` of README §3.1, unramified case. -/
abbrev positiveLoopGL : Type u :=
  GL (Fin n) (WittVector p R)

/-- The loop group `LGLₙ(R) = GLₙ(W(R)[1/p])` of README §3.2, unramified case. -/
abbrev loopGL : Type u :=
  GL (Fin n) (WittLocalized p R)

/-- Lattices in `W(R)[1/p]ⁿ`, the points of `Gr_{GLₙ}` (README §3.3, GeometricSatakeAndFusion
§0.16). -/
abbrev WittLattice : Type u :=
  ProjectiveLattice (WittVector p R) (WittLocalized p R) (Fin n → WittLocalized p R)

/-- README §3.3, pointwise form over a perfect local ring: every lattice is a translate of the
standard lattice by a linear automorphism of `W(R)[1/p]ⁿ`. Over a general perfect ring this holds
Zariski-locally on `Spec R`, which is the README statement. -/
theorem exists_smul_standard_eq [IsLocalRing R] [FaithfulSMul (WittVector p R) (WittLocalized p R)]
    (Λ : WittLattice p n R) :
    ∃ g : (Fin n → WittLocalized p R) ≃ₗ[WittLocalized p R] (Fin n → WittLocalized p R),
      g • ProjectiveLattice.standard (WittVector p R) (WittLocalized p R) (Fin n) = Λ := by
  sorry

end Loop

end TauCetiRoadmap.PerfectSchemeVDescent
