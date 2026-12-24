import Mathlib
import TauCeti.RingTheory.RingHom.VCover
import TauCeti.RingTheory.Flat.Amitsur.Complex
import TauCeti.Algebra.Module.ProjectiveLattice
import TauCeti.RingTheory.WittVector.Units

/-!
# v-descent on perfect schemes: suggested signatures

**This file is not the roadmap and is not exhaustive.** The definitive document is `README.md`.
It prototypes the targets that can be stated on existing Mathlib and Tau Ceti carriers:

* the augmented Amitsur sequence of §2.3 for Witt length one, on `TauCeti.Amitsur.complex` and
  `RingHom.IsVCover`;
* the unramified loop groups of `GLₙ` of §3.2, on each ring of characteristic p;
* the pointwise lattice description of §3.3 over a reduced local ring, on
  `TauCeti.ProjectiveLattice`. It is proved here from existing Tau Ceti theorems.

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

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (R : Type u) [CommRing R] [CharP R p]

/-- The ring `W(R)[1/p]` of README §3.2 for `K = W(k)[1/p]`. -/
abbrev WittLocalized : Type u :=
  Localization.Away (p : WittVector p R)

/-- The positive loop group `L⁺GLₙ(R) = GLₙ(W(R))` of README §3.1, unramified case. -/
abbrev positiveLoopGL : Type u :=
  GL (Fin n) (WittVector p R)

/-- The loop group `LGLₙ(R) = GLₙ(W(R)[1/p])` of README §3.2, unramified case. -/
abbrev loopGL : Type u :=
  GL (Fin n) (WittLocalized p R)

/-- The Witt vectors of a local ring of characteristic p form a local ring. A Witt vector is a
unit exactly when its zeroth coordinate is a unit of `R`, by
`WittVector.isUnit_iff_isUnit_coeff_zero`. -/
theorem isLocalRing_wittVector [IsLocalRing R] : IsLocalRing (WittVector p R) :=
  haveI : IsLocalHom (WittVector.constantCoeff : WittVector p R →+* R) :=
    ⟨fun _ h ↦ WittVector.isUnit_iff_isUnit_coeff_zero.mpr h⟩
  RingHom.domain_isLocalRing (WittVector.constantCoeff : WittVector p R →+* R)

/-- For a reduced ring of characteristic p the map `W(R) → W(R)[1/p]` is injective, since p is
a nonzerodivisor of `W(R)` by `WittVector.p_mem_nonZeroDivisors_iff_isReduced`. Reducedness is
necessary. A perfect ring is reduced (`TauCeti.isReduced_of_perfectRing`). -/
theorem injective_algebraMap_wittLocalized [IsReduced R] :
    Function.Injective (algebraMap (WittVector p R) (WittLocalized p R)) :=
  IsLocalization.injective _ <| Submonoid.powers_le.mpr <|
    WittVector.p_mem_nonZeroDivisors_iff_isReduced.mpr inferInstance

instance faithfulSMul_wittLocalized [IsReduced R] :
    FaithfulSMul (WittVector p R) (WittLocalized p R) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (injective_algebraMap_wittLocalized p R)

/-- Lattices in `W(R)[1/p]ⁿ`, the points of `Gr_{GLₙ}` (README §3.3, GeometricSatakeAndFusion
§0.16). -/
abbrev WittLattice : Type u :=
  ProjectiveLattice (WittVector p R) (WittLocalized p R) (Fin n → WittLocalized p R)

/-- README §3.3, pointwise form over a reduced local ring, in particular a perfect local ring:
the loop group acts transitively on lattices. This is
`TauCeti.ProjectiveLattice.exists_GL_smul_standard_eq` for the local ring `W(R)` and its
localization at p. Over a general perfect ring it holds Zariski-locally on `Spec R`, which is
the README statement. -/
theorem exists_loopGL_smul_standard_eq [IsLocalRing R] [IsReduced R] (Λ : WittLattice p n R) :
    ∃ g : loopGL p n R,
      g • ProjectiveLattice.standard (WittVector p R) (WittLocalized p R) (Fin n) = Λ :=
  haveI := isLocalRing_wittVector p R
  ProjectiveLattice.exists_GL_smul_standard_eq (Submonoid.powers (p : WittVector p R)) Λ

end Loop

end TauCetiRoadmap.PerfectSchemeVDescent
