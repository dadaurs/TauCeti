import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Resolution.Graded
/-! The statements of section L2 of Stmts83.lean. -/
noncomputable section
open CategoryTheory Opposite TensorProduct Finset
universe u
namespace TauCeti
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
local notation "𝕎" => WittVector p
namespace AffineGrassmannian
open ProjectiveLattice

example {A : PerfAlg.{u} p} (Λ : WittLattice n A) :
    Λ.toSubmodule →ₛₗ[(WittVector.constantCoeff : 𝕎 A.obj →+* A.obj)]
      (latticeReduction p n).value Λ := latticeReductionMk Λ

example {A B : PerfAlg.{u} p} (f : A ⟶ B) (Λ : WittLattice n A)
    (x : Λ.toSubmodule) :
    (latticeReduction p n).restrict f rfl (latticeReductionMk Λ x) =
      latticeReductionMk (show WittLattice n B from (perfectWittLatticeFunctor p n).map f Λ)
        ⟨(Localization.awayNatCastMap p (WittVector.map f.hom.hom)).compLeft (Fin n) x,
          compLeft_mem_awayNatCastBaseChange _ x.property⟩ := restrict_latticeReductionMk f rfl x

example : (latticeReduction.{u} p n).IsVectorBundle n := isVectorBundle_latticeReduction

example {A : PerfAlg.{u} p} (r : ℕ) (Λ : WittLattice n A) (Λ' : {Λ' // IsModification (p : 𝕎 A.obj) r Λ Λ'})
    (x : Λ.toSubmodule) :
    latticeReductionMk Λ x ∈ (modificationEquiv r Λ Λ').toSubmodule ↔
      (x : Fin n → _) ∈ Λ'.val := latticeReductionMk_mem_modificationEquiv_iff Λ' x

example {A B : PerfAlg.{u} p} (f : A ⟶ B) (r : ℕ)
    (Λ : WittLattice n A) (Λ' : {Λ' // IsModification (p : 𝕎 A.obj) r Λ Λ'}) :
    (modificationEquiv r (show WittLattice n B from (perfectWittLatticeFunctor p n).map f Λ)
        ⟨(perfectWittLatticeFunctor p n).map f Λ'.val,
          Λ'.property.awayNatCastBaseChange _ (map_natCast _ p)⟩).toSubmodule =
      Submodule.span B.obj ((latticeReduction p n).restrict f rfl ''
        ((modificationEquiv r Λ Λ').toSubmodule : Set ((latticeReduction p n).value Λ))) :=
  toSubmodule_modificationEquiv_eq_span f rfl Λ' _ rfl

example (μ : Fin n → ℕ) (i : ℕ) :
    (demazureGraded.{u} p μ i).IsVectorBundle #{j | i < μ j} := isVectorBundle_demazureGraded μ i

example (μ : Fin n → ℕ) (i : ℕ) :
    (PointModule.pullback (demazureResolutionStep.{u} μ i)).obj (latticeReduction p n) ⟶
      demazureGraded p μ i := demazureGradedMk p μ i

example (μ : Fin n → ℕ) (i : ℕ) {A : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj A) :
    Function.Surjective
      ((demazureGradedMk p μ i).app (op (op ((demazureResolution p n μ).elementsMk A c)))) :=
  appAt_demazureGradedMk_surjective i c

/-- The kernel, for elements of the `i`-th lattice; the lattice at `c` of the step is not `c.val i` by definition. -/
example (μ : Fin n → ℕ) (i : ℕ) {A : PerfAlg.{u} p} (c : (demazureResolution p n μ).obj A)
    (x : (show WittLattice n A from (demazureResolutionStep μ i).app A c).toSubmodule) :
      (demazureGradedMk p μ i).app (op (op ((demazureResolution p n μ).elementsMk A c)))
        (latticeReductionMk _ x) = 0 ↔ (x : Fin n → _) ∈ c.val (i + 1) :=
  (Eq.congr_left (appAt_demazureGradedMk_latticeReductionMk i c x)).trans
    (demazureGradedLatticeMk_eq_zero_iff i c _)

example (μ : Fin n → ℕ) (i : ℕ) : demazureGradedDet.{u} p μ i =
  (PresheafOfModulesOfCommRing.exteriorPower #{j | i < μ j}).obj (demazureGraded p μ i) := rfl
end AffineGrassmannian
end TauCeti
