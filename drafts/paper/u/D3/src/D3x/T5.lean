/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import D3x.Chain
public import D3x.CanonicalEquiv
public import D3x.Effective
import D3x.Sigma
import D3x.StubR2
import TauCeti.RingTheory.Perfect.PointModule.HomGluing

/-!
# TODO
-/

public section

open CategoryTheory Finset TensorProduct

universe u

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B : PerfAlg.{u} p}

local notation "𝕎" => _root_.WittVector p

/-! ### The disjoint union of the Demazure resolutions -/

/-- The disjoint union of the Demazure resolutions of all types. -/
private noncomputable abbrev resolutions (p : ℕ) [Fact p.Prime] (n : ℕ) : PerfAlg.{u} p ⥤ Type u :=
  PointModule.sigmaFunctor fun μ : Fin n → ℕ ↦ demazureResolution p n μ

/-- The last lattice of a chain, on the disjoint union of the Demazure resolutions. -/
private noncomputable def resolutionsToEffective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    resolutions.{u} p n ⟶ (effectiveWittLatticeSubfunctor p n).toFunctor where
  app A := ↾fun y ↦ (demazureResolutionToEffective y.1).app A y.2
  naturality A B f := by
    ext y
    exact (demazureResolutionToEffective y.1).naturality_apply f y.2

/-- The determinant lines of the chains, on the disjoint union of the Demazure resolutions. -/
private noncomputable def resolutionsLine (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PointModule (resolutions.{u} p n) :=
  PointModule.sigma fun μ ↦ demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)

section Line

variable {Λ : WittLattice n A} {μ ν : Fin n → ℕ} (c : (demazureResolution p n μ).obj A)
  (c' : (demazureResolution p n ν).obj A)

/-- The value of the line at a chain `c` with last lattice `Λ` is the determinant line of the
filtration of `W(A)ⁿ ⧸ Λ` given by `c`. -/
private noncomputable def lineEquiv (h : c.val (univ.sup μ) = Λ) :
    (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A) ≃ₛₗ[A.toQuotientSpan]
      (chainFiltration c h).detLine :=
  let e : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A) ≃ₗ[A.obj]
      (demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)).value c :=
    PointModule.sigmaValueEquiv (fun μ : Fin n → ℕ ↦ demazureDetPow p μ (fun _ ↦ 1) (univ.sup μ)) _
  e.trans (chainDetLineEquiv c h (univ.sup μ))

/-- The canonical isomorphism between the determinant lines of two filtrations of `W(A)ⁿ ⧸ Λ`. -/
private noncomputable abbrev canonical {κ κ' : Type*} [Fintype κ] [Fintype κ'] {μ : κ → ℕ}
    {ν : κ' → ℕ} (F : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration μ
      (RelQuotient (standard _ _ _) Λ))
    (G : (Ideal.span {(p : 𝕎 A.obj)}).DemazureFiltration ν (RelQuotient (standard _ _ _) Λ)) :
    F.detLine ≃ₗ[𝕎 A.obj ⧸ Ideal.span {(p : 𝕎 A.obj)}] G.detLine :=
  canonicalDetLineEquiv A.natCast_eq_zero rfl F G

/-- The comparison of the values of the line at two chains with the same last lattice. -/
private noncomputable def comparison (h : c.val (univ.sup μ) = c'.val (univ.sup ν)) :
    (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A) ≃ₗ[A.obj]
      (resolutionsLine p n).value (⟨ν, c'⟩ : (resolutions p n).obj A) :=
  ((lineEquiv c h).trans (canonical _ _)).trans (lineEquiv c' rfl).symm

private theorem lineEquiv_comparison (h : c.val (univ.sup μ) = Λ) (h' : c'.val (univ.sup ν) = Λ)
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    lineEquiv c' h' (comparison c c' (h.trans h'.symm) m) = canonical _ _ (lineEquiv c h m) := by
  subst h'
  exact LinearEquiv.apply_symm_apply _ _

end Line

section BaseChange

variable (f : A ⟶ B) {Λ : WittLattice n A} {Λ' : WittLattice n B} {μ : Fin n → ℕ}
  (c : (demazureResolution p n μ).obj A) (h : c.val (univ.sup μ) = Λ)
  (h' : ((demazureResolution p n μ).map f c).val (univ.sup μ) = Λ')
  [Algebra (_root_.WittVector p A.obj) (_root_.WittVector p B.obj)]
  {e : _root_.WittVector p B.obj ⊗[_root_.WittVector p A.obj] RelQuotient (standard _ _ _) Λ
    ≃ₗ[_root_.WittVector p B.obj] RelQuotient (standard _ _ _) Λ'}
  (he : IsRelQuotientBaseChange (_root_.WittVector.map f.hom.hom) e)
  (halg : algebraMap (_root_.WittVector p A.obj) (_root_.WittVector p B.obj) =
    _root_.WittVector.map f.hom.hom)
  [Algebra (_root_.WittVector p A.obj ⧸ Ideal.span {(p : _root_.WittVector p A.obj)})
    (_root_.WittVector p B.obj ⧸ Ideal.span {(p : _root_.WittVector p B.obj)})]
  [IsScalarTower (_root_.WittVector p A.obj)
    (_root_.WittVector p A.obj ⧸ Ideal.span {(p : _root_.WittVector p A.obj)})
    (_root_.WittVector p B.obj ⧸ Ideal.span {(p : _root_.WittVector p B.obj)})]

include halg in
/-- The transition maps of the line are the base changes of determinant lines. -/
private theorem lineEquiv_restrict
    (m : (resolutionsLine p n).value (⟨μ, c⟩ : (resolutions p n).obj A)) :
    lineEquiv ((demazureResolution p n μ).map f c) h' ((resolutionsLine p n).restrict f rfl m) =
      Ideal.Filtration.detLineBaseChangeEquiv e
        (fun i _ ↦ map_baseChange_chainFiltration_N f rfl h h' he i)
        (fun i _ ↦ (chainFiltration c h).lTensor_subtype_N_injective
          lTensor_subtype_span_p_injective_of_isReduced i) (1 ⊗ₜ lineEquiv c h m) :=
  (congrArg (chainDetLineEquiv _ h' _) (PointModule.sigmaValueEquiv_restrict _ f _ m)).trans
    (chainDetLineEquiv_restrict f rfl h h' he halg _ _)

end BaseChange

end TauCeti.AffineGrassmannian
