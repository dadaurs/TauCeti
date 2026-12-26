/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Projective.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyProper

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.ClosedImmersion
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.LineBundle
import TauCeti.AlgebraicGeometry.Scheme.ToSpecZMod
import TauCeti.Algebra.Order.BigOperators.Majorization.SumMin
import TauCeti.RingTheory.Perfect.PointModule.PullbackEquivalence

/-!
# Compatibility and uniqueness of the schemes representing the Witt vector Schubert varieties

Let `p` be a prime and `μ : Fin n → ℕ`. By
`TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`, the Witt vector
Schubert variety `Gr_{≤μ}` is represented by the perfection of a projective scheme over `𝔽_p`, and
the determinant line on `Gr_{≤μ}` corresponds to an ample line bundle. This file proves what is
needed to use this theorem for an arbitrary perfect scheme `Y` which represents `Gr_{≤μ}`, with an
arbitrary line bundle `L` on `Y` which corresponds to the determinant line, and for varying `μ`.

* The pair `(Y, L)` is unique up to isomorphism (`TauCeti.AffineGrassmannian.exists_iso_schubert`).
  In particular `L` is ample (`TauCeti.AffineGrassmannian.isAmple_of_iso_schubert`), and `Y` is
  perfectly proper over `𝔽_p`, which includes that it is perfectly finitely presented
  (`TauCeti.AffineGrassmannian.perfectlyProper_of_iso_schubert`).
* If `ν ≤ μ` in the dominance order, the inclusion `Gr_{≤ν} ⊆ Gr_{≤μ}` is given by a closed
  immersion of the representing schemes, along which the line bundle for `μ` restricts to the line
  bundle for `ν` (`TauCeti.AffineGrassmannian.exists_isClosedImmersion_schubert`).

## Comparison with the paper

* Theorem 8.3 says that `Gr_{≤μ}` is representable by a proper perfectly finitely presented
  `𝔽_p`-scheme, with a natural ample line bundle. This is
  `TauCeti.AffineGrassmannian.exists_perfectlyProper_iso_schubert`. The last sentence of Theorem
  8.3, that this scheme is the perfection of a projective scheme, is
  `TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`. Both contain
  Theorem 8.2, due to Zhu, according to which `Gr_{≤μ}` is the perfection of a proper algebraic
  space.
* The closed immersions `Gr_{≤ν} ⊆ Gr_{≤μ}` are in the text after Definition 8.1, and the
  restriction of the line bundles is the second part of Theorem 8.8. Here it is an equality of
  isomorphism classes of line bundles.

## Main definitions

* `TauCeti.AffineGrassmannian.perfectSchubertMap p h`: the inclusion of `Gr_{≤ν}` in `Gr_{≤μ}`, for
  `ν` majorized by `μ`.

## Main results

* `TauCeti.AffineGrassmannian.exists_isClosedImmersion_schubert`: compatibility in `μ`.
* `TauCeti.AffineGrassmannian.exists_iso_schubert`: uniqueness.
* `TauCeti.AffineGrassmannian.exists_perfectlyProper_iso_schubert`: Theorem 8.3 of Bhatt and
  Scholze in terms of perfectly proper schemes.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 8.1 and Theorems 8.2, 8.3 and 8.8.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AffineGrassmannian

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {μ ν : Fin n → ℕ}

/-! ### The inclusions of the Schubert varieties -/

/-- For `ν` majorized by `μ`, that is `ν ≤ μ` in the dominance order, the inclusion of the Schubert
bound `Gr_{≤ν}` in `Gr_{≤μ}`. -/
noncomputable def perfectSchubertMap (p : ℕ) [Fact p.Prime] (h : Majorizes ν μ) :
    perfectSchubertFunctor.{u} p n ν ⟶ perfectSchubertFunctor p n μ :=
  Functor.whiskerLeft _ <| Subfunctor.homOfLe <|
    schubertWittLatticeSubfunctor_mono h.sum (majorizes_iff_sum_eq_and_forall_sum_min_le.mp h).2

/-- `TauCeti.AffineGrassmannian.perfectSchubertMap` does not change the lattice. -/
@[simp]
theorem coe_perfectSchubertMap_app (h : Majorizes ν μ) {A : PerfAlg.{u} p}
    (Λ : (perfectSchubertFunctor p n ν).obj A) :
    dsimp% ((perfectSchubertMap p h).app A Λ).val = Λ.val :=
  (rfl)

/-- The inclusions of `Gr_{≤ν}` and `Gr_{≤μ}` in the effective lattices are compatible. -/
@[reassoc (attr := simp)]
theorem perfectSchubertMap_comp_perfectSchubertι (h : Majorizes ν μ) :
    perfectSchubertMap.{u} p h ≫ perfectSchubertι p μ = perfectSchubertι p ν := by
  ext A Λ
  exact Subtype.ext <| (coe_perfectSchubertι_app μ _).trans <|
    (coe_perfectSchubertMap_app h Λ).trans (coe_perfectSchubertι_app ν Λ).symm

/-- A point of `Gr_{≤μ}` lies in `Gr_{≤ν}` on a closed subset of the base. -/
private theorem exists_ideal_map_mem_range_perfectSchubertMap_iff (h : Majorizes ν μ)
    (A : PerfAlg.{u} p) (Λ : (perfectSchubertFunctor p n μ).obj A) :
    ∃ I : Ideal A.obj, ∀ {B : PerfAlg.{u} p} (f : A ⟶ B),
      (perfectSchubertFunctor p n μ).map f Λ ∈ Set.range ((perfectSchubertMap p h).app B) ↔
        I ≤ RingHom.ker f.hom.hom := by
  let J := ObjectProperty.ιOfLE (isPerfectFpAlgebra_le_isReducedFpAlgebra.{u} (p := p))
  obtain ⟨I, hI⟩ := exists_ideal_map_mem_schubertWittLatticeSubfunctor_iff ν (A := J.obj A) Λ.val
  refine ⟨I, fun {B} f ↦ Iff.trans ?_ (@hI (J.obj B) B.perfectRing (J.map f))⟩
  refine ⟨fun ⟨Λ', h'⟩ ↦ ?_, fun h' ↦ ⟨⟨_, h'⟩, rfl⟩⟩
  exact Set.mem_of_eq_of_mem (congrArg Subtype.val h').symm Λ'.property

/-! ### Representing schemes in general -/

/-- An isomorphism of the functors of points of perfect schemes is given by an isomorphism of
schemes. -/
private theorem exists_iso_perfectPointsMap_hom_eq {Y Z : Scheme.{u}} [Y.IsPerfect p]
    [Z.IsPerfect p] (θ : perfectPoints p Y ≅ perfectPoints p Z) :
    ∃ g : Y ≅ Z, perfectPointsMap p g.hom = θ.hom := by
  obtain ⟨g, hg⟩ := bijective_perfectPointsMap.2 θ.hom
  have : IsIso g := (isIso_perfectPointsMap_iff p).mp (hg ▸ inferInstance)
  exact ⟨asIso g, hg⟩

/-- Let `Y` and `Z` represent functors `F` and `G`, and let the line bundles `L` on `Y` and `M` on
`Z` correspond to the pullbacks of a module `D` along `α : F ⟶ H` and `β : G ⟶ H`. If `i : Y ⟶ Z`
corresponds to a map `F ⟶ G` over `H`, then the pullback of `M` along `i` is `L`. -/
private theorem pullback_mk_eq_of_comp_eq {F G H : PerfAlg.{u} p ⥤ Type u} {Y Z : Scheme.{u}}
    [Y.IsPerfect p] {e : F ≅ perfectPoints p Y} {e' : G ≅ perfectPoints p Z} {i : Y ⟶ Z}
    {η : F ⟶ G} (hi : η ≫ e'.hom = e.hom ≫ perfectPointsMap p i) {α : F ⟶ H} {β : G ⟶ H}
    (hη : η ≫ β = α) {D : PointModule H} {L : InvertibleSheaf Y} {M : InvertibleSheaf Z}
    (hL : Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p Y).obj L.obj) ≅
      (PointModule.pullback α).obj D))
    (hM : Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p Z).obj M.obj) ≅
      (PointModule.pullback β).obj D)) :
    LineBundleClass.pullback i (.mk M) = .mk L := by
  have hcomp : perfectPointsMap p i ≫ e'.inv ≫ β = e.inv ≫ α := by
    rw [← hη, Iso.eq_inv_comp, ← reassoc_of% hi, e'.hom_inv_id_assoc]
  -- Both line bundles have the module of points given by the pullback of `D`.
  obtain ⟨a⟩ := PointModule.nonempty_iso_pullback_inv e hL
  obtain ⟨b⟩ := PointModule.nonempty_iso_pullback_inv e' hM
  obtain ⟨c⟩ := nonempty_pointModuleFunctor_pullback_iso
    ⟨b ≪≫ ((PointModule.pullbackComp e'.inv β).app D).symm⟩ i
  rw [hcomp] at c
  rw [LineBundleClass.pullback_mk]
  exact nonempty_pointModuleFunctor_iso_iff.mp
    ⟨c ≪≫ (PointModule.pullbackComp e.inv α).app D ≪≫ a.symm⟩

/-! ### The schemes representing the Schubert varieties -/

section Representing

variable {Y Z : Scheme.{u}} [Y.IsPerfect p] [Z.IsPerfect p] {L : InvertibleSheaf Y}
  {M : InvertibleSheaf Z}

/-- **The representing schemes and their line bundles are compatible in `μ`** (Bhatt and Scholze,
Definition 8.1 and Theorem 8.8). Let `ν` be majorized by `μ`, and let `Y` and `Z` be perfect schemes
which represent `Gr_{≤ν}` and `Gr_{≤μ}`, with line bundles `L` and `M` which correspond to the
determinant line. Then the inclusion of `Gr_{≤ν}` in `Gr_{≤μ}` is given by a closed immersion
`i : Y ⟶ Z`, and `L` is the pullback of `M`.

The hypotheses hold for the schemes and line bundles of
`TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`. By
`TauCeti.bijective_perfectPointsMap`, the morphism `i` is the only one which induces the
inclusion. -/
theorem exists_isClosedImmersion_schubert (h : Majorizes ν μ)
    (e : perfectSchubertFunctor p n ν ≅ perfectPoints p Y)
    (e' : perfectSchubertFunctor p n μ ≅ perfectPoints p Z)
    (hL : Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p Y).obj L.obj) ≅
      (PointModule.pullback (perfectSchubertι p ν)).obj (wittDetLine p n)))
    (hM : Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p Z).obj M.obj) ≅
      (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n))) :
    ∃ i : Y ⟶ Z, IsClosedImmersion i ∧
      perfectSchubertMap p h ≫ e'.hom = e.hom ≫ perfectPointsMap p i ∧
      LineBundleClass.pullback i (.mk M) = .mk L := by
  obtain ⟨i, hi, hi'⟩ := exists_isClosedImmersion_of_perfectPoints_iso e e'
    (perfectSchubertMap p h) (fun _ _ _ h' ↦ Subtype.ext (congrArg (fun Λ ↦ Λ.val) h'))
    (exists_ideal_map_mem_range_perfectSchubertMap_iff h)
  exact ⟨i, hi, hi',
    pullback_mk_eq_of_comp_eq hi' (perfectSchubertMap_comp_perfectSchubertι h) hL hM⟩

/-- **Uniqueness of the representing scheme and its line bundle.** Let `Y` and `Z` be perfect
schemes which represent `Gr_{≤μ}`, with line bundles `L` and `M` which correspond to the determinant
line. Then there is an isomorphism `Y ≅ Z` compatible with the identifications with `Gr_{≤μ}`, and
`L` is the pullback of `M`. By `TauCeti.bijective_perfectPointsMap`, the compatibility with the
identifications determines the isomorphism. -/
theorem exists_iso_schubert
    (e : perfectSchubertFunctor p n μ ≅ perfectPoints p Y)
    (e' : perfectSchubertFunctor p n μ ≅ perfectPoints p Z)
    (hL : Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p Y).obj L.obj) ≅
      (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n)))
    (hM : Nonempty ((PointModule.pullback e'.hom).obj ((pointModuleFunctor p Z).obj M.obj) ≅
      (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n))) :
    ∃ g : Y ≅ Z, e'.hom = e.hom ≫ perfectPointsMap p g.hom ∧
      LineBundleClass.pullback g.hom (.mk M) = .mk L := by
  obtain ⟨g, hg⟩ := exists_iso_perfectPointsMap_hom_eq (e.symm ≪≫ e')
  have hg' : e'.hom = e.hom ≫ perfectPointsMap p g.hom := by
    rw [hg, Iso.trans_hom, Iso.symm_hom, e.hom_inv_id_assoc]
  exact ⟨g, hg', pullback_mk_eq_of_comp_eq ((Category.id_comp _).trans hg')
    (Category.id_comp _) hL hM⟩

/-- **The determinant line is ample** on every perfect scheme which represents `Gr_{≤μ}`. -/
theorem isAmple_of_iso_schubert (e : perfectSchubertFunctor p n μ ≅ perfectPoints p Y)
    (hL : Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p Y).obj L.obj) ≅
      (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n))) :
    (LineBundleClass.mk L).IsAmple := by
  obtain ⟨X, _, _, hX, e', M, hM, hdet⟩ := exists_isProjectiveOver_perfection_iso_schubert.{u} p μ
  obtain ⟨g, -, hg⟩ := exists_iso_schubert e e' hL hdet
  exact hg ▸ hM.pullback g.hom

/-- **Every perfect scheme which represents `Gr_{≤μ}` is perfectly proper over `𝔽_p`**, in
particular perfectly finitely presented. -/
theorem perfectlyProper_of_iso_schubert (e : perfectSchubertFunctor p n μ ≅ perfectPoints p Y)
    (f : Y ⟶ Spec (.of (Fp.{u} p))) : PerfectlyProper p f := by
  obtain ⟨X, _, _, hX, e', -⟩ := exists_isProjectiveOver_perfection_iso_schubert.{u} p μ
  obtain ⟨g, -⟩ := exists_iso_perfectPointsMap_hom_eq (e.symm ≪≫ e')
  -- All morphisms to `Spec 𝔽_p` are equal, so `f` is the structure morphism of `X` up to a
  -- universal homeomorphism.
  rw [Subsingleton.elim f ((g.hom ≫ X.fromPerfection p hX) ≫ (X ↘ Spec (.of (Fp.{u} p))))]
  exact (PerfectlyProper.comp_iff_isProper Scheme.IsPerfect.natCast_eq_zero _ _).mpr inferInstance

end Representing

/-- **Theorem 8.3 of Bhatt and Scholze.** The Witt vector Schubert variety `Gr_{≤μ}` is represented
by a perfect scheme `Y` which is perfectly proper over `𝔽_p`, that is, perfectly finitely presented,
separated and universally closed. The determinant line of `W(A)ⁿ ⧸ Λ`, for `Λ ∈ Gr_{≤μ}(A)`,
corresponds to an ample line bundle `L` on `Y`. That `Y` is the perfection of a projective scheme is
`TauCeti.AffineGrassmannian.exists_isProjectiveOver_perfection_iso_schubert`. -/
theorem exists_perfectlyProper_iso_schubert (p : ℕ) [Fact p.Prime] {n : ℕ} (μ : Fin n → ℕ) :
    ∃ (Y : Scheme.{u}) (_ : Y.IsPerfect p) (f : Y ⟶ Spec (.of (Fp.{u} p)))
      (e : perfectSchubertFunctor.{u} p n μ ≅ perfectPoints p Y) (L : InvertibleSheaf Y),
      PerfectlyProper p f ∧ (LineBundleClass.mk L).IsAmple ∧
        Nonempty ((PointModule.pullback e.hom).obj ((pointModuleFunctor p Y).obj L.obj) ≅
          (PointModule.pullback (perfectSchubertι p μ)).obj (wittDetLine p n)) := by
  obtain ⟨X, _, _, hX, e, L, hL, hdet⟩ := exists_isProjectiveOver_perfection_iso_schubert.{u} p μ
  exact ⟨X.perfection p hX, inferInstance, X.fromPerfection p hX ≫ (X ↘ _), e, L,
    perfectlyProper_of_iso_schubert e _, hL, hdet⟩

end TauCeti.AffineGrassmannian
