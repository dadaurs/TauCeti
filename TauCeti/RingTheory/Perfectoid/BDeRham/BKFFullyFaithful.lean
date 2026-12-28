/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.BKFModule.EtaleLift
public import TauCeti.RingTheory.Perfectoid.BDeRham.BKFPair

/-!
# Full faithfulness of the Fargues realization

For a rank-one valuation ring in an algebraically closed field of characteristic
zero, with a cyclotomic generator of the Fontaine kernel, the lattice pair
determines every morphism of finite free Breuil–Kisin–Fargues modules.
We use integral Witt descent followed by the intersection of the forward
de Rham integrality conditions, as in Bhatt–Morrow–Scholze, Remark 4.29.
-/

public section

noncomputable section

open scoped BDeRham TauCeti.Perfectoid.ACris TensorProduct
open Ideal (span)

universe u

namespace TauCeti.Perfectoid

open CategoryTheory BKFModule TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {C : Type u} [Field C] [CharZero C] [IsAlgClosed C]
  {R : ValuationSubring C} [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  {k : Type u} [Field k] [CharP k p] [IsAlgClosed k] [Algebra (PreTilt R p) k]
  [IsFractionRing (PreTilt R p) k] {ε : PreTilt R p}
  (hε : algebraMap (PreTilt R p) k ε ≠ 1)
  (hker : RingHom.ker (WittVector.fontaineTheta R p) = span {xi p ε})
  (hR : ∀ ⦃x d : R⦄, ¬IsUnit x → d ≠ 0 → ∃ n, d ∣ x ^ n)
  (hζ : IsPrimitiveRoot (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt R p) p).symm ε)) p)

include hR hζ in
/-- Every linear map of étale realizations preserving the de Rham lattices
comes from a unique integral BKF morphism. -/
theorem existsUnique_etaleRealization_map
    {M N : TauCeti.BKFModule WittVector.frobenius (Localization.Away (xiTilde p ε))
      (p : WittVector p (PreTilt R p))} [Module.Free (WittVector p (PreTilt R p)) M.carrier]
    [Module.Free (WittVector p (PreTilt R p)) N.carrier] :
    let f := algebraMap (PreTilt R p) k
    let j := xiTildeWittMap p f hε
    let hj := xiTildeWittMap_frobenius p f hε
    ∀ w : (etaleRealization j hj).obj M ⟶ (etaleRealization j hj).obj N,
      (∀ x ∈ bDeRhamEtaleLattice hε hker M,
        w.hom.baseChange (BDeRham R p) x ∈ bDeRhamEtaleLattice hε hker N) →
      ∃! a : M ⟶ N, (etaleRealization j hj).map a = w := by
  intro f j hj w hw
  have he := fixedVectors_map_etaleLift j hj (M := M) (N := N) w
  obtain ⟨a, ha⟩ := exists_etaleModule_map_of_lattice_map hε hker M (N := N) hR hζ
    (etaleLift j hj (M := M) (N := N) w) (by erw [he]; exact hw)
  have h : (etaleRealization j hj).map a = w := by
    exact (congrArg (FrobeniusModuleCat.fixedVectors (padicConstants p k)
      frobenius_padicConstants).map ha).trans he
  refine ⟨a, h, fun b hb ↦ etaleRealization_map_injective j hj ?_ (hb.trans h.symm)⟩
  rw [xiTildeWittMap_comp]
  exact WittVector.map_injective f (IsFractionRing.injective _ _)

include hR hζ in
/-- Fullness on finite free objects, with inverse obtained by integral descent. -/
theorem full_bkfPairFunctor : (bkfPairFunctor hε hker).Full where
  map_surjective {M N} w := by
    have : Module.Free (WittVector p (PreTilt R p)) M.obj.carrier := M.property
    have : Module.Free (WittVector p (PreTilt R p)) N.obj.carrier := N.property
    obtain ⟨a, ha, -⟩ := existsUnique_etaleRealization_map hε hker hR hζ (M := M.obj) (N := N.obj)
      (ModuleCat.ofHom w.hom) (fun _ hx ↦ w.baseChange_mem_lattice hx)
    exact ⟨ObjectProperty.homMk a, LatticePair.hom_ext (congrArg ModuleCat.Hom.hom ha)⟩

/-- The inverse on morphisms of Fargues realization, with both inverse laws. -/
def bkfPairFullyFaithful : (bkfPairFunctor hε hker).FullyFaithful :=
  haveI := full_bkfPairFunctor hε hker hR hζ
  CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

end TauCeti.Perfectoid
