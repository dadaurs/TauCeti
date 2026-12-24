/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DualNumber
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Pseudofunctor
public import TauCeti.AlgebraicGeometry.Sites.VTopology.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.Core
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Faithful
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Vector bundles do not satisfy v-descent without perfection

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p`. By a theorem of Bhatt and Scholze, finite locally free modules on the *perfection* of an
object `U` of `C_p` satisfy descent for the v-topology. This file shows that the perfection cannot
be dropped: `U ↦ Vect(U)` is not a stack for the v-topology of `C_p`. It is not even a prestack,
and neither is the pseudofunctor in groupoids which sends `U` to finite locally free modules on `U`
and their isomorphisms.

The obstruction is the reduction `Spec k ⟶ Spec k[ε]` of the dual numbers over a nontrivial ring `k`
in which `p` vanishes. It is a v-covering, because every homomorphism from `k[ε]` to a domain kills
`ε`. Pullback along it is not faithful on vector bundles: the automorphism `1 + ε` of the structure
sheaf of `Spec k[ε]` is not the identity, but its pullback to `Spec k` is. On perfections this
obstruction disappears since `ε` is killed by Frobenius.

The results are stated for every natural number `p ≠ 1`, where `C_p` consists of the quasi-compact
quasi-separated schemes in which `p` vanishes. For `p = 1` every object of `C_p` is empty and the
statements fail.

## Main results

* `DualNumber.isVCover_fstHom`: the reduction `k[ε] → k` is a v-cover of rings.
* `TauCeti.AlgebraicGeometry.exists_iso_ne_id_pullback_specMap_fstHom_eq_id`: a vector bundle on
  `Spec k[ε]` with a nontrivial automorphism whose pullback to `Spec k` is the identity.
* `AlgebraicGeometry.QCQSCharPScheme.not_isPrestack_vectPseudofunctor_vTopology` and
  `AlgebraicGeometry.QCQSCharPScheme.not_isStack_vectPseudofunctor_vTopology`: the pseudofunctor
  `U ↦ Vect(U)` on `C_p` is neither a prestack nor a stack for the v-topology.
* `AlgebraicGeometry.QCQSCharPScheme.not_isPrestack_core_vectPseudofunctor_vTopology` and
  `AlgebraicGeometry.QCQSCharPScheme.not_isStack_core_vectPseudofunctor_vTopology`: the same for the
  groupoids of vector bundles.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (ii), for the positive result on perfections.
-/

public section

universe u

open CategoryTheory Opposite _root_.AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent
open scoped DualNumber

/-- The reduction `k[ε] → k` of the dual numbers is a v-cover: a homomorphism from `k[ε]` to a
domain kills `ε`, so it factors through the reduction. -/
theorem DualNumber.isVCover_fstHom (k : Type u) [CommRing k] :
    (TrivSqZeroExt.fstHom k k k).toRingHom.IsVCover := by
  refine .of_forall_exists_comp_eq fun V _ _ _ φ ↦
    ⟨φ.comp (TrivSqZeroExt.inlHom k k), RingHom.ext fun x ↦ ?_⟩
  have hε : φ (TrivSqZeroExt.inr x.snd) = 0 :=
    ((TrivSqZeroExt.isNilpotent_inr x.snd).map φ).eq_zero
  conv_rhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, map_add, hε, add_zero]
  simp

namespace TauCeti.AlgebraicGeometry

variable (k : Type u) [CommRing k] [Nontrivial k]

/-- **Pullback of vector bundles along the reduction of the dual numbers is not faithful on
isomorphisms.** For a nontrivial commutative ring `k` there is a finite locally free sheaf on
`Spec k[ε]` with an automorphism which is not the identity but whose pullback to `Spec k` is the
identity. -/
theorem exists_iso_ne_id_pullback_specMap_fstHom_eq_id :
    ∃ (E : FiniteLocallyFreeSheaf (Spec (.of k[ε]))) (u : E ≅ E), u.hom ≠ 𝟙 E ∧
      (FiniteLocallyFreeSheaf.pullback (Spec.map
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))).map u.hom = 𝟙 _ := by
  let R : CommRingCat.{u} := .of k[ε]
  let O := finiteProjectiveModulesRegular R
  let a : Rˣ := dualNumberUnit (1 : k)
  let e : O ≅ O :=
    { hom := (a : R) • 𝟙 O
      inv := (↑a⁻¹ : R) • 𝟙 O
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  -- Pullback along `ψ` identifies `e` with the identity if and only if `ψ` sends `1 + ε` to `1`.
  have key {S : CommRingCat.{u}} (ψ : R ⟶ S) :=
    FiniteLocallyFreeSheaf.pullback_specMap_map_smul_id_eq_iff ψ (a := (a : R)) (b := 1)
  simp only [one_smul, CategoryTheory.Functor.map_id] at key
  refine ⟨_, (FiniteLocallyFreeSheaf.finiteProjectiveEquiv R).functor.mapIso e, fun he ↦ ?_,
    (key _).2 congr(($(map_fstHom_dualNumberUnit (R := k) (1 : k)) : k))⟩
  have h : (a : R) = 1 :=
    (key (𝟙 R)).1 ((congrArg _ he).trans (CategoryTheory.Functor.map_id _ _))
  exact one_ne_zero (dualNumberUnit_eq_one_iff.1 (Units.ext h))

/-- The automorphism of `exists_iso_ne_id_pullback_specMap_fstHom_eq_id` in the fibre of the
pseudofunctor of vector bundles. -/
private theorem exists_iso_ne_id_vectPseudofunctor_map_specMap_fstHom_eq_id :
    ∃ (M : vectPseudofunctor.obj (.mk (op (Spec (.of k[ε]))))) (u : M ≅ M), u.hom ≠ 𝟙 M ∧
      (vectPseudofunctor.map (Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.fstHom k k k).toRingHom)).op.toLoc).toFunctor.map u.hom = 𝟙 _ := by
  obtain ⟨E, u, hu, h⟩ := exists_iso_ne_id_pullback_specMap_fstHom_eq_id k
  refine ⟨_, (vectPseudofunctorEquiv _).inverse.mapIso u, ?_, ?_⟩
  · rwa [Functor.mapIso_hom, ← CategoryTheory.Functor.map_id, Ne, Functor.map_injective_iff]
  · -- Under the fibre equivalences, restriction of `vectPseudofunctor` is pullback.
    let α := (vectPseudofunctorEquiv _).inverse.isoWhiskerLeft (vectPseudofunctorEquivPullbackIso
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom))) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (vectPseudofunctorEquiv _).counitIso _ ≪≫ Functor.leftUnitor _
    apply (vectPseudofunctorEquiv _).functor.map_injective
    have := (Functor.map_eq_map_iff_of_iso α).2 (h.trans (CategoryTheory.Functor.map_id _ _).symm)
    exact this.trans (by simp)

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.QCQSCharPScheme

variable {p : ℕ}

/-- For `p ≠ 1` there is a v-covering `X ⟶ S` of `C_p`, namely the reduction of the dual numbers
over `ZMod p`, and a vector bundle on `S` with a nontrivial automorphism whose pullback to `X` is
the identity. -/
private theorem exists_mem_vTopology_exists_iso_ne_id (hp : p ≠ 1) :
    ∃ (S X : QCQSCharPScheme.{u} p) (f : X ⟶ S) (M : vectPseudofunctor.obj (.mk (op S.obj)))
      (u : M ≅ M), Sieve.ofArrows (fun _ : PUnit.{1} ↦ X) (fun _ ↦ f) ∈ vTopology p S ∧
        u.hom ≠ 𝟙 M ∧ (vectPseudofunctor.map f.hom.op.toLoc).toFunctor.map u.hom = 𝟙 _ := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 hp
  let k : Type u := ULift.{u} (ZMod p)
  have hk : (p : k) = 0 := CharP.cast_eq_zero k p
  have hε : (p : k[ε]) = 0 := by rw [← map_natCast (algebraMap k k[ε]), hk, map_zero]
  obtain ⟨M, u, hu, h⟩ := exists_iso_ne_id_vectPseudofunctor_map_specMap_fstHom_eq_id k
  exact ⟨spec (.of k[ε]) hε, spec (.of k) hk, specMap _ hε hk, M, u, ofArrows_mem_vTopology _
    ((isVSurjective_specMap_iff _).2 (DualNumber.isVCover_fstHom k)), hu, h⟩

/-- **Vector bundles do not form a prestack for the v-topology.** For `p ≠ 1`, in particular for a
prime `p`, morphisms of finite locally free modules on quasi-compact quasi-separated schemes in
which `p` vanishes do not satisfy descent for the v-topology. -/
theorem not_isPrestack_vectPseudofunctor_vTopology (hp : p ≠ 1) :
    ¬ ((Scheme.isQCQSCharP.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor).IsPrestack
      (vTopology p) := by
  intro _
  obtain ⟨S, X, f, M, u, hf, hu, h⟩ := exists_mem_vTopology_exists_iso_ne_id.{u} hp
  let F := (Scheme.isQCQSCharP.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor
  refine hu ((F.isPrestackFor _ hf).hom_ext (W := S) (M₁ := M) (M₂ := M) ?_)
  rintro _ _ ⟨⟩
  exact h.trans (CategoryTheory.Functor.map_id _ _).symm

/-- **Vector bundles do not form a stack for the v-topology.** For `p ≠ 1`, in particular for a
prime `p`, the pseudofunctor which sends a quasi-compact quasi-separated scheme `U` in which `p`
vanishes to the finite locally free modules on `U`, not on its perfection, is not a stack for the
v-topology. -/
theorem not_isStack_vectPseudofunctor_vTopology (hp : p ≠ 1) :
    ¬ ((Scheme.isQCQSCharP.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor).IsStack
      (vTopology p) :=
  fun _ ↦ not_isPrestack_vectPseudofunctor_vTopology hp inferInstance

/-- **The groupoids of vector bundles do not form a prestack for the v-topology.** For `p ≠ 1`, in
particular for a prime `p`, isomorphisms of finite locally free modules on quasi-compact
quasi-separated schemes in which `p` vanishes do not satisfy descent for the v-topology. -/
theorem not_isPrestack_core_vectPseudofunctor_vTopology (hp : p ≠ 1) :
    ¬ ((Scheme.isQCQSCharP.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor).core.IsPrestack
      (vTopology p) := by
  intro _
  obtain ⟨S, X, f, M, u, hf, hu, h⟩ := exists_mem_vTopology_exists_iso_ne_id.{u} hp
  let F := ((Scheme.isQCQSCharP.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor).core
  let c : (⟨M⟩ : F.obj (.mk (op S))) ⟶ ⟨M⟩ := ⟨u⟩
  have hc : c = 𝟙 _ := (F.isPrestackFor _ hf).hom_ext <| by
    rintro _ _ ⟨⟩
    exact Core.hom_ext (h.trans (CategoryTheory.Functor.map_id _ _).symm)
  exact hu congr(($hc).iso.hom)

/-- **The groupoids of vector bundles do not form a stack for the v-topology.** For `p ≠ 1`, in
particular for a prime `p`, the pseudofunctor in groupoids which sends a quasi-compact
quasi-separated scheme `U` in which `p` vanishes to the finite locally free modules on `U` and their
isomorphisms is not a stack for the v-topology. -/
theorem not_isStack_core_vectPseudofunctor_vTopology (hp : p ≠ 1) :
    ¬ ((Scheme.isQCQSCharP.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor).core.IsStack
      (vTopology p) :=
  fun _ ↦ not_isPrestack_core_vectPseudofunctor_vTopology hp inferInstance

end AlgebraicGeometry.QCQSCharPScheme
