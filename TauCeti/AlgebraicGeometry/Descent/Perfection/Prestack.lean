/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.PerfectionFppf
public import TauCeti.RingTheory.RingHom.VCover
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PerfectVCover
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Affine
import TauCeti.AlgebraicGeometry.Sites.VTopologyAffine
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.RingTheory.Perfect.ColimitFlat

/-!
# Morphisms of vector bundles on perfect schemes descend along v-covers

Let `p` be a prime and let `C_p` be the category of quasi-compact quasi-separated schemes over
`𝔽_p` (`AlgebraicGeometry.QCQSCharPScheme`). This file proves that the pseudofunctor
`U ↦ Vect(U^perf)` of finite locally free modules on the perfection is a prestack for the
v-topology of `C_p`
(`AlgebraicGeometry.QCQSCharPScheme.isPrestack_perfection_comp_vectPseudofunctor_vTopology`): for
a v-covering of `U`, morphisms of finite locally free modules on `U^perf` are the families of
morphisms between their pullbacks to the perfections of the members of the covering which agree
on the overlaps. This is the descent of morphisms in the v-descent of vector bundles on perfect
schemes of Bhatt and Scholze; effectivity of descent data is not treated here.

By `AlgebraicGeometry.QCQSCharPScheme.isPrestack_vTopology_iff` it suffices to treat Zariski
coverings, which is done in `TauCeti.AlgebraicGeometry.Descent.PerfectionFppf`, and a single
morphism `Spec B ⟶ Spec A` of `C_p` induced by a v-cover `φ : A ⟶ B`. The perfection functor
preserves fibre products and sends `Spec B ⟶ Spec A` to the spectrum of the map
`A_perf ⟶ B_perf` of colimit perfections
(`AlgebraicGeometry.Scheme.specColimitPerfectionIsoPerfection_hom_naturality`), which is again a
v-cover, of a perfect ring by a reduced one. Along the spectrum of such a v-cover morphisms of
finite locally free modules descend
(`TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor_isPrestackFor_singleton_specMap`), because
the global sections of a finite locally free module are projective, hence flat.

The descent of morphisms is established for each pair of finite locally free modules and not
deduced from a statement about quasi-coherent modules: the pseudofunctor of quasi-coherent
modules is not a prestack for v-covers of perfect rings, as the unit `N → N ⊗[A] B` need not be
injective for a module `N` that is not flat.

## Main results

* `TauCeti.AlgebraicGeometry.Descent.vectPseudofunctor_isPrestackFor_singleton_specMap`: descent
  of morphisms of finite locally free modules along the spectrum of a v-cover of a perfect ring
  by a reduced ring.
* `AlgebraicGeometry.QCQSCharPScheme.isPrestackFor_perfection_comp_vectPseudofunctor_specMap`:
  descent of morphisms for `U ↦ Vect(U^perf)` along `Spec B ⟶ Spec A` for a v-cover `A ⟶ B` of
  rings in which `p` vanishes.
* `AlgebraicGeometry.QCQSCharPScheme.isPrestack_perfection_comp_vectPseudofunctor_vTopology`:
  `U ↦ Vect(U^perf)` is a prestack for the v-topology of `C_p`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (i), in degree zero.
-/

public section

universe v' u' u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Pseudofunctor

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/-- **Descent of morphisms relative to a morphism is invariant under isomorphisms of arrows.** If
the arrows `g : Y ⟶ S` and `g' : Y' ⟶ S'` are isomorphic and `F` satisfies descent of morphisms
relative to `g'`, then it does relative to `g`. -/
theorem IsPrestackFor.singleton_of_isIso {Y Y' S S' : C} {g : Y ⟶ S} {g' : Y' ⟶ S'}
    (a : S' ⟶ S) (b : Y' ⟶ Y) [IsIso a] [IsIso b] (w : b ≫ g = g' ≫ a)
    (h : F.IsPrestackFor (Presieve.singleton g')) : F.IsPrestackFor (Presieve.singleton g) := by
  have hs : (Sieve.generate (Presieve.singleton g)).pullback a =
      Sieve.generate (Presieve.singleton g') := by
    ext T u
    constructor
    · rintro ⟨_, v, _, ⟨⟩, hv⟩
      refine ⟨_, v ≫ inv b, _, ⟨⟩, ?_⟩
      rw [Category.assoc, ← cancel_mono a, Category.assoc, Category.assoc, ← w,
        IsIso.inv_hom_id_assoc, hv]
    · rintro ⟨_, v, _, ⟨⟩, rfl⟩
      exact ⟨_, v ≫ b, _, ⟨⟩, by rw [Category.assoc, w, Category.assoc]⟩
  rw [← IsPrestackFor_generate_iff]
  refine IsPrestackFor.of_pullback_of_isIso a ?_
  rwa [hs, IsPrestackFor_generate_iff]

end CategoryTheory.Pseudofunctor

namespace TauCeti.AlgebraicGeometry.Descent

open _root_.AlgebraicGeometry Scheme.Modules Pseudofunctor

/-- **Morphisms of finite locally free modules descend along v-covers of perfect rings.** Let
`φ : A ⟶ B` be a v-cover of rings with `A` perfect of characteristic `p` and `B` reduced. Then
the pseudofunctor of finite locally free modules satisfies descent of morphisms relative to
`Spec φ : Spec B ⟶ Spec A`: morphisms `M ⟶ N` of finite locally free modules on `Spec A` are the
morphisms between the pullbacks of `M` and `N` to `Spec B` that are compatible with the descent
data. -/
theorem vectPseudofunctor_isPrestackFor_singleton_specMap {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (p : ℕ) [Fact p.Prime] [PerfectRing A p] (hA : (p : A) = 0) [_root_.IsReduced B]
    (hφ : φ.hom.IsVCover) :
    vectPseudofunctor.IsPrestackFor (Presieve.singleton (Spec.map φ)) := by
  rw [← Presieve.ofArrows_pUnit.{0}, isPrestackFor_ofArrows_iff,
    Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro M N
  rw [bijective_toDescentData_map_iff, Presieve.ofArrows_pUnit
    (Over.homMk (Spec.map φ) : Over.mk (Spec.map φ) ⟶ Over.mk (𝟙 (Spec A)))]
  -- The global sections of the finite locally free module `N` are projective, hence flat.
  let N' : (Spec A).Modules := N.obj.obj
  have : N'.IsQuasicoherent := N.obj.property
  have : Module.Projective Γ(Spec A, ⊤) Γ(N', ⊤) :=
    ((isFiniteLocallyFree_iff_forall_isAffineOpen N').mp N.property ⊤ (isAffineOpen_top _)).2
  let η := Pseudofunctor.ObjectProperty.ι isFiniteLocallyFree.{u}
  exact (Presieve.isSheafFor_iff_of_iso (η.presheafHomIsoOfFullyFaithful
    (fun U ↦ (isFiniteLocallyFree.prop (.mk (op U))).fullyFaithfulι) M N)).2
      (isSheafFor_qcohPseudofunctor_presheafHom_singleton (Spec.map φ) _ _
        (isSheafFor_bigPresheaf_singleton_specMap_of_isVCover φ p hA hφ N'))

end TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry.QCQSCharPScheme

open TauCeti TauCeti.AlgebraicGeometry.Descent

variable {p : ℕ} [Fact p.Prime]

/-- **Morphisms of vector bundles on the perfection descend along affine v-covers.** For a
v-cover `φ : A ⟶ B` of rings in which `p` vanishes, the pseudofunctor `U ↦ Vect(U^perf)` on `C_p`
satisfies descent of morphisms relative to `Spec B ⟶ Spec A`. -/
theorem isPrestackFor_perfection_comp_vectPseudofunctor_specMap {A B : CommRingCat.{u}}
    (φ : A ⟶ B) (hA : (p : A) = 0) (hB : (p : B) = 0) (hφ : φ.hom.IsVCover) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).IsPrestackFor
      (Presieve.singleton (specMap φ hA hB)) := by
  rw [Pseudofunctor.isPrestackFor_toPseudofunctor_comp_iff, Presieve.map_singleton]
  -- The colimit perfection of `B` is perfect, hence reduced.
  have : _root_.IsReduced (ColimitPerfection B p hB) :=
    (isReduced_iff_pow_one_lt p (Fact.out : p.Prime).one_lt).2 fun x hx ↦
      PerfectRing.bijective_frobenius.1 (hx.trans (zero_pow (Fact.out : p.Prime).ne_zero).symm)
  -- The perfection of `Spec B ⟶ Spec A` is isomorphic, as an arrow, to the spectrum of the
  -- v-cover `A_perf ⟶ B_perf`.
  let a : Spec (.of (ColimitPerfection A p hA)) ⟶ (perfection p).obj (spec A hA) :=
    (Scheme.specColimitPerfectionIsoPerfection A hA).hom
  let b : Spec (.of (ColimitPerfection B p hB)) ⟶ (perfection p).obj (spec B hB) :=
    (Scheme.specColimitPerfectionIsoPerfection B hB).hom
  have : IsIso a := inferInstanceAs (IsIso (Scheme.specColimitPerfectionIsoPerfection A hA).hom)
  have : IsIso b := inferInstanceAs (IsIso (Scheme.specColimitPerfectionIsoPerfection B hB).hom)
  exact Pseudofunctor.IsPrestackFor.singleton_of_isIso a b
    (Scheme.specColimitPerfectionIsoPerfection_hom_naturality φ hA hB).symm
    (vectPseudofunctor_isPrestackFor_singleton_specMap
      (CommRingCat.ofHom (ColimitPerfection.map hA hB φ.hom)) p
      ColimitPerfection.natCast_eq_zero (ColimitPerfection.map_isVCover hB hφ))

/-- **Vector bundles on the perfection form a prestack for the v-topology** (Bhatt–Scholze 2017,
Theorem 4.1 (i), in degree zero). The pseudofunctor `U ↦ Vect(U^perf)` on the category `C_p` of
quasi-compact quasi-separated schemes over `𝔽_p` is a prestack for the v-topology: morphisms of
finite locally free modules on the perfection of `U` descend along v-coverings of `U`. -/
instance isPrestack_perfection_comp_vectPseudofunctor_vTopology :
    ((perfection.{u} p).op.toPseudofunctor.comp vectPseudofunctor).IsPrestack (vTopology p) :=
  (isPrestack_vTopology_iff _).2
    ⟨inferInstance, fun φ hA hB hφ ↦
      isPrestackFor_perfection_comp_vectPseudofunctor_specMap φ hA hB hφ⟩

end AlgebraicGeometry.QCQSCharPScheme
