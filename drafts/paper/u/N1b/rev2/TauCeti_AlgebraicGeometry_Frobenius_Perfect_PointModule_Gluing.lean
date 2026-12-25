/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.AffineOpens
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Quasi-coherent sheaves and vector bundles on the functor of points of a perfect scheme

Let `Y` be a perfect scheme. Every Cartesian module `M` on the functor of points of `Y` on perfect
rings is the module `x ↦ Γ(Spec A, x^* E)` of a quasi-coherent sheaf `E` on `Y`
(`TauCeti.exists_isQuasicoherent_pointModuleFunctor_iso`), and if `M` is a vector bundle of rank
`r`, then so is `E` (`TauCeti.exists_pointModuleFunctor_iso`). With the full faithfulness of
`TauCeti.pointModuleFunctor`, and with the converse statements
`TauCeti.isCartesian_pointModuleFunctor` and `TauCeti.isVectorBundle_pointModuleFunctor`, this
identifies quasi-coherent sheaves on `Y` with families of modules over perfect rings which are
compatible with base change, and vector bundles with families of finite projective modules. In this
way vector bundles on the perfections of projective schemes are constructed from linear algebra over
perfect rings, for example the determinant line bundle on the Witt vector affine Schubert varieties.

The sections of `E` over an affine open `V` are the value of `M` at the point `Spec Γ(Y, V) ⟶ Y`
(`TauCeti.PointModule.IsCartesian.exists_isQuasicoherent_linearEquiv`), and the isomorphism of the
module of points of `E` with `M` is glued from the affine opens
(`TauCeti.PointModule.IsCartesian.existsUnique_hom_of_affineOpens`).

## Main declarations

* `TauCeti.exists_isQuasicoherent_pointModuleFunctor_iso`: Cartesian modules on the functor of
  points of a perfect scheme come from quasi-coherent sheaves on the scheme.
* `TauCeti.exists_pointModuleFunctor_iso`: vector bundles of rank `r` on the functor of points of a
  perfect scheme come from vector bundles of rank `r` on the scheme.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

universe u

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p]

/-- The sections of `E` over an affine open `V` are the value of its module of points at the point
`Spec Γ(Y, V) ⟶ Y`. -/
private noncomputable def sectionsEquivValue (E : Y.Modules) (V : Y.affineOpens) :
    Γ(E, V) ≃ₗ[Γ(Y, V)]
      ((pointModuleFunctor p Y).obj E).value (A := perfectSections p Y V) V.property.fromSpec :=
  have := V.property.isOpenImmersion_fromSpec
  .ofBijective
    { toFun s := E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec
        (V.property.fromSpec.pullbackSectionsLE E V ⊤ V.property.fromSpec_preimage_self.ge s)
      map_add' := by simp
      map_smul' r s := by
        rw [map_smulₛₗ, E.pointModuleValue_smul]
        refine congrArg
          (· • E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec _) ?_
        rw [V.property.fromSpec_appLE_self]
        exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(Y, V)) r }
    ((E.pointModuleValue (A := perfectSections p Y V) V.property.fromSpec).bijective.comp
      (V.property.fromSpec.bijective_pullbackSectionsLE_of_opensRange_eq E
        V.property.opensRange_fromSpec _))

/-- Restriction of sections of `E` to a smaller affine open is the transition map of its module of
points. -/
private theorem sectionsEquivValue_map (E : Y.Modules) {V W : Y.affineOpens} (h : W ≤ V)
    (s : Γ(E, V)) : sectionsEquivValue (p := p) E W (E.presheaf.map (homOfLE h).op s) =
      ((pointModuleFunctor p Y).obj E).restrict (perfectSectionsMap p h)
        (map_perfectSectionsMap_fromSpec h) (sectionsEquivValue (p := p) E V s) := by
  have hW : ⊤ ≤ W.property.fromSpec ⁻¹ᵁ V.val := W.property.fromSpec_preimage_self.ge.trans
    (W.property.fromSpec.preimage_mono h)
  refine Eq.trans ?_ (E.restrict_pointModuleValue_pullbackSectionsLE (perfectSectionsMap p h)
    (map_perfectSectionsMap_fromSpec (p := p) h) V.property.fromSpec_preimage_self.ge hW s).symm
  exact congrArg (E.pointModuleValue (A := perfectSections p Y W) W.property.fromSpec)
    (W.property.fromSpec.pullbackSectionsLE_map E V ⊤ hW (homOfLE h) _ s)

/-- Cartesian modules on the functor of points of a perfect scheme are isomorphic if their values at
the affine opens are, compatibly with restriction. -/
private theorem nonempty_iso_of_affineOpens {N M : PointModule (perfectPoints p Y)}
    (hN : N.IsCartesian) (hM : M.IsCartesian)
    (e : ∀ V : Y.affineOpens, N.value (A := perfectSections p Y V) V.property.fromSpec ≃ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y V) V.property.fromSpec)
    (he : ∀ (V W : Y.affineOpens) (h : W ≤ V) (n),
      e W (N.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) n) =
        M.restrict (perfectSectionsMap p h) (map_perfectSectionsMap_fromSpec h) (e V n)) :
    Nonempty (N ≅ M) := by
  obtain ⟨φ, hφ, -⟩ := PointModule.IsCartesian.existsUnique_hom_of_affineOpens
    (θ := fun V ↦ (e V).toLinearMap) he hN hM
  obtain ⟨ψ, hψ, -⟩ := PointModule.IsCartesian.existsUnique_hom_of_affineOpens
    (θ := fun V ↦ (e V).symm.toLinearMap) (fun V W h m ↦ (e W).symm_apply_eq.mpr <| by
      simpa using (he V W h ((e V).symm m)).symm) hM hN
  refine ⟨⟨φ, ψ, hN.hom_ext_of_affineOpens hN fun V v ↦ ?_,
    hM.hom_ext_of_affineOpens hM fun V v ↦ ?_⟩⟩
  · exact (congrArg _ (hφ V v)).trans ((hψ V _).trans ((e V).symm_apply_apply v))
  · exact (congrArg _ (hψ V v)).trans ((hφ V _).trans ((e V).apply_symm_apply v))

/-- **Quasi-coherent sheaves on a perfect scheme are the Cartesian modules on its functor of
points.** Every Cartesian module `M` on the functor of points of a perfect scheme `Y` on perfect
rings is the module of points `x ↦ Γ(Spec A, x^* E)` of a quasi-coherent sheaf `E` on `Y`. The
converse is `TauCeti.isCartesian_pointModuleFunctor`. -/
theorem exists_isQuasicoherent_pointModuleFunctor_iso {M : PointModule (perfectPoints p Y)}
    (hM : M.IsCartesian) :
    ∃ E : Y.Modules, E.IsQuasicoherent ∧ Nonempty ((pointModuleFunctor p Y).obj E ≅ M) := by
  obtain ⟨E, hE, e, he⟩ := hM.exists_isQuasicoherent_linearEquiv
  refine ⟨E, hE, nonempty_iso_of_affineOpens (isCartesian_pointModuleFunctor E) hM
    (fun V ↦ (sectionsEquivValue E V).symm.trans (e V)) fun V W h v ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (sectionsEquivValue (p := p) E V).surjective v
  rw [← sectionsEquivValue_map, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  exact he V W h s

/-- **Vector bundles on a perfect scheme are the vector bundles on its functor of points.** Every
vector bundle `M` of rank `r` on the functor of points of a perfect scheme `Y` on perfect rings is
the module of points `x ↦ Γ(Spec A, x^* E)` of a vector bundle `E` of rank `r` on `Y`. The converse
is `TauCeti.isVectorBundle_pointModuleFunctor`. -/
theorem exists_pointModuleFunctor_iso {r : ℕ} (M : PointModule (perfectPoints p Y))
    (hM : M.IsVectorBundle r) : ∃ E : FiniteLocallyFreeSheaf Y, (∀ y, E.rank y = r) ∧
      Nonempty ((pointModuleFunctor p Y).obj E.obj ≅ M) := by
  obtain ⟨E, _, ⟨i⟩⟩ := exists_isQuasicoherent_pointModuleFunctor_iso hM.isCartesian
  -- The sections of `E` over an affine open are the value of `M`.
  let e (V : Y.affineOpens) : Γ(E, V) ≃ₗ[Γ(Y, V)]
      M.value (A := perfectSections p Y V) V.property.fromSpec :=
    (sectionsEquivValue (p := p) E V).trans <| .ofBijective
      (PointModule.appAt (A := perfectSections p Y V) i.hom V.property.fromSpec).hom
      (PointModule.bijective_appAt_hom i _)
  have hE : Scheme.Modules.isFiniteLocallyFree Y E :=
    E.isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ by
      have := hM.finite (A := perfectSections p Y U) hU.fromSpec
      have := hM.projective (A := perfectSections p Y U) hU.fromSpec
      exact ⟨.equiv (e ⟨U, hU⟩).symm, .of_equiv (e ⟨U, hU⟩).symm⟩
  refine ⟨⟨E, hE⟩, (FiniteLocallyFreeSheaf.forall_rankAtStalk_sections_iff ⟨E, hE⟩
    (P := (· = r))).mp fun V q ↦ ?_, ⟨i⟩⟩
  exact (congrFun (Module.rankAtStalk_eq_of_equiv (e V)) q).trans
    (hM.rank (A := perfectSections p Y V) V.property.fromSpec q)

end TauCeti
#lint
