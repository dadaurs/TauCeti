/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.VTopology.Perfect
public import TauCeti.CategoryTheory.Sites.DenseSubsite.ULiftHom

import TauCeti.CategoryTheory.Sites.DenseSubsite.Adjunction
import TauCeti.CategoryTheory.Sites.DenseSubsite.Comp

/-!
# The perfection functor on the v-site

Let `C_p` be the category of quasi-compact quasi-separated schemes over `𝔽_p`. Perfection
`X ↦ X^perf` is a functor from `C_p` to its full subcategory of perfect schemes
(`AlgebraicGeometry.QCQSCharPScheme.toPerfectQCQSScheme`). By the universal property of the
perfection, it is right adjoint to the inclusion
(`AlgebraicGeometry.QCQSCharPScheme.perfectionAdjunction`). The counit is the structure morphism
`X^perf ⟶ X`, which is a v-covering.

The perfect schemes are a dense subsite of `C_p` for the v-topology. It follows formally that the
perfection functor also exhibits `C_p` as a dense subsite of the site of perfect schemes. In
particular it is continuous: for a v-sheaf `F` on perfect schemes, `X ↦ F(X^perf)` is a v-sheaf on
`C_p`. Up to isomorphism, every v-sheaf on `C_p` is of this form, for suitable coefficients.

The same holds for the categories with morphisms lifted to a larger universe, on which abelian
v-sheaves have cohomology (`AlgebraicGeometry.QCQSCharPScheme.uliftToPerfectQCQSScheme`). For these
categories the structure morphism `X^perf ⟶ X` of the perfection of a perfect scheme `X` is recorded
as an isomorphism (`AlgebraicGeometry.PerfectQCQSScheme.uliftPerfectionIso`).

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Proposition 4.5: a presheaf `F` on perfect schemes is a v-sheaf if and only if
  `X ↦ F(X^perf)` is a v-sheaf on schemes over `𝔽_p`.
-/

public section

universe w u

open CategoryTheory

namespace AlgebraicGeometry.QCQSCharPScheme

variable (p : ℕ) [Fact p.Prime]

/-- The perfection functor `X ↦ X^perf`, from quasi-compact quasi-separated schemes over `𝔽_p` to
perfect ones. -/
-- Exposed so that the underlying scheme of its value at `X` is by definition the perfection of `X`.
@[expose]
noncomputable def toPerfectQCQSScheme : QCQSCharPScheme.{u} p ⥤ PerfectQCQSScheme.{u} p :=
  ObjectProperty.lift _ (perfection p) fun X ↦ Scheme.isPerfectQCQS_perfection X.natCast_eq_zero

/-- As a functor to schemes, `toPerfectQCQSScheme` is the functor `perfection`. -/
lemma toPerfectQCQSScheme_comp_ι :
    toPerfectQCQSScheme.{u} p ⋙ (Scheme.isPerfectQCQS p).ι = perfection p :=
  rfl

/-- The structure morphisms `X^perf ⟶ X` of the perfections, natural in `X`. -/
noncomputable def fromPerfection :
    toPerfectQCQSScheme.{u} p ⋙ PerfectQCQSScheme.toQCQSCharPScheme p ⟶ 𝟭 _ where
  app X := ObjectProperty.homMk (X.obj.fromPerfection p X.natCast_eq_zero)
  naturality _ _ f := ObjectProperty.hom_ext _ (f.hom.perfection_fromPerfection p _ _)

/-- The component of `fromPerfection` at `X` is the structure morphism of the perfection of `X`. -/
@[simp]
lemma fromPerfection_app_hom (X : QCQSCharPScheme.{u} p) :
    ((fromPerfection p).app X).hom = X.obj.fromPerfection p X.natCast_eq_zero :=
  (rfl)

/-- For a perfect scheme `T`, the inverse of `perfectionIso` is a section of `T^perf ⟶ T`. -/
private lemma perfectionIso_inv_app_comp (T : PerfectQCQSScheme.{u} p) :
    (PerfectQCQSScheme.perfectionIso p).inv.app T ≫ T.obj.fromPerfection p
      ((PerfectQCQSScheme.toQCQSCharPScheme p).obj T).natCast_eq_zero = 𝟙 T.obj := by
  rw [← PerfectQCQSScheme.perfectionIso_hom_app]
  exact (PerfectQCQSScheme.perfectionIso p).inv_hom_id_app T

/-- **The perfection functor is right adjoint to the inclusion of the perfect schemes** into the
quasi-compact quasi-separated schemes over `𝔽_p`. The counit is given by the structure morphisms
`X^perf ⟶ X`. -/
noncomputable def perfectionAdjunction :
    PerfectQCQSScheme.toQCQSCharPScheme.{u} p ⊣ toPerfectQCQSScheme p :=
  .mkOfUnitCounit
    { unit :=
        { app T := ObjectProperty.homMk ((PerfectQCQSScheme.perfectionIso p).inv.app T)
          naturality T T' f :=
            ObjectProperty.hom_ext _ ((PerfectQCQSScheme.perfectionIso p).inv.naturality f) }
      counit := fromPerfection p
      left_triangle := by
        ext T
        refine Eq.trans ?_ (perfectionIso_inv_app_comp p T)
        exact congrArg ((PerfectQCQSScheme.perfectionIso p).inv.app T ≫ ·) (Category.id_comp _)
      right_triangle := by
        ext X : 2
        refine ObjectProperty.hom_ext _ (Scheme.perfection_hom_ext (p := p) ?_)
        -- Over `X`, the composite `X^perf ⟶ (X^perf)^perf ⟶ X^perf` is the structure morphism.
        let i := (PerfectQCQSScheme.perfectionIso p).inv.app ((toPerfectQCQSScheme p).obj X)
        have h : i ≫ (X.obj.fromPerfection p X.natCast_eq_zero).perfection p _ _ ≫
            X.obj.fromPerfection p X.natCast_eq_zero = X.obj.fromPerfection p X.natCast_eq_zero :=
          (i ≫= Scheme.Hom.perfection_fromPerfection _ p _ _).trans
            ((reassoc_of% perfectionIso_inv_app_comp p ((toPerfectQCQSScheme p).obj X)) _)
        refine Eq.trans ?_ (h.trans (Category.id_comp _).symm)
        exact (congrArg (i ≫ ·) (Category.id_comp _) =≫ _).trans (Category.assoc _ _ _) }

/-- The counit of `perfectionAdjunction` is given by the structure morphisms `X^perf ⟶ X`. -/
@[simp]
lemma perfectionAdjunction_counit : (perfectionAdjunction.{u} p).counit = fromPerfection p :=
  (rfl)

/-- The perfection functor exhibits the v-site of quasi-compact quasi-separated schemes over `𝔽_p`
as a dense subsite of the v-site of perfect ones. In particular it is continuous. -/
instance isDenseSubsite_toPerfectQCQSScheme :
    (toPerfectQCQSScheme.{u} p).IsDenseSubsite (vTopology p) (PerfectQCQSScheme.vTopology p) :=
  (perfectionAdjunction p).isDenseSubsite_rightAdjoint _ _

/-- The perfection functor from quasi-compact quasi-separated schemes over `𝔽_p` to perfect ones,
for the categories with morphisms lifted to a larger universe. -/
-- Exposed, like `toPerfectQCQSScheme`, for the underlying scheme of its value at `X`.
@[expose]
noncomputable def uliftToPerfectQCQSScheme :
    ULiftHom.{w} (QCQSCharPScheme.{u} p) ⥤ ULiftHom.{w} (PerfectQCQSScheme.{u} p) :=
  ULiftHom.down ⋙ toPerfectQCQSScheme p ⋙ ULiftHom.up

/-- The perfection functor with lifted morphisms exhibits the v-site of quasi-compact
quasi-separated schemes over `𝔽_p` as a dense subsite of the v-site of perfect ones. -/
instance isDenseSubsite_uliftToPerfectQCQSScheme :
    (uliftToPerfectQCQSScheme.{w, u} p).IsDenseSubsite (vTopology p).uliftHom
      (PerfectQCQSScheme.vTopology p).uliftHom :=
  let e : PerfectQCQSScheme.{u} p ≌ ULiftHom.{w} (PerfectQCQSScheme.{u} p) := ULiftHom.equiv
  have : e.inverse.IsDenseSubsite (PerfectQCQSScheme.vTopology p).uliftHom
      (PerfectQCQSScheme.vTopology p) :=
    (PerfectQCQSScheme.vTopology p).isDenseSubsite_uliftHom_down
  have := (toPerfectQCQSScheme.{u} p).isDenseSubsite_comp e.functor (vTopology p)
    (PerfectQCQSScheme.vTopology p) (PerfectQCQSScheme.vTopology p).uliftHom
  (ULiftHom.down : ULiftHom.{w} (QCQSCharPScheme.{u} p) ⥤ QCQSCharPScheme.{u} p
    ).isDenseSubsite_comp (toPerfectQCQSScheme p ⋙ e.functor) _ (vTopology p) _

end AlgebraicGeometry.QCQSCharPScheme

namespace AlgebraicGeometry.PerfectQCQSScheme

variable (p : ℕ) [Fact p.Prime]

/-- The inclusion of the perfect schemes into the quasi-compact quasi-separated schemes over `𝔽_p`,
for the categories with morphisms lifted to a larger universe. -/
-- Exposed so that the underlying scheme of its value at `X` is by definition that of `X`.
@[expose]
def uliftToQCQSCharPScheme :
    ULiftHom.{w} (PerfectQCQSScheme.{u} p) ⥤ ULiftHom.{w} (QCQSCharPScheme.{u} p) :=
  ULiftHom.down ⋙ toQCQSCharPScheme p ⋙ ULiftHom.up

/-- On perfect schemes, the perfection functor with lifted morphisms is isomorphic to the identity,
by the structure morphisms `X^perf ⟶ X`. -/
noncomputable def uliftPerfectionIso :
    uliftToQCQSCharPScheme.{w, u} p ⋙ QCQSCharPScheme.uliftToPerfectQCQSScheme.{w} p ≅ 𝟭 _ :=
  let up : PerfectQCQSScheme.{u} p ⥤ ULiftHom.{w} (PerfectQCQSScheme.{u} p) := ULiftHom.up
  NatIso.ofComponents
    (fun X ↦ up.mapIso
      ((Scheme.isPerfectQCQS p).isoMk ((perfectionIso p).app (ULiftHom.down.obj X))))
    fun f ↦ congrArg up.map (ObjectProperty.hom_ext _
      ((perfectionIso p).hom.naturality (ULiftHom.down.map f)))

/-- The components of `uliftPerfectionIso` are the structure morphisms of the perfections. -/
lemma down_map_uliftPerfectionIso_hom_app_hom (X : ULiftHom.{w} (PerfectQCQSScheme.{u} p)) :
    (ULiftHom.down.map ((uliftPerfectionIso.{w} p).hom.app X)).hom =
      (ULiftHom.down.obj X).obj.fromPerfection p
        ((toQCQSCharPScheme p).obj (ULiftHom.down.obj X)).natCast_eq_zero :=
  perfectionIso_hom_app (ULiftHom.down.obj X)

end AlgebraicGeometry.PerfectQCQSScheme
