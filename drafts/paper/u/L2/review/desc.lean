module
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
import all TauCeti.Algebra.Category.ModuleCat.Presheaf.Quotient
public section
open CategoryTheory
universe v v₁ u₁ u
namespace PresheafOfModules.Submodule
variable {C : Type u₁} [Category.{v₁} C] {R : Cᵒᵖ ⥤ RingCat.{u}} {M P : PresheafOfModules.{v} R}
  (N : M.Submodule)
theorem ι_mkQ : N.ι ≫ N.mkQ = 0 := by
  ext X x
  exact N.mkQ_app_eq_zero_iff.mpr x.property
instance : Epi N.mkQ := epi_of_surjective fun X ↦ N.mkQ_app_surjective X
noncomputable def desc (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) : N.quotient ⟶ P where
  app X := ModuleCat.ofHom ((N.obj X).liftQ (φ.app X).hom (hφ X))
  naturality {X Y} f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := _root_.Submodule.Quotient.mk_surjective _ x
    exact naturality_apply φ f x
theorem mkQ_desc (φ : M ⟶ P) (hφ : ∀ X, ∀ x ∈ N.obj X, φ.app X x = 0) : N.mkQ ≫ N.desc φ hφ = φ := by
  ext X x
  rfl
end PresheafOfModules.Submodule
