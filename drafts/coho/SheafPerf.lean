import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Perfect
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.CompFunctor
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry Pseudofunctor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u v u' u₁ v₁ u₂ v₂

noncomputable section

namespace CategoryTheory.Pseudofunctor

variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] (q : D ⥤ C)
  (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u'})

/-- the presheaf of morphisms of a restricted pseudofunctor -/
def presheafHomCompIso {S : D} (M N : F.obj (.mk (op (q.obj S)))) :
    (q.op.toPseudofunctor.comp F).presheafHom (S := S) M N ≅
      (Over.post (X := S) q).op ⋙ F.presheafHom (S := q.obj S) M N :=
  NatIso.ofComponents (fun T ↦ Iso.refl _) (fun {T₁ T₂} f ↦ by
    ext φ
    exact LocallyDiscreteOpToCat.pullHom_toPseudofunctor_comp q (F := F) φ f.unop.left
      T₂.unop.hom T₂.unop.hom (Over.w f.unop) (Over.w f.unop))

end CategoryTheory.Pseudofunctor

variable {p : ℕ} [Fact p.Prime]

namespace PerfSite

variable (X : PerfectQCQSScheme.{u} p) (N : X.obj.Modules)

/-- sections of the pullbacks of `N`, small version -/
def sectionsPresheaf : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Over.post (X := X) (Scheme.isPerfectQCQS p).ι).op ⋙ N.bigPresheaf.presheaf

theorem isSheaf_sectionsPresheaf (hN : Scheme.Modules.isFiniteLocallyFree _ N) :
    Presheaf.IsSheaf ((PerfectQCQSScheme.vTopology p).over X)
      (sectionsPresheaf X N ⋙ forget AddCommGrpCat.{u}) := by
  let F := (Scheme.isPerfectQCQS.{u} p).ι.op.toPseudofunctor.comp vectPseudofunctor.{u}
  have : F.IsStack (PerfectQCQSScheme.vTopology p) := PerfectQCQSScheme.isStack_ι_comp_vectPseudofunctor
  have h𝒪 : Scheme.Modules.isFiniteLocallyFree _ (MonoidalCategoryStruct.tensorUnit X.obj.Modules) :=
    ObjectProperty.prop_unit _
  let 𝒪 : isFiniteLocallyFree.Obj (.mk (op X.obj)) :=
    ⟨⟨_, Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ h𝒪⟩, h𝒪⟩
  let N' : isFiniteLocallyFree.Obj (.mk (op X.obj)) :=
    ⟨⟨N, Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hN⟩, hN⟩
  have h := IsPrestack.isSheaf (F := F) (PerfectQCQSScheme.vTopology p) (S := X) 𝒪 N'
  let η := Pseudofunctor.ObjectProperty.ι isFiniteLocallyFree.{u}
  let η' := Pseudofunctor.ObjectProperty.ι isQuasicoherent.{u}
  let e₁ := η.presheafHomIsoOfFullyFaithful
    (fun U ↦ (isFiniteLocallyFree.prop (.mk (op U))).fullyFaithfulι) 𝒪 N'
  let e₂ := η'.presheafHomIsoOfFullyFaithful
    (fun U ↦ (isQuasicoherent.prop (.mk (op U))).fullyFaithfulι) 𝒪.obj N'.obj
  let e₃ := Scheme.Modules.bigPresheafCompForgetIso N
  exact (Presheaf.isSheaf_of_iso_iff (presheafHomCompIso (Scheme.isPerfectQCQS.{u} p).ι vectPseudofunctor (S := X) 𝒪 N' ≪≫
    Functor.isoWhiskerLeft _ (e₁ ≪≫ e₂ ≪≫ e₃.symm))).mp h

end PerfSite
end
