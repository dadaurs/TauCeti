import TauCeti.AlgebraicGeometry.LineBundle.Perfection.AugmentedBaseLocus
import TauCeti.AlgebraicGeometry.LineBundle.Perfection.Sections
import Batteries.Linter
open CategoryTheory AlgebraicGeometry Scheme.Modules
universe u
namespace TauCeti.AlgebraicGeometry.LineBundleClass
variable {B X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f]

include f in
theorem eventually_exists_pullbackSections_perfection_eq (hX : (p : Γ(X, ⊤)) = 0) (hB : (p : Γ(B, ⊤)) = 0) (i : B ⟶ X) [IsClosedImmersion i]
    {L : InvertibleSheaf (X.perfection p hX)}
    (hl : (LineBundleClass.mk L).IsSemiample)
    (hloc : (LineBundleClass.mk L).augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i)
    {m : ℕ} (hm : 0 < m)
    (s : Γ((Scheme.Modules.pullback (i.perfection p hB hX)).obj (tensorPow L.obj m), ⊤)) :
    ∀ᶠ e in Filter.atTop, ∃ t : Γ(tensorPow (tensorPow L.obj m) (p ^ e), ⊤),
      ((Scheme.Modules.pullback (i.perfection p hB hX)).mapTensorPowIso _ (p ^ e)).hom.app ⊤
        ((i.perfection p hB hX).pullbackSections _ ⊤ t) =
          Scheme.Modules.tensorPowSection s (p ^ e) := by
  obtain ⟨r, rfl⟩ := hl.surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset f hB
    hloc hm (mk_objTensorPow L m) s
  refine .of_forall fun e ↦ ⟨tensorPowSection r (p ^ e), ?_⟩
  have h := (i.perfection p hB hX).mapTensorPowIso_hom_app_pullbackSectionsLE
    (tensorPow L.obj m) _ le_rfl r (p ^ e)
  rwa [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at h


#print axioms eventually_exists_pullbackSections_perfection_eq
end TauCeti.AlgebraicGeometry.LineBundleClass
#lint only docBlame docBlameThm unusedArguments simpNF in TauCeti.AlgebraicGeometry.LineBundle.Perfection.AugmentedBaseLocus
