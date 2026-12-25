import Mathlib
import Site
import TauCeti.AlgebraicGeometry.Sites.VTopologyAffine

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

noncomputable section

variable (p : ℕ)

abbrev Big := ULiftHom.{u + 1} (QCQSCharPScheme.{u} p)

#synth Category.{u+1} (Big.{u} p)

/-- the v-topology on the hom-lifted category -/
def J : GrothendieckTopology (Big.{u} p) :=
  (ULiftHom.equiv (C := QCQSCharPScheme.{u} p)).inverse.inducedTopology (QCQSCharPScheme.vTopology p)

#synth HasSheafify (J.{u} p) AddCommGrpCat.{u+1}
#synth (J.{u} p).WEqualsLocallyBijective AddCommGrpCat.{u+1}
#synth EnoughInjectives (Sheaf (J.{u} p) AddCommGrpCat.{u+1})
#synth HasPullbacks (QCQSCharPScheme.{u} p)
instance : HasPullbacks (Big.{u} p) :=
  Adjunction.hasLimitsOfShape_of_equivalence (ULiftHom.equiv (C := QCQSCharPScheme.{u} p)).inverse
instance : HasExt.{u+1} (Sheaf (J.{u} p) AddCommGrpCat.{u+1}) := hasExt_of_enoughInjectives _
instance (X : Big.{u} p) : HasFiniteProducts (Over X) := by
  have := Over.ConstructProducts.over_binaryProduct_of_pullback (B := X)
  have := Over.over_hasTerminal X
  exact hasFiniteProducts_of_has_binary_and_terminal
example (X : Big.{u} p) : HasSheafify ((J.{u} p).over X) AddCommGrpCat.{u+1} := inferInstance
example (X : Big.{u} p) : EnoughInjectives (Sheaf ((J.{u} p).over X) AddCommGrpCat.{u+1}) := inferInstance

variable [Fact p.Prime]

/-- the perfected structure presheaf -/
def OPerf : (Big.{u} p)ᵒᵖ ⥤ AddCommGrpCat.{u+1} :=
  (ULiftHom.equiv (C := QCQSCharPScheme.{u} p)).inverse.op ⋙ (QCQSCharPScheme.perfection.{u} p).op ⋙
    Scheme.Γ ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u+1}

theorem isSheaf : Presheaf.IsSheaf (J.{u} p) (OPerf.{u} p) := sorry

def FPerf : Sheaf (J.{u} p) AddCommGrpCat.{u+1} := ⟨OPerf p, isSheaf p⟩

theorem target (X : QCQSCharPScheme.{u} p) [IsAffine X.obj] (n : ℕ) :
    Subsingleton ((FPerf.{u} p).H' (n + 1) (ULiftHom.objUp X)) := sorry

end
