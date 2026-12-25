import TauCeti.AlgebraicGeometry.LineBundle.Perfection.AugmentedBaseLocus
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
universe u
variable {B X : Scheme.{u}} {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [IsNoetherianRing R]
theorem isSemiample_old (f : X ⟶ Spec (.of R)) [IsProper f] (hX : (p : Γ(X, ⊤)) = 0)
    (hB : (p : Γ(B, ⊤)) = 0) (i : B ⟶ X) [IsClosedImmersion i]
    {l : LineBundleClass (X.perfection p hX)}
    (hl : l.augmentedBaseLocus ⊆ X.fromPerfection p hX ⁻¹' Set.range i) :
    (pullback (i.perfection p hB hX) l).IsSemiample ↔ l.IsSemiample :=
  isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset f hB hl
set_option pp.explicit false
#check @extendsSectionsUpToPowers_fromPerfection
#check @isSemiample_pullback_fromPerfection_iff
#check @augmentedBaseLocus_eq_preimage_of_pullback_fromPerfection_eq_pow
#check @isSemiample_pullback_perfection_iff_of_augmentedBaseLocus_subset
#check @IsSemiample.surjective_pullbackSections_perfection_of_augmentedBaseLocus_subset
#print axioms isSemiample_old
