p='src/P8a/ProjectiveSpace.lean'; s=open(p).read()
s=s.replace('''  let c : F ⟶ perfectPoints p (Spec (.of (Fp.{u} p))) :=
''','''  -- There is a unique map from `F` to the functor of points of `Spec 𝔽_p`.
  have (A : PerfAlg.{u} p) : Subsingleton ((perfectPoints p (Spec (.of (Fp.{u} p)))).obj A) :=
    Scheme.subsingleton_hom_spec_zmod
  let c : F ⟶ perfectPoints p (Spec (.of (Fp.{u} p))) :=
''')
s=s.replace('''  exact Proj.isAmple_twistingSheaf MvPol''','''  have := QuasiCompact.compactSpace_of_compactSpace
    (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule I (Fp.{u} p)))
  exact Proj.isAmple_twistingSheaf MvPol''')
s=s.replace("import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample\n","import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper\nimport TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample\n")
open(p,'w').write(s)
