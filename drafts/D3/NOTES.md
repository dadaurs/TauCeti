# D3 plan (files) [session 2]
1 Algebra/Homology/Monoidal/Tensor/MonoidalFunctor.lean : (F.mapHomologicalComplex (.up Z)).Monoidal/.Braided (draft F1.lean, status unknown)
2 .../KFlat/LeftDerivedTensor/Monoidal/LeftDerivedFunctor.lean: G with α : Q ⋙ G ⟶ mapF ⋙ Q iso on K-flats, F preserves K-flats => G.Braided, α.IsMonoidal
3 Algebra/Homology/ModuleCat/KFlat/DerivedExtendScalars/{Triangulated,Monoidal,...}: derivedExtendScalars f CommShift := leftAdjointCommShift, triangulated, Braided; unit lemma (= single.map (ε res)); iso G ⋙ R ≅ tensorLeft (R 1)
4 CategoryTheory/Monoidal/TensorPow/MapLift.lean : F.map (tensorPowLift); index preserved by monoidal functors; index mult. for composites through adj.homEquiv (η G)
5 CategoryTheory/Triangulated/ThickTensor/Adjunction.lean: ideal(R 1) = thick closure of image of R, transitivity
6 application to D(A)
NOTE: tree file TensorPow/LaxMonoidalFunctor.lean is branch-only: do not import.
A1.lean = file 1, COMPILES (only polish left). 
Decisions: e : G ⋙ R ≅ tensorRight B is the only hypothesis for ideals; K-flat preservation via Functor.isKFlat_mapHomologicalComplex_obj_of_projectionFormula (main) with G=extendScalars, L=restrictScalars and bifunctor iso from ModuleCat.extendScalarsCompTensorLeftIso + braiding.
Unit map: derivedRestrictScalarsUnit f : 1 ⟶ res(1) in D(A), = single.map (ε res); = adj.homEquiv (η G).
FILE 1 in tree: TauCeti/Algebra/Homology/Monoidal/Tensor/MonoidalFunctor.lean (A1). DONE
FILE 2 in tree: .../KFlat/LeftDerivedTensor/Monoidal/LeftDerivedFunctor.lean (A2): Functor.leftDerivedMonoidal/Braided F hF α hα, isMonoidal_leftDerivedMonoidal. DONE
