/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-!
# Coherence of the comparison for composites of functors on homotopy categories

For composable additive functors `F` and `G`, Mathlib's
`CategoryTheory.Functor.mapHomotopyCategoryCompIso` identifies
`F.mapHomotopyCategory c ⋙ G.mapHomotopyCategory c` with `(F ⋙ G).mapHomotopyCategory c`. This
file shows that these isomorphisms are natural in `G`
(`CategoryTheory.Functor.mapHomotopyCategoryCompIso_hom_naturality_right`) and associative
(`CategoryTheory.Functor.mapHomotopyCategoryCompIso_hom_app_comp`). The corresponding statements
for derived functors of composites are deduced from these.
-/

public section

namespace CategoryTheory.Functor

variable {ι : Type*} (c : ComplexShape ι) {V W W' W'' : Type*} [Category* V] [Category* W]
  [Category* W'] [Category* W''] [Preadditive V] [Preadditive W] [Preadditive W']
  [Preadditive W''] (F : V ⥤ W) [F.Additive]

/-- The isomorphisms `G(F(K)) ≅ (F ⋙ G)(K)` in the homotopy category are natural in `G`. -/
@[reassoc]
lemma mapHomotopyCategoryCompIso_hom_naturality_right {G G' : W ⥤ W'} [G.Additive]
    [G'.Additive] (β : G ⟶ G') :
    whiskerLeft (F.mapHomotopyCategory c) (NatTrans.mapHomotopyCategory β c) ≫
        (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G')) c).hom =
      (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).hom ≫
        NatTrans.mapHomotopyCategory (whiskerLeft F β) c := by
  ext K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h : (NatTrans.mapHomologicalComplex β c).app ((F.mapHomologicalComplex c).obj K) ≫
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G')) c).hom.app K =
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K ≫
        (NatTrans.mapHomologicalComplex (whiskerLeft F β) c).app K := by
    ext n
    simp
  -- on the class of a complex, all morphisms are by definition classes of morphisms of complexes
  exact (HomotopyCategory.quotient W' c).congr_map h

/-- The isomorphisms `G(F(K)) ≅ (F ⋙ G)(K)` in the homotopy category are associative: the two
ways to compose them to an isomorphism `H(G(F(K))) ≅ (F ⋙ G ⋙ H)(K)` agree. -/
@[reassoc]
lemma mapHomotopyCategoryCompIso_hom_app_comp (G : W ⥤ W') [G.Additive] (H : W' ⥤ W'')
    [H.Additive] (K : HomotopyCategory V c) :
    (mapHomotopyCategoryCompIso (Iso.refl (G ⋙ H)) c).hom.app ((F.mapHomotopyCategory c).obj K) ≫
        (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G ⋙ H)) c).hom.app K =
      (H.mapHomotopyCategory c).map
          ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) c).hom.app K) ≫
        (mapHomotopyCategoryCompIso (Iso.refl ((F ⋙ G) ⋙ H)) c).hom.app K := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  have h : (mapHomologicalComplexCompIso (Iso.refl (G ⋙ H)) c).hom.app
        ((F.mapHomologicalComplex c).obj K) ≫
      (mapHomologicalComplexCompIso (Iso.refl (F ⋙ G ⋙ H)) c).hom.app K =
      (H.mapHomologicalComplex c).map
          ((mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).hom.app K) ≫
        (mapHomologicalComplexCompIso (Iso.refl ((F ⋙ G) ⋙ H)) c).hom.app K := by
    ext n
    simp
  -- on the class of a complex, all morphisms are by definition classes of morphisms of complexes
  exact (HomotopyCategory.quotient W'' c).congr_map h

end CategoryTheory.Functor
