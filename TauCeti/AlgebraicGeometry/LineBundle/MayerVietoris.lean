/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Gluing sections of a line bundle on two pieces

Let `Z` be a scheme covered by two pieces `f : X ⟶ Z` and `g : Y ⟶ Z` with overlap `W`, in the sense
that a function on an open of `Z` is the same as a function on its preimage in `X` and one on its
preimage in `Y` with the same pullback to `W`. The main example is the union `V(I ⊓ J)` of two
closed subschemes `V(I)` and `V(J)`, with overlap `V(I ⊔ J)`
(`AlgebraicGeometry.Scheme.IdealSheafData.isPullback_app_inclusion`). Then the global sections of a
line bundle `L` on `Z` are the pairs of sections of its pullbacks to `X` and `Y` that agree on `W`.

## Main results

* `CategoryTheory.CommSq.pullbackSections_ext`: a section of `L` is determined by its pullbacks to
  `X` and `Y`.
* `CategoryTheory.CommSq.exists_pullbackSections_eq`: compatible sections on `X` and `Y` come from a
  section of `L`.

## References

* D. Ferrand, *Conducteur, descente et pincement*, Bull. Soc. Math. France 131 (2003), Théorème 2.2,
  for flat modules over a fibre product of rings.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TopologicalSpace

universe u

namespace CategoryTheory.CommSq

variable {W X Y Z : Scheme.{u}} {i : W ⟶ X} {j : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  (h : CommSq i j f g)
  (hp : ∀ U : Z.Opens, IsPullback (f.app U) (g.app U) (i.app (f ⁻¹ᵁ U))
    (j.appLE (g ⁻¹ᵁ U) (i ⁻¹ᵁ f ⁻¹ᵁ U) (h.preimage_preimage_eq U).le))
  {L : Z.Modules} [SheafOfModules.isInvertible Z L]

include h hp in
/-- **Sections are determined on two pieces.** Let `f : X ⟶ Z` and `g : Y ⟶ Z` be part of a
commutative square whose rings of functions form a pullback over every open of `Z`. Two sections of
a line bundle on `Z` agree if their pullbacks to `X` and to `Y` agree. -/
theorem pullbackSections_ext {U : Z.Opens} {s t : Γ(L, U)}
    (hf : f.pullbackSections L U s = f.pullbackSections L U t)
    (hg : g.pullbackSections L U s = g.pullbackSections L U t) : s = t := by
  refine TopCat.Presheaf.IsSheaf.section_ext L.isSheaf fun z hz ↦ ?_
  obtain ⟨V, e, hzV⟩ := exists_mem_trivialization L z
  let b := L.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op (trivializationGenerator L e)
  have hb : L.nonvanishingLocus b = V ⊓ U := by
    rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator, inf_eq_left]
    exact inf_le_left
  refine ⟨V ⊓ U, inf_le_right, ⟨hzV, hz⟩, ?_⟩
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus hb.ge
    (L.presheaf.map (homOfLE inf_le_right).op s)
  obtain ⟨a', ha'⟩ := surjective_smul_of_le_nonvanishingLocus hb.ge
    (L.presheaf.map (homOfLE inf_le_right).op t)
  dsimp only at ha ha'
  have key {T : Scheme.{u}} (k : T ⟶ Z)
      (hk : k.pullbackSections L U s = k.pullbackSections L U t) :
      k.app (V ⊓ U) a = k.app (V ⊓ U) a' := by
    refine injective_smul_of_le_nonvanishingLocus (s := k.pullbackSections L _ b)
      (by rw [Scheme.Hom.nonvanishingLocus_pullbackSections, hb]) ?_
    dsimp only
    rw [← map_smulₛₗ, ← map_smulₛₗ, ha, ha', ← Scheme.Hom.pullbackSections_restrict,
      ← Scheme.Hom.pullbackSections_restrict, hk]
  rw [← ha, ← ha', Limits.Types.ext_of_isPullback ((forget CommRingCat).map_isPullback (hp (V ⊓ U)))
    (key f hf) (key g hg)]

variable {s : Γ((Scheme.Modules.pullback f).obj L, ⊤)} {t : Γ((Scheme.Modules.pullback g).obj L, ⊤)}
  (hst : ((pullbackCompIsoOfCommSq h).hom.app L).app ⊤ (i.pullbackSections _ ⊤ s) =
    j.pullbackSections _ ⊤ t)

include h hp hst in
/-- Near every point of `Z`, compatible sections of the pullbacks of `L` to `X` and `Y` come from a
section of `L`. -/
private theorem exists_mem_pullbackSections_eq_map (z : Z) :
    ∃ (V : Z.Opens) (_ : z ∈ V) (r : Γ(L, V)),
      f.pullbackSections L V r =
        ((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE le_top).op s ∧
      g.pullbackSections L V r =
        ((Scheme.Modules.pullback g).obj L).presheaf.map (homOfLE le_top).op t := by
  obtain ⟨V, e, hzV⟩ := exists_mem_trivialization L z
  let b := trivializationGenerator L e
  have hb : L.nonvanishingLocus b = V := nonvanishingLocus_trivializationGenerator e
  -- On the preimages of `V`, `s` and `t` are multiples `a • f^* b` and `a' • g^* b`.
  obtain ⟨a, ha⟩ := surjective_smul_of_le_nonvanishingLocus (s := f.pullbackSections L V b)
    (by rw [Scheme.Hom.nonvanishingLocus_pullbackSections, hb])
    (((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE le_top).op s)
  obtain ⟨a', ha'⟩ := surjective_smul_of_le_nonvanishingLocus (s := g.pullbackSections L V b)
    (by rw [Scheme.Hom.nonvanishingLocus_pullbackSections, hb])
    (((Scheme.Modules.pullback g).obj L).presheaf.map (homOfLE le_top).op t)
  dsimp only at ha ha'
  -- The coordinates `a` and `a'` agree on `W`.
  have hO := (h.preimage_preimage_eq V).le
  let κ := (pullbackCompIsoOfCommSq h).hom.app L
  have hb' : κ.app (i ⁻¹ᵁ f ⁻¹ᵁ V) (i.pullbackSections _ _ (f.pullbackSections L V b)) =
      j.pullbackSectionsLE _ _ _ hO (g.pullbackSections L V b) := by
    simpa only [Scheme.Hom.pullbackSectionsLE_self] using
      pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE h L V _ le_rfl _ le_rfl _ le_rfl hO b
  have haa' : i.app (f ⁻¹ᵁ V) a = j.appLE (g ⁻¹ᵁ V) (i ⁻¹ᵁ f ⁻¹ᵁ V) hO a' := by
    refine injective_smul_of_le_nonvanishingLocus
      (s := j.pullbackSectionsLE _ _ _ hO (g.pullbackSections L V b)) ?_ ?_
    · rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
        Scheme.Hom.nonvanishingLocus_pullbackSections, hb]
      exact le_inf le_rfl hO
    · refine Eq.trans ?_ (map_smulₛₗ (j.pullbackSectionsLE _ _ _ hO) a' _)
      dsimp only
      rw [← hb', ← Hom.app_smul, ← map_smulₛₗ, ha, ← Scheme.Hom.pullbackSections_restrict, ha',
        Scheme.Hom.pullbackSectionsLE_map _ _ _ _ le_top]
      exact (κ.naturality_apply (homOfLE le_top) _).trans
        ((congrArg _ hst).trans (j.pullbackSectionsLE_apply _ _ _ le_top t).symm)
  obtain ⟨r, hr, hr'⟩ := Limits.Types.exists_of_isPullback
    ((forget CommRingCat).map_isPullback (hp V)) a a' haa'
  refine ⟨V, hzV, r • b, ?_, ?_⟩
  · rw [map_smulₛₗ, ← ha]
    exact congrArg (· • _) hr
  · rw [map_smulₛₗ, ← ha']
    exact congrArg (· • _) hr'

include h hp hst in
/-- **Sections of a line bundle glue on two pieces.** Consider a commutative square with corners
`W`, `X`, `Y` and `Z` whose rings of functions form a pullback over every open of `Z`, for instance
two closed subschemes, their intersection and their union. Let `L` be a line bundle on `Z`. Global
sections `s` and `t` of the pullbacks of `L` to `X` and `Y` which agree on `W` are the pullbacks of
a global section of `L`. It is unique by `CategoryTheory.CommSq.pullbackSections_ext`. -/
theorem exists_pullbackSections_eq :
    ∃ r : Γ(L, ⊤), f.pullbackSections L ⊤ r = s ∧ g.pullbackSections L ⊤ r = t := by
  choose V hV r hr hr' using h.exists_mem_pullbackSections_eq_map hp hst
  -- The local sections agree on overlaps, because their pullbacks to `X` and `Y` do.
  have hres {T : Scheme.{u}} {k : T ⟶ Z} {q : Γ((Scheme.Modules.pullback k).obj L, ⊤)}
      (hq : ∀ z, k.pullbackSections L (V z) (r z) =
        ((Scheme.Modules.pullback k).obj L).presheaf.map (homOfLE le_top).op q)
      {U : Z.Opens} {z : Z} (hU : U ⟶ V z) : k.pullbackSections L U (L.presheaf.map hU.op (r z)) =
        ((Scheme.Modules.pullback k).obj L).presheaf.map (homOfLE le_top).op q := by
    rw [← Scheme.Hom.pullbackSections_restrict, hq, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    -- Both sides restrict `q` along a morphism of opens with the same source and target.
    rfl
  obtain ⟨r₀, hr₀, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf Ab Z) V ⊤ (fun _ ↦ homOfLE le_top)
    (fun z _ ↦ Opens.mem_iSup.mpr ⟨z, hV z⟩) r fun x y ↦
      h.pullbackSections_ext hp ((hres hr _).trans (hres hr _).symm)
        ((hres hr' _).trans (hres hr' _).symm)
  have key {T : Scheme.{u}} (k : T ⟶ Z) (q : Γ((Scheme.Modules.pullback k).obj L, ⊤))
      (hq : ∀ z, k.pullbackSections L (V z) (r z) =
        ((Scheme.Modules.pullback k).obj L).presheaf.map (homOfLE le_top).op q) :
      k.pullbackSections L ⊤ r₀ = q := by
    refine TopCat.Presheaf.IsSheaf.section_ext ((Scheme.Modules.pullback k).obj L).isSheaf
      fun y _ ↦ ⟨k ⁻¹ᵁ V (k y), le_top, hV (k y), ?_⟩
    refine (k.pullbackSections_restrict _ _ (homOfLE le_top) r₀).trans ?_
    exact (congrArg _ (hr₀ (k y))).trans (hq _)
  exact ⟨r₀, key f s hr, key g t hr'⟩

end CategoryTheory.CommSq
