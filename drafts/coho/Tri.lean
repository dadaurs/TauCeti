module
public import Mathlib
@[expose] public section

open CategoryTheory Limits Pretriangulated DerivedCategory Triangulated

universe w v u

namespace TauCeti

section
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If there are no maps `T.obj₁⟦1⟧ ⟶ T'.obj₃`, maps between the first two edges of distinguished
triangles are compatible with the connecting maps. -/
lemma mor₃_comp_of_subsingleton {T T' : Triangle C} (hT : T ∈ distTriang C)
    (hT' : T' ∈ distTriang C) (hz : Subsingleton (T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₃))
    (a : T.obj₁ ⟶ T'.obj₁) (b : T.obj₂ ⟶ T'.obj₂) (c : T.obj₃ ⟶ T'.obj₃)
    (h₁ : T.mor₁ ≫ b = a ≫ T'.mor₁) (h₂ : T.mor₂ ≫ c = b ≫ T'.mor₂) :
    T.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T'.mor₃ := by
  obtain ⟨c', h₂', h₃⟩ := complete_distinguished_triangle_morphism T T' hT hT' a b h₁
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ T hT (c - c') (by rw [Preadditive.comp_sub, h₂, h₂', sub_self])
  rw [Subsingleton.elim k 0, comp_zero, sub_eq_zero] at hk
  rw [h₃, hk]
end

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- **Recognition of a triangle on an object in degree zero.** -/
theorem existsUnique_distinguished (A : C) {B D : DerivedCategory C}
    (u : (singleFunctor C 0).obj A ⟶ B) (v : B ⟶ D) [B.IsGE 0] [D.IsGE 0] (huv : u ≫ v = 0)
    (hmono : Mono ((homologyFunctor C 0).map u))
    (hex : (ShortComplex.mk ((homologyFunctor C 0).map u) ((homologyFunctor C 0).map v)
      (by rw [← Functor.map_comp, huv, Functor.map_zero])).Exact)
    (hepi : Epi ((homologyFunctor C 0).map v))
    (hiso : ∀ n : ℤ, 0 < n → IsIso ((homologyFunctor C n).map v)) :
    ∃! w : D ⟶ ((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧,
      Triangle.mk u v w ∈ distTriang (DerivedCategory C) := by
  have hA (n : ℤ) (hn : n ≠ 0) : IsZero ((homologyFunctor C n).obj ((singleFunctor C 0).obj A)) := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact isZero_of_isGE _ 0 n h
    · exact isZero_of_isLE _ 0 n h
  refine existsUnique_of_exists_of_unique ?_ fun w w' hw hw' ↦ ?_
  · obtain ⟨T, g, δ, hT⟩ := distinguished_cocone_triangle u
    obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₂ _ hT v huv
    change v = g ≫ φ at hφ
    suffices IsIso φ by
      refine ⟨inv φ ≫ δ, isomorphic_distinguished _ hT _ (Iso.symm ?_)⟩
      exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso φ) (by simp) (by simp [hφ]) (by simp)
    have huvn (n : ℤ) : (homologyFunctor C n).map u ≫ (homologyFunctor C n).map v = 0 := by
      rw [← Functor.map_comp, huv, Functor.map_zero]
    have hun (n : ℤ) (hn : n ≠ 0) : (homologyFunctor C n).map u = 0 := (hA n hn).eq_of_src _ _
    have hvmono (n : ℤ) (hn : n ≠ 0) : Mono ((homologyFunctor C n).map v) := by
      rcases lt_or_gt_of_ne hn with h | h
      · exact mono_of_source_iso_zero _ (isZero_of_isGE B 0 n h).isoZero
      · have := hiso n h; infer_instance
    have hvepi (n : ℤ) : Epi ((homologyFunctor C n).map v) := by
      rcases lt_trichotomy n 0 with h | rfl | h
      · exact epi_of_target_iso_zero _ (isZero_of_isGE D 0 n h).isoZero
      · exact hepi
      · have := hiso n h; infer_instance
    have hexn (n : ℤ) : (ShortComplex.mk _ _ (huvn n)).Exact := by
      rcases eq_or_ne n 0 with rfl | hn
      · exact hex
      · exact (ShortComplex.exact_iff_mono _ (hun n hn)).mpr (hvmono n hn)
    rw [DerivedCategory.isIso_iff]
    intro n
    have hφn : (homologyFunctor C n).map v =
        (homologyFunctor C n).map g ≫ (homologyFunctor C n).map φ := by
      rw [← Functor.map_comp, ← hφ]
    have hug : (homologyFunctor C n).map u ≫ (homologyFunctor C n).map g = 0 := by
      rw [← Functor.map_comp, show u ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ hT,
        Functor.map_zero]
    have hep : Epi ((homologyFunctor C n).map g) := by
      refine (HomologySequence.epi_homologyMap_mor₂_iff _ hT n (n + 1)).mpr
        ((HomologySequence.mono_homologyMap_mor₁_iff _ hT n (n + 1)).mp ?_)
      rcases eq_or_ne (n + 1) 0 with h | h
      · rw [h]; exact hmono
      · exact mono_of_source_iso_zero _ (hA _ h).isoZero
    have hepi' : Epi ((homologyFunctor C n).map φ) := by
      have := hvepi n
      exact epi_of_epi_fac hφn.symm
    have hmono' : Mono ((homologyFunctor C n).map φ) := by
      refine Preadditive.mono_of_cancel_zero _ fun {Z} k hk ↦ ?_
      obtain ⟨Z₁, π, _, y, hy⟩ := surjective_up_to_refinements_of_epi
        ((homologyFunctor C n).map g) k
      obtain ⟨Z₂, π', _, z, hz⟩ := (hexn n).exact_up_to_refinements y (by
        change y ≫ (homologyFunctor C n).map v = 0
        rw [hφn, ← Category.assoc, ← hy, Category.assoc, hk, comp_zero])
      change π' ≫ y = z ≫ (homologyFunctor C n).map u at hz
      rw [← cancel_epi π, ← cancel_epi π', hy, ← Category.assoc, hz, Category.assoc, hug]
      simp
    exact isIso_of_mono_of_epi _
  · have := mor₃_comp_of_subsingleton hw hw' ⟨fun k k' ↦ ?_⟩ (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp)
    · simpa using this
    · have h0 (k : ((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧ ⟶ D) : k = 0 := by
        have : (((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧).IsLE (-1) :=
          TStructure.t.isLE_shift _ 0 1 (-1) (by lia)
        exact TStructure.t.zero k (-1) 0 (by lia)
      exact (h0 k).trans (h0 k').symm

end TauCeti

#print axioms TauCeti.existsUnique_distinguished
