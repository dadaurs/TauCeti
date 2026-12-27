/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Join
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator

/-!
# Colimits in slices

Let `p : K ⟶ C` be a diagram in a simplicial set. A cocone in the slice `C_{/p}` whose image in `C`
is a colimit cocone is a colimit cocone (`SSet.slice.isColimit_of_isColimit_map`), and every colimit
cocone in `C` under the image of a diagram of `C_{/p}` lifts to a colimit cocone
(`SSet.slice.exists_isColimit`). Hence `C_{/p}` has all colimits of size `w` when `C` does
(`SSet.slice.hasColimitsOfSize`), and the projection to `C` preserves them
(`SSet.slice.preservesColimitsOfSize_π`). When `C` is a quasicategory the lift can be chosen with any
prescribed apex over the apex in `C`, after changing the lift of the diagram
(`SSet.slice.exists_isColimit_of_π_app_eq`).

A family of cocones in the slice, indexed by `M`, is by associativity of the join a family of
cocones in `C` indexed by `M ⋆ K`, so both extension problems are solved by the lifting property of
the colimit cocone in `C`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.2.13.8.
-/

public section

universe w u

open CategoryTheory MorphismProperty Simplicial

namespace SSet

variable {C K L : SSet.{u}}

namespace coslice

/-- A colimit cocone `v : L ⋆ Δ[0] ⟶ C` under `q` solves extension problems for families of
cocones: a family `f` of cocones under `v` indexed by `M` extends to `N ⊇ M` with prescribed
restriction `g` to cocones under `q`. -/
lemma IsColimit.exists_extension {q : L ⟶ C} {c : (coslice q) _⦋0⦌} (hc : IsColimit q c)
    {v : join L Δ[0] ⟶ C} (hv : (objEquiv c).val = v) {M N : SSet.{u}} (j : M ⟶ N) [Mono j]
    (f : join (join L Δ[0]) M ⟶ C) (hf : join.inl _ _ ≫ f = v)
    (g : join L N ⟶ C) (hg : join.inl _ _ ≫ g = q)
    (h : join.map (join.inl _ _) (𝟙 M) ≫ f = join.map (𝟙 L) j ≫ g) :
    ∃ e : join (join L Δ[0]) N ⟶ C, join.map (𝟙 _) j ≫ e = f ∧
      join.map (join.inl _ _) (𝟙 N) ≫ e = g := by
  subst hv
  have := (isColimit_iff_rlp_map_inl c).1 hc j (monomorphisms.infer_property j)
  have hq : join.inl _ _ ≫ (objEquiv c).val ≫ 𝟙 C = q := by
    rw [Category.comp_id, (objEquiv c).property]
  have sq : CommSq (homEquiv.symm ⟨f, hf⟩) j (map (join.inl _ _) (𝟙 C) hq)
    (homEquiv.symm ⟨g, hg⟩) := ⟨hom_ext (by
      rw [homEquiv_comp_map_coe, homEquiv_comp_coe, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Category.comp_id, h])⟩
  refine ⟨(homEquiv sq.lift).val, ?_, ?_⟩
  · rw [← homEquiv_comp_coe, sq.fac_left, Equiv.apply_symm_apply]
  · rw [← Category.comp_id (homEquiv sq.lift).val, ← homEquiv_comp_map_coe _ _ _ hq, sq.fac_right,
      Equiv.apply_symm_apply]

/-- A cocone with the extension property for families of cocones is a colimit cocone. -/
lemma isColimit_of_exists_extension {q : L ⟶ C} (c : (coslice q) _⦋0⦌)
    (h : ∀ ⦃M N : SSet.{u}⦄ (j : M ⟶ N) [Mono j] (f : join (join L Δ[0]) M ⟶ C),
      join.inl _ _ ≫ f = (objEquiv c).val → ∀ g : join L N ⟶ C, join.inl _ _ ≫ g = q →
        join.map (join.inl _ _) (𝟙 M) ≫ f = join.map (𝟙 L) j ≫ g →
        ∃ e : join (join L Δ[0]) N ⟶ C, join.map (𝟙 _) j ≫ e = f ∧
          join.map (join.inl _ _) (𝟙 N) ≫ e = g) : IsColimit q c := by
  rw [isColimit_iff_rlp_map_inl]
  intro M N j hj
  have : Mono j := (monomorphisms.iff j).1 hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨e, he, he'⟩ := h j (homEquiv a).val (homEquiv a).property (homEquiv b).val
    (homEquiv b).property (by
      have := congrArg (fun F ↦ (homEquiv F).val) sq.w
      rwa [homEquiv_comp_map_coe, homEquiv_comp_coe, Category.comp_id] at this)
  have hv : join.inl _ _ ≫ e = (objEquiv c).val := by
    rw [← (homEquiv a).property, ← he, join.inl_map_assoc, Category.id_comp]
  refine ⟨⟨⟨homEquiv.symm ⟨e, hv⟩, hom_ext ?_, hom_ext ?_⟩⟩⟩
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, he]
  · rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id, he']

end coslice

namespace slice

open coslice (IsColimit)

variable {p : K ⟶ C}

/-- **A cocone in a slice whose image is a colimit cocone is a colimit cocone.** -/
theorem isColimit_of_isColimit_map {q : L ⟶ slice p} (c : (coslice q) _⦋0⦌)
    (hc : IsColimit (q ≫ π p) ((coslice.map (𝟙 L) (π p) (Category.id_comp _)).app _ c)) :
    IsColimit q c := by
  refine coslice.isColimit_of_exists_extension c fun M N j _ f hf g hg h ↦ ?_
  let v := (coslice.objEquiv c).val
  obtain ⟨e, he, he'⟩ := hc.exists_extension (v := v ≫ π p)
    (by rw [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp]) (join.map j (𝟙 K))
    ((join.associator _ _ _).inv ≫ (homEquiv f).val)
    (by rw [join.inl_associator_inv_assoc, ← comp_π, reassoc_of% hf])
    ((join.associator _ _ _).inv ≫ (homEquiv g).val)
    (by rw [join.inl_associator_inv_assoc, ← comp_π, reassoc_of% hg]) (by
      have := congrArg (fun F ↦ (homEquiv F).val) h
      rw [homEquiv_comp_coe, homEquiv_comp_coe] at this
      rw [join.map_associator_inv_assoc, ← this, ← join.map_associator_inv_assoc, join.map_id])
  have hp : join.inr _ _ ≫ (join.associator _ _ _).hom ≫ e = p := by
    rw [← (homEquiv f).property, ← Iso.hom_inv_id_assoc (join.associator _ _ _) (homEquiv f).val,
      ← he, join.inr_associator_hom_assoc, join.inr_associator_hom_assoc, join.inr_map_assoc,
      join.inr_map_assoc, Category.id_comp]
  refine ⟨homEquiv.symm ⟨_, hp⟩, hom_ext ?_, hom_ext ?_⟩
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, join.map_associator_hom_assoc, he,
      Iso.hom_inv_id_assoc]
  · rw [homEquiv_comp_coe, Equiv.apply_symm_apply, join.map_associator_hom_assoc, join.map_id, he',
      Iso.hom_inv_id_assoc]

/-- **Lifting colimit cocones to a slice.** A colimit cocone in `C` under the image of a diagram of
`C_{/p}` is the image of a colimit cocone. -/
theorem exists_isColimit (q : L ⟶ slice p) (c : (coslice (q ≫ π p)) _⦋0⦌)
    (hc : IsColimit (q ≫ π p) c) :
    ∃ c' : (coslice q) _⦋0⦌, IsColimit q c' ∧
      (coslice.map (𝟙 L) (π p) (Category.id_comp _)).app _ c' = c := by
  have hinl {X : SSet.{u}} : IsIso (join.inl X (∂Δ[0] : SSet.{u})) :=
    join.isIso_inl not_nonempty_boundary_zero
  let i : (∂Δ[0] : SSet.{u}) ⟶ K := (isInitialOfNotNonempty not_nonempty_boundary_zero).to K
  have : Mono i := (NatTrans.mono_iff_mono_app _).2 fun n ↦ (CategoryTheory.mono_iff_injective _).2
    fun x ↦ (not_nonempty_boundary_zero ⟨(∂Δ[0] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ n.unop 0).op x⟩).elim
  obtain ⟨e, he, he'⟩ := hc.exists_extension rfl i (inv (join.inl _ _) ≫ (coslice.objEquiv c).val)
    (IsIso.hom_inv_id_assoc _ _) (homEquiv q).val (by rw [← comp_π]) (by
      rw [← cancel_epi (join.inl _ _), join.inl_map_assoc, IsIso.hom_inv_id_assoc,
        join.inl_map_assoc, Category.id_comp, (coslice.objEquiv c).property, comp_π])
  have hp : join.inr _ _ ≫ e = p := by
    rw [← (homEquiv q).property, ← he', join.inr_map_assoc, Category.id_comp]
  have hq : join.inl _ _ ≫ homEquiv.symm ⟨e, hp⟩ = q := hom_ext (by
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, he'])
  let c' : (coslice q) _⦋0⦌ := coslice.objEquiv.symm ⟨_, hq⟩
  have hc' : (coslice.map (𝟙 L) (π p) (Category.id_comp _)).app _ c' = c := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      comp_π, Equiv.apply_symm_apply, ← IsIso.hom_inv_id_assoc (join.inl _ (∂Δ[0] : SSet.{u}))
        (coslice.objEquiv c).val, ← he, join.inl_map_assoc, Category.id_comp]
  exact ⟨c', isColimit_of_isColimit_map c' (hc' ▸ hc), hc'⟩

/-- **Lifting colimit cocones with prescribed apex.** Let `C` be a quasicategory and `c` a colimit
cocone in `C`. Every vertex of `C_{/p}` over the apex of `c` is the apex of a colimit cocone under a
lift of the diagram. -/
theorem exists_isColimit_of_π_app_eq [C.Quasicategory] {r : L ⟶ C} {c : (coslice r) _⦋0⦌}
    (hc : IsColimit r c) (x : (slice p) _⦋0⦌) (hx : (π p).app _ x = (coslice.π r).app _ c) :
    ∃ (q : L ⟶ slice p) (c' : (coslice q) _⦋0⦌), q ≫ π p = r ∧ IsColimit q c' ∧
      (coslice.π q).app _ c' = x := by
  have := (join.rightAnodyneExtensions_inr L).hasLiftingProperty (π p)
  have sq : CommSq (const x) (join.inr L Δ[0]) (π p) (coslice.objEquiv c).val := ⟨by
    apply yonedaEquiv.injective
    rw [const_comp, hx, yonedaEquiv_const, coslice.π_app]⟩
  let c' : (coslice (join.inl _ _ ≫ sq.lift)) _⦋0⦌ := coslice.objEquiv.symm ⟨sq.lift, rfl⟩
  refine ⟨_, c', by rw [Category.assoc, sq.fac_right, (coslice.objEquiv c).property],
    isColimit_of_isColimit_map c' ?_, ?_⟩
  · refine (coslice.isColimit_iff_of_val_eq ?_).1 hc
    rw [coslice.objEquiv_map_app_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      sq.fac_right]
  · rw [coslice.π_app, Equiv.apply_symm_apply, sq.fac_left, yonedaEquiv_const]

/-- The slice `C_{/p}` has all colimits of size `w` if `C` does. -/
instance hasColimitsOfSize {C K : SSet.{max w u}} [HasColimitsOfSize.{w, u} C] (p : K ⟶ C) :
    HasColimitsOfSize.{w, u} (slice p) where
  exists_isColimit _ q := by
    obtain ⟨c, hc⟩ := HasColimitsOfSize.exists_isColimit (q ≫ π p)
    obtain ⟨c', hc', -⟩ := exists_isColimit q c hc
    exact ⟨c', hc'⟩

/-- The projection `C_{/p} ⟶ C` preserves all colimits of size `w` if `C` has them. -/
instance preservesColimitsOfSize_π {C K : SSet.{max w u}} [C.Quasicategory]
    [HasColimitsOfSize.{w, u} C] (p : K ⟶ C) : PreservesColimitsOfSize.{w, u} (π p) where
  isColimit_map _ q r h c hc := by
    obtain rfl : q ≫ π p = r := by simpa using h
    obtain ⟨d, hd⟩ := HasColimitsOfSize.exists_isColimit (q ≫ π p)
    obtain ⟨c', hc', rfl⟩ := exists_isColimit q d hd
    obtain ⟨e⟩ := hc.nonempty_edge c'
    rw [coslice.isColimit_iff] at hd ⊢
    exact ((hc.isEquivalence hc' e).map _).isInitialVertex_iff.2 hd

end slice

end SSet
