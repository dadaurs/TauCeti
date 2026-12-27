/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Orthogonality
public import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory
public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.LocallySmall
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Comma
import TauCeti.AlgebraicTopology.Quasicategory.RightKanExtension.IdVertex
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PrecompositionFiber
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Detection

/-!
# Comparing a colimit with a colimit in a full subcategory

Let `S` be a full subcategory of a quasicategory `C` and `p : K ⟶ S` a diagram. Let `c` be a colimit
cocone of `p` in `C`, let `d` be a colimit cocone of `p` in `S`, and let `u : c ⟶ d` be a morphism
of cocones in `C`. The edge underlying `u` need not be an equivalence, but every object `z` of `S`
sees it as one: the map `Hom(d, z) ⟶ Hom(c, z)` is a weak homotopy equivalence, since both sides
classify the cocones on `p` with apex `z`.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 4.2.4.4 and 5.5.1.1.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

variable {C K : SSet.{u}} [Quasicategory C]

/-- **A colimit and a colimit in a full subcategory have the same maps to the full subcategory.**
Let `c` be a colimit cocone in `C` of a diagram `p` in the full subcategory `S` on `P`, let `d` be a
colimit cocone of `p` in `S`, and let `u` be a morphism of cocones from `c` to `d` with underlying
edge `e`. Then precomposition with `e` is a weak homotopy equivalence on mapping spaces to objects
of `S`. -/
theorem isWeakHomotopyEquivalence_precomp_of_isColimit_fullEnhancedSubcategory
    {P : C _⦋0⦌ → Prop} (p : K ⟶ (C.fullEnhancedSubcategory P : SSet)) {q : K ⟶ C}
    (h : 𝟙 K ≫ p ≫ (C.fullEnhancedSubcategory P).ι = q) {c : (coslice q) _⦋0⦌}
    (hc : coslice.IsColimit q c) {d : (coslice p) _⦋0⦌} (hd : coslice.IsColimit p d)
    (u : Edge c ((coslice.map (𝟙 K) (C.fullEnhancedSubcategory P).ι h).app _ d))
    {x y : C _⦋0⦌} (e : Edge x y) (he : (coslice.π q).app _ u.edge = e.edge) {z : C _⦋0⦌}
    (hz : P z) : IsWeakHomotopyEquivalence (rightMappingSpace.precomp z e) := by
  subst h
  let i := (C.fullEnhancedSubcategory P).ι
  let q := 𝟙 K ≫ p ≫ i
  let y' := (coslice.π p).app _ d
  have hx : (coslice.π q).app _ c = x := by
    rw [← u.src_eq, SSet.δ_naturality_apply, he, e.src_eq]
  have hd' : (coslice.π q).app _ ((coslice.map (𝟙 K) i rfl).app _ d) = i.app _ y' := by
    rw [← NatTrans.comp_app_apply, coslice.map_π, NatTrans.comp_app_apply]
  have hy : i.app _ y' = y := by
    rw [← hd', ← u.tgt_eq, SSet.δ_naturality_apply, he, e.tgt_eq]
  subst hy
  -- The map of left fibrations over `C` which sends the identity of `y` to the cocone `d`.
  have := (coslice.isInitialVertex_idVertex (i.app _ y')).leftAnodyneExtensions_const
    |>.hasLiftingProperty (coslice.π q)
  have sq : CommSq (const ((coslice.map (𝟙 K) i rfl).app _ d) : Δ[0] ⟶ coslice q)
      (const (coslice.idVertex (i.app _ y'))) (coslice.π q) (coslice.π _) :=
    ⟨by rw [const_comp, const_comp, hd', coslice.π_app_idVertex]⟩
  have hk : sq.lift.app _ (coslice.idVertex (i.app _ y')) = (coslice.map (𝟙 K) i rfl).app _ d := by
    have h := congrArg (fun l ↦ yonedaEquiv l) sq.fac_left
    simpa only [const_comp, yonedaEquiv_const] using h
  refine (rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_fiber_map z sq.lift sq.fac_right
    hx (coslice.π_app_idVertex _) ((coslice.isColimit_iff _).1 hc)
    (coslice.isInitialVertex_idVertex _) (u.ofEq rfl hk.symm) e
    ((congrArg _ (Edge.ofEq_edge _ _ _)).trans he)).2 ?_
  -- Its restriction to `S` sends an initial vertex to an initial vertex.
  have sq₁ := coslice.isPullback_map_fullEnhancedSubcategory_ι P p rfl
  have h₀ : 𝟙 _ ≫ (const y' : Δ[0] ⟶ _) ≫ i = const (i.app _ y') :=
    (Category.id_comp _).trans (const_comp _ _)
  have sq₂ := coslice.isPullback_map_fullEnhancedSubcategory_ι P (const y') h₀
  let k := sq₁.lift (coslice.map (𝟙 _) i h₀ ≫ sq.lift) (coslice.π (const y'))
    (by rw [Category.assoc, sq.fac_right]; exact coslice.map_π _ _ _)
  have hk' : k.app _ (coslice.idVertex y') = d := by
    have hi : Mono (coslice.map (𝟙 K) i rfl : coslice p ⟶ coslice q) :=
      (monomorphisms SSet).of_isPullback sq₁.flip (inferInstanceAs (Mono (Subcomplex.ι _)))
    refine (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hi _) ?_
    rw [← NatTrans.comp_app_apply, sq₁.lift_fst, NatTrans.comp_app_apply,
      coslice.map_app_idVertex i rfl, hk]
  refine (fiber.isWeakHomotopyEquivalence_map_iff_of_isPullback sq.lift sq.fac_right sq₂ sq₁ k
    (sq₁.lift_snd _ _ _) (sq₁.lift_fst _ _ _)
    ⟨z, (mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 hz⟩).2 ?_
  exact (rightMappingSpace.isWeakHomotopyEquivalence_precomp_iff_fiber_map _ k (sq₁.lift_snd _ _ _)
    rfl (coslice.π_app_idVertex _) ((coslice.isColimit_iff _).1 hd)
    (coslice.isInitialVertex_idVertex _)
    ((Edge.id d).ofEq rfl hk'.symm) (Edge.id y')
    ((congrArg _ (Edge.ofEq_edge _ _ _)).trans
      (congrArg Edge.edge (Edge.map_id d (coslice.π p))))).1
      (rightMappingSpace.isWeakHomotopyEquivalence_precomp _ (Edge.isEquivalence_id _))

end SSet
