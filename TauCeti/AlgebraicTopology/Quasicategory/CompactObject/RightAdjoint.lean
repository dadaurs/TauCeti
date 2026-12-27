/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.Presentable
public import TauCeti.AlgebraicTopology.SimplicialSet.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.CompactObject.Density
import TauCeti.AlgebraicTopology.Quasicategory.Final.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.LeftKanExtension.PreservesColimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.LeftComma
import TauCeti.AlgebraicTopology.Quasicategory.Limit.TerminalVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex

/-!
# Representing objects computed on compact objects

Let `C` be a `κ`-accessible quasicategory with full subcategory `C^κ` of `κ`-compact objects, let
`G : C ⟶ D` be a functor to a quasicategory that preserves `κ`-filtered colimits, and let `d` be a
vertex of `D`. If the quasicategory `C^κ ×_D D_{/d}` is `κ`-filtered, up to a final map from a small
simplicial set, then `C ×_D D_{/d}` has a terminal vertex
(`SSet.IsCardinalAccessible.exists_isTerminalVertex_leftComma`). In other words, the presheaf
`c ↦ Hom_D(G c, d)` on `C` is representable. The representing object is the colimit of the diagram
`C^κ ×_D D_{/d} ⟶ C`.

For the proof, let `r` be this colimit. As `G` preserves it, the universal cocone extends to a
cocone in `C ×_D D_{/d}` with a vertex `z` over `r`. As the colimit is `κ`-filtered, the map
`C^κ ×_D D_{/d} ⟶ C^κ ×_C C_{/r}` is final, and it follows that the mapping spaces from the objects
over `C^κ` to `z` are contractible. Every object of `C ×_D D_{/d}` is a colimit of such objects.

## References

* J. Lurie, *Higher Topos Theory*, Propositions 5.3.5.10, 5.3.5.11 and 5.5.1.9.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe w u

namespace SSet

variable {C D S A E K : SSet.{u}} {κ : Cardinal.{w}}

/-- Let `j : S ⟶ E` be the base change of `i : A ⟶ C` along a right fibration `σ : E ⟶ C`, and let
`v` be a cocone in `E` under `j` with vertex `z`. If the induced map `S ⟶ A ×_C C_{/σ z}` is final,
then the mapping spaces from the vertices of `S` to `z` are contractible. -/
private lemma isWeaklyContractible_fiber_of_isFinal [Quasicategory C] [Quasicategory A]
    {s : S ⟶ A} {j : S ⟶ E} {i : A ⟶ C} {σ : E ⟶ C} (sq : IsPullback s j i σ) [RightFibration σ]
    {v : join S Δ[0] ⟶ E} (hv : join.inl _ _ ≫ v = j) {z : E _⦋0⦌} (hz : join.inr _ _ ≫ v = const z)
    (h₀ : join.inr _ _ ≫ v ≫ σ = const (σ.app _ z)) (h₁ : join.inl _ _ ≫ v ≫ σ = s ≫ i)
    (hf : IsFinal (leftComma.lift s (v ≫ σ) h₀ h₁)) (x : S _⦋0⦌) :
    IsWeaklyContractible (fiber (slice.π (const z : Δ[0] ⟶ E)) (j.app _ x) : SSet) := by
  have : Quasicategory E := quasicategory_of_innerFibration σ
  have : RightFibration s := .of_isPullback sq.flip
  have : Quasicategory S := quasicategory_of_innerFibration s
  let g : S ⟶ leftComma j z := leftComma.lift (𝟙 S) v hz (by rw [hv, Category.id_comp])
  have hg : g ≫ leftComma.π j z = 𝟙 S := leftComma.lift_π _ _ _ _
  have hgf : g ≫ leftComma.baseChange sq z = leftComma.lift s (v ≫ σ) h₀ h₁ := by
    apply leftComma.hom_ext
    · rw [Category.assoc, leftComma.baseChange_π, reassoc_of% hg, leftComma.lift_π]
    · have h := join.map_comp g (𝟙 Δ[0]) (leftComma.baseChange sq z) (𝟙 _)
      rw [Category.comp_id] at h
      rw [h, Category.assoc, leftComma.map_baseChange_coconeMap, leftComma.map_lift_coconeMap,
        leftComma.map_lift_coconeMap_assoc]
  have hπ : (monomorphisms SSet.{u}).rlp (leftComma.π j z) :=
    RightFibration.rlp_monomorphisms_of_isFinal_section _
      ((isFinal_postcomp_iff_of_rlp_monomorphisms (leftComma.rlp_baseChange sq z)).1
        (hgf ▸ hf)) hg
  have := (RightFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber _).1 hπ x
  exact .of_iso (fiber.isoOfIsPullback (leftComma.isPullback j z).flip x)

/-- **Representability from compact objects.** Let `G : C ⟶ D` be a functor from a `κ`-accessible
quasicategory that preserves `κ`-filtered colimits. If `C^κ ×_D D_{/d}` admits a final map from a
small `κ`-filtered simplicial set `K`, then `C ×_D D_{/d}` has a terminal vertex. It lies over the
colimit of the diagram `K ⟶ C^κ ×_D D_{/d} ⟶ C`. -/
theorem IsCardinalAccessible.exists_isTerminalVertex_leftComma [Quasicategory C] [Quasicategory D]
    [IsCardinalAccessible C κ] (G : C ⟶ D) [PreservesCardinalFilteredColimits G κ] (d : D _⦋0⦌)
    [Small.{w} (Σ n : ℕ, K _⦋n⦌)] [K.IsCardinalFiltered κ]
    {k : K ⟶ leftComma ((C.compactObjects κ).ι ≫ G) d} (hk : IsFinal k) :
    ∃ z, (leftComma G d).IsTerminalVertex z ∧
      ∃ a, coslice.IsColimit ((k ≫ leftComma.π _ d) ≫ (C.compactObjects κ).ι) a ∧
        (coslice.π _).app _ a = (leftComma.π G d).app _ z := by
  let i := (C.compactObjects κ).ι
  let s := leftComma.π (i ≫ G) d
  let σ := leftComma.π G d
  let j := leftComma.precomp i G d
  have sq : IsPullback s j i σ := leftComma.isPullback_precomp i G d
  have : HasCardinalFilteredColimits C κ := IsCardinalAccessible.hasCardinalFilteredColimits
  -- The colimit `b` of `C^κ ×_D D_{/d} ⟶ C`, which is preserved by `G`.
  obtain ⟨b, hb⟩ : ∃ b, coslice.IsColimit (j ≫ σ) b :=
    (coslice.exists_isColimit_iff_of_isFinal hk rfl).1
      (HasCardinalFilteredColimits.exists_isColimit (κ := κ) _)
  have hw : k ≫ (j ≫ σ) ≫ 𝟙 C = (k ≫ s) ≫ i := by
    rw [Category.comp_id, ← sq.w, Category.assoc]
  have hkb := (coslice.isColimit_map_iff_of_isFinal hk hw b).2 hb
  have hGb : coslice.IsColimit (j ≫ σ ≫ G)
      ((coslice.map (𝟙 _) G (by rw [Category.id_comp, Category.assoc])).app _ b) := by
    refine (coslice.isColimit_map_iff_of_isFinal hk (r := ((k ≫ s) ≫ i) ≫ G) (by
      rw [Category.comp_id, ← hw, Category.comp_id]; simp only [Category.assoc]) _).1
      ((PreservesCardinalFilteredColimits.isColimit_map (κ := κ) (f := G) (Category.id_comp _)
        hkb).of_val_eq ?_)
    rw [coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe, coslice.objEquiv_map_app_coe,
      coslice.objEquiv_map_app_coe, join.map_id, join.map_id, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id, Category.assoc]
  -- It lifts to a cocone in `C ×_D D_{/d}`, with vertex `z`.
  obtain ⟨c, -, hc⟩ := leftComma.exists_isColimit j b hb hGb
  let v := (coslice.objEquiv c).val
  let z := (coslice.π j).app _ c
  have hz : join.inr _ _ ≫ v = const z := by
    change _ = const ((coslice.π j).app _ c)
    rw [coslice.π_app, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hv : v ≫ σ = (coslice.objEquiv b).val := by
    have := congr((coslice.objEquiv $hc).val)
    rwa [coslice.objEquiv_map_app_coe, join.map_id, Category.id_comp] at this
  have h₀ : join.inr _ _ ≫ v ≫ σ = const (σ.app _ z) := by rw [reassoc_of% hz, const_comp]
  have h₁ : join.inl _ _ ≫ v ≫ σ = s ≫ i := by
    rw [hv, (coslice.objEquiv b).property, sq.w]
  have hkv : (coslice.objEquiv ((coslice.map k (𝟙 C) hw).app _ b)).val =
      join.map k (𝟙 _) ≫ v ≫ σ := by
    rw [coslice.objEquiv_map_app_coe, Category.comp_id, hv]
  have hf : IsFinal (leftComma.lift s (v ≫ σ) h₀ h₁) := by
    rw [← hk.comp_iff]
    convert isFinal_lift_compactObjects (k ≫ s) hkb (x := σ.app _ z)
      (by rw [hkv, join.inr_map_assoc, Category.id_comp, h₀]) using 1
    apply leftComma.hom_ext
    · rw [Category.assoc, leftComma.lift_π, leftComma.lift_π]
    · have h := join.map_comp k (𝟙 Δ[0]) (leftComma.lift s (v ≫ σ) h₀ h₁) (𝟙 _)
      rw [Category.comp_id] at h
      rw [h, Category.assoc, leftComma.map_lift_coconeMap, leftComma.map_lift_coconeMap, hkv]
  refine ⟨z, isTerminalVertex_of_isColimit fun e ↦ ?_, _, hkb, ?_⟩
  swap
  · rw [← NatTrans.comp_app_apply, coslice.map_π, Category.comp_id, coslice.π_app, ← hv, h₀,
      yonedaEquiv_const]
  -- Every object is a colimit of objects over `C^κ`.
  obtain ⟨L, _, _, p, a, ha, hx⟩ := exists_isColimit_compactObjects (κ := κ) (σ.app _ e)
  obtain ⟨q, c', hq, hc', he⟩ := leftComma.exists_isColimit_of_π_app_eq (i := G) (b := d)
    (Category.id_comp _) ha
    (PreservesCardinalFilteredColimits.isColimit_map (κ := κ) (Category.id_comp _) ha) e (by
      rw [coslice.π_app, hx, yonedaEquiv_const])
  refine ⟨L, q, c', hc', he, fun l ↦ ?_⟩
  let m : L ⟶ leftComma (i ≫ G) d := sq.lift p q hq.symm
  have hm : m ≫ j = q := sq.lift_snd _ _ _
  have := isWeaklyContractible_fiber_of_isFinal sq (coslice.objEquiv c).property hz h₀ h₁ hf
    (m.app _ l)
  rwa [← NatTrans.comp_app_apply, hm] at this

end SSet
