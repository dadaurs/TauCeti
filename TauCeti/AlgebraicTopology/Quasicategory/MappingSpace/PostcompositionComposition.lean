/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverPostcomposition
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Postcomposition with a composite

Let `t` be a composition triangle in a quasicategory `X` with edges `f : y ⟶ z`, `h : z ⟶ w` and
`g : y ⟶ w`. Compositions `x ⟶ y ⟶ z ⟶ w` which extend `t` are the simplices of the fibre over `x`
of `X_{/t} ⟶ X`, and restriction to the first edge `x ⟶ y` is a trivial fibration on this fibre,
since the vertex `0` of `Δ[2]` is initial. A section gives compatible choices of composites with
`f`, `h` and `g` (`SSet.rightMappingSpace.exists_sections_of_compStruct`), so that postcomposition
with `g` is postcomposition with `f` followed by postcomposition with `h`, up to homotopy.

For an equivalence `h`, restriction of composition triangles with last edge `h` to the long edge is
a trivial fibration (`SSet.rightMappingSpace.postcompSpace.rlp_tgt`), also relatively to an edge of
the nerve of a category.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and Proposition 1.2.9.3.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite Simplicial

namespace SSet

open modelCategoryQuillen

variable {X : SSet.{u}} {x y z w : X _⦋0⦌}

namespace rightMappingSpace

section

variable {f : Edge y z} {h : Edge z w} {g : Edge y w} (t : Edge.CompStruct f h g)

/-- Restriction of the simplices of `X_{/t}` over `x` to composition triangles with last edge a
face of `t`. -/
private noncomputable def face {a b : X _⦋0⦌} (k : Edge a b) (i : Fin 3)
    (hk : X.δ i t.simplex = k.edge) :
    (fiber (slice.π (yonedaEquiv.symm t.simplex)) x : SSet.{u}) ⟶
      (postcompSpace x k : SSet.{u}) :=
  Subcomplex.lift ((fiber (slice.π (yonedaEquiv.symm t.simplex)) x).ι ≫
    slice.map (stdSimplex.δ i) (𝟙 X)
      (by rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, hk])) (by
    rw [postcompSpace_eq_fiber, range_le_fiber_iff, Category.assoc, slice.map_π, Category.comp_id,
      ← range_le_fiber_iff]
    simp)

private lemma face_ι {a b : X _⦋0⦌} (k : Edge a b) (i : Fin 3)
    (hk : X.δ i t.simplex = k.edge) :
    face (x := x) t k i hk ≫ (postcompSpace x k).ι =
      (fiber (slice.π (yonedaEquiv.symm t.simplex)) x).ι ≫ slice.map (stdSimplex.δ i) (𝟙 X)
        (by rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, hk]) :=
  Subcomplex.lift_ι _ _

private lemma hom_ext_slice {A : SSet.{u}} {u v : A ⟶ (X.rightMappingSpace x y : SSet.{u})}
    (h : u ≫ (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι =
      v ≫ (sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι) : u = v :=
  (cancel_mono ((sliceFiberIso x y).inv ≫ (fiber (slice.π (yonedaEquiv.symm y)) x).ι)).1 h

/-- Restriction to a vertex in two ways. -/
private lemma map_δ_map_δ {A : SSet.{u}} (j : A ⟶ slice (yonedaEquiv.symm t.simplex))
    {i i' : Fin 3} {l l' : Fin 2} {q q' : Δ[1] ⟶ X} {r : Δ[0] ⟶ X}
    (hi : stdSimplex.δ i ≫ yonedaEquiv.symm t.simplex ≫ 𝟙 X = q)
    (hi' : stdSimplex.δ i' ≫ yonedaEquiv.symm t.simplex ≫ 𝟙 X = q')
    (hl : stdSimplex.δ l ≫ q ≫ 𝟙 X = r) (hl' : stdSimplex.δ l' ≫ q' ≫ 𝟙 X = r)
    (e : stdSimplex.δ l ≫ stdSimplex.δ i = (stdSimplex.δ l' ≫ stdSimplex.δ i' : Δ[0] ⟶ (Δ[2] : SSet.{u}))) :
    (j ≫ slice.map (stdSimplex.δ i) (𝟙 X) hi) ≫ slice.map (stdSimplex.δ l) (𝟙 X) hl =
      (j ≫ slice.map (stdSimplex.δ i') (𝟙 X) hi') ≫ slice.map (stdSimplex.δ l') (𝟙 X) hl' := by
  rw [Category.assoc, Category.assoc, slice.map_comp, slice.map_comp]
  congr 2

private lemma face_src_eq :
    face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f =
      face t g 1 t.d₁ ≫ postcompSpace.src x g := by
  refine hom_ext_slice ?_
  rw [Category.assoc, Category.assoc, postcompSpace.src_comp_sliceFiberIso_inv_ι,
    postcompSpace.src_comp_sliceFiberIso_inv_ι, ← Category.assoc, ← Category.assoc, face_ι, face_ι]
  exact map_δ_map_δ t _ _ _ _ _ (stdSimplex.δ_comp_δ (i := (1 : Fin 2)) (j := 1) le_rfl)

private lemma face_tgt_src_eq :
    face (x := x) t f 2 t.d₂ ≫ postcompSpace.tgt x f =
      face t h 0 t.d₀ ≫ postcompSpace.src x h := by
  refine hom_ext_slice ?_
  rw [Category.assoc, Category.assoc, postcompSpace.tgt_comp_sliceFiberIso_inv_ι,
    postcompSpace.src_comp_sliceFiberIso_inv_ι, ← Category.assoc, ← Category.assoc, face_ι, face_ι]
  exact map_δ_map_δ t _ _ _ _ _ (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 1)
    (Fin.zero_le _))

private lemma face_tgt_eq :
    face (x := x) t g 1 t.d₁ ≫ postcompSpace.tgt x g =
      face t h 0 t.d₀ ≫ postcompSpace.tgt x h := by
  refine hom_ext_slice ?_
  rw [Category.assoc, Category.assoc, postcompSpace.tgt_comp_sliceFiberIso_inv_ι,
    postcompSpace.tgt_comp_sliceFiberIso_inv_ι, ← Category.assoc, ← Category.assoc, face_ι, face_ι]
  exact map_δ_map_δ t _ _ _ _ _ (stdSimplex.δ_comp_δ (i := (0 : Fin 2)) (j := 0) le_rfl)

variable [Quasicategory X]

private lemma rlp_face_src :
    (monomorphisms SSet.{u}).rlp (face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f) := by
  let i : Δ[0] ⟶ (Δ[2] : SSet.{u}) := stdSimplex.δ 1 ≫ stdSimplex.δ 2
  have hi : leftAnodyneExtensions i := by
    have h := (stdSimplex.isInitialVertex_zero.{u} 2).leftAnodyneExtensions_const
    convert h
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun j ↦ ?_
    fin_cases j
    rfl
  have hq : i ≫ yonedaEquiv.symm t.simplex ≫ 𝟙 X = yonedaEquiv.symm y := by
    rw [Category.comp_id, Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
    simp
  have hr : (monomorphisms SSet.{u}).rlp (slice.map i (𝟙 X) hq) :=
    (slice.map_mem_iff _ i hq).2 (slice.rlp_map_of_leftAnodyneExtensions _ hi)
  have hW : fiber (slice.π (yonedaEquiv.symm t.simplex)) x =
      (fiber (slice.π (yonedaEquiv.symm y)) x).preimage (slice.map i (𝟙 X) hq) := by
    rw [fiber_eq_preimage, fiber_eq_preimage, ← Subcomplex.preimage_comp, slice.map_π,
      Category.comp_id]
  have he : face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f =
      (Subcomplex.eqToIso hW).hom ≫ Subcomplex.fromPreimage _ _ ≫ (sliceFiberIso x y).hom := by
    refine hom_ext_slice ?_
    rw [Category.assoc, postcompSpace.src_comp_sliceFiberIso_inv_ι, ← Category.assoc, face_ι,
      Category.assoc, slice.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Subcomplex.fromPreimage_ι]
    simp [i]
  intro A B j hj
  have := hr j hj
  have : HasLiftingProperty j (Subcomplex.fromPreimage
    (fiber (slice.π (yonedaEquiv.symm y)) x) (slice.map i (𝟙 X) hq)) := inferInstance
  rw [he]
  infer_instance

include t in
/-- **Postcomposition with a composite.** For a composition triangle with edges `f`, `h` and `g`,
there are compatible choices of composites with `f`, with `g`, and of composites of the former with
`h`. -/
theorem exists_sections_of_compStruct :
    ∃ (a : (X.rightMappingSpace x y : SSet.{u}) ⟶ (postcompSpace x f : SSet.{u}))
      (b : (X.rightMappingSpace x y : SSet.{u}) ⟶ (postcompSpace x g : SSet.{u}))
      (c : (X.rightMappingSpace x y : SSet.{u}) ⟶ (postcompSpace x h : SSet.{u})),
      a ≫ postcompSpace.src x f = 𝟙 _ ∧ b ≫ postcompSpace.src x g = 𝟙 _ ∧
        c ≫ postcompSpace.src x h = a ≫ postcompSpace.tgt x f ∧
          c ≫ postcompSpace.tgt x h = b ≫ postcompSpace.tgt x g := by
  have := isSplitEpi_of_rlp_monomorphisms (rlp_face_src (x := x) t)
  have hs := IsSplitEpi.id (face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f)
  refine ⟨section_ (face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f) ≫ face t f 2 t.d₂,
    section_ (face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f) ≫ face t g 1 t.d₁,
    section_ (face (x := x) t f 2 t.d₂ ≫ postcompSpace.src x f) ≫ face t h 0 t.d₀, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hs]
  · rw [Category.assoc, ← face_src_eq, hs]
  · rw [Category.assoc, Category.assoc, face_tgt_src_eq]
  · rw [Category.assoc, Category.assoc, face_tgt_eq]

end

/-- For an equivalence `g`, restriction of composition triangles with last edge `g` to the long
edge is a trivial fibration. -/
theorem postcompSpace.rlp_tgt [Quasicategory X] (g : Edge y z) (hg : g.IsEquivalence) :
    (monomorphisms SSet.{u}).rlp (postcompSpace.tgt x g) := by
  have : IsWeakHomotopyEquivalence (postcompSpace.tgt x g) :=
    (g.isEquivalence_iff_forall_isWeakHomotopyEquivalence_tgt).1 hg x
  have : Fibration (postcompSpace.tgt x g) := RightFibration.fibration_of_kanComplex _
  exact (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 inferInstance

end rightMappingSpace

namespace rightMappingSpaceOver

variable {C : Type u} [SmallCategory C] {p : X ⟶ nerve C} [Quasicategory X]

/-- For an equivalence `g`, restriction of composition triangles over an edge of the base, with
last edge `g`, to the long edge is a trivial fibration. -/
theorem postcompSpace.rlp_tgt (g : Edge y z) (hg : g.IsEquivalence)
    (e : Edge (p.app _ x) (p.app _ y)) {e' : Edge (p.app _ x) (p.app _ z)}
    (h : nerve.homEquiv e ≫ nerve.homEquiv (g.map p) = nerve.homEquiv e') :
    (monomorphisms SSet.{u}).rlp (postcompSpace.tgt g e h) := by
  intro A B i hi
  have := rightMappingSpace.postcompSpace.rlp_tgt (x := x) g hg i hi
  have : IsIso (nerve.homEquiv (g.map p)) := by
    let I := hg.invStruct.map p
    exact ⟨nerve.homEquiv I.inv, (nerve.homEquiv_comp I.homInvId).trans (nerve.homEquiv_id _),
      (nerve.homEquiv_comp I.invHomId).trans (nerve.homEquiv_id _)⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (a ≫ (postcompSpace g e).ι) i (rightMappingSpace.postcompSpace.tgt x g)
      (b ≫ (rightMappingSpaceOver p e').ι) :=
    ⟨by rw [Category.assoc, ← postcompSpace.tgt_ι g e h, sq.w_assoc]⟩
  have hl : Subcomplex.range sq'.lift ≤ postcompSpace g e := by
    suffices h' : Subcomplex.range (sq'.lift ≫ rightMappingSpace.postcompSpace.src x g) ≤
        rightMappingSpaceOver p e by
      rintro n _ ⟨v, rfl⟩
      exact (mem_postcompSpace_iff g e _).2 (h' _ ⟨v, rfl⟩)
    rw [range_le_iff]
    intro k
    have hc := nerve.homEquiv_comp
      ((rightMappingSpace.postcompSpace.obj₀Equiv x g (sq'.lift.app _ k)).2.2.map p)
    have hk : (rightMappingSpace.postcompSpace.obj₀Equiv x g (sq'.lift.app _ k)).2.1.map p =
        e' := by
      rw [← rightMappingSpace.postcompSpace.obj₀Equiv_tgt_app]
      exact (congrArg (fun F ↦ (rightMappingSpace.obj₀Equiv (F.app _ k)).map p)
        sq'.fac_right).trans ((mem_obj₀_iff e' _).1 (b.app _ k).property)
    rw [hk, ← h, cancel_mono] at hc
    exact (congrArg (Edge.map · p) (rightMappingSpace.postcompSpace.obj₀Equiv_src_app _)).trans
      (nerve.homEquiv.injective hc)
  refine ⟨⟨⟨Subcomplex.lift sq'.lift hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (postcompSpace g e).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
  · rw [← cancel_mono (rightMappingSpaceOver p e').ι, Category.assoc, postcompSpace.tgt_ι,
      Subcomplex.lift_ι_assoc, sq'.fac_right]

end rightMappingSpaceOver

end SSet
