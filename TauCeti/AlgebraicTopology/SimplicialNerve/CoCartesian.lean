/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialNerve.Projection
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.HornCriterion
import TauCeti.AlgebraicTopology.Quasicategory.FullSubcategory.Core
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.HornFilling
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.BaseChange
import TauCeti.AlgebraicTopology.SimplicialNerve.Precomposition

/-!
# CoCartesian edges in simplicial nerves

Let `C` be a locally Kan simplicial category with a locally constant functor `π : C ⥤ B` to a
category `B`. We give a criterion for the edge of the simplicial nerve of `C` given by a morphism
`f : X ⟶ Y` to be coCartesian over the nerve of `B`: it suffices that, for all `Z` and all morphisms
`β : π Y ⟶ π Z`, precomposition with `f` is a trivial fibration from the morphisms `Y ⟶ Z` over `β`
to the morphisms `X ⟶ Z` over `π f ≫ β`.

A horn `Λ[n + 2, 0]` with first edge `f` over a simplex `T` of the nerve of `B` is a horn in the
simplicial nerve of the base change of `C` along `T`. There it can be filled, since precomposition
with `f` is a weak homotopy equivalence on the mapping spaces to its last vertex.

## Main definitions and results

* `CategoryTheory.SimplicialNerve.precompOver`: precomposition on the morphisms over `β`.
* `CategoryTheory.SimplicialNerve.isCoCartesian_edgeMk`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 2.4.1.10.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory MappingSubcomplexes Opposite Simplicial SSet
  MorphismProperty

universe v u u' v'

namespace SSet

private lemma rlp_of_comp_eq {A A' : SSet.{v}} {P P' : A _⦋0⦌ → Prop} {Q Q' : A' _⦋0⦌ → Prop}
    (g : A ⟶ A') (h : ∀ x, P x → Q (g.app _ x)) (hP : P' = P) (hQ : Q' = Q)
    (k : (A.fullEnhancedSubcategory P' : SSet) ⟶ A'.fullEnhancedSubcategory Q')
    (hk : k ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ g)
    (hg : (monomorphisms SSet).rlp (fullEnhancedSubcategory.map g h)) :
    (monomorphisms SSet).rlp k := by
  subst hP hQ
  convert hg
  rw [← cancel_mono (Subcomplex.ι _), hk, fullEnhancedSubcategory.map_ι]

end SSet

namespace CategoryTheory.SimplicialNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private lemma mk_eq_of_edgeMk_edge_eq {X Y X' Y' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : (edgeMk f).edge = (edgeMk f').edge) : Arrow.mk f = Arrow.mk f' := by
  obtain rfl : X = X' := (vertexEquiv C).symm.injective
    ((edgeMk f).src_eq.symm.trans ((congrArg _ h).trans (edgeMk f').src_eq))
  obtain rfl : Y = Y' := (vertexEquiv C).symm.injective
    ((edgeMk f).tgt_eq.symm.trans ((congrArg _ h).trans (edgeMk f').tgt_eq))
  rw [edgeMk_injective (Edge.ext h)]

section

variable {B : Type u'} [Category.{v'} B] (π : C ⥤ B)

private lemma homEquiv'_eHomWhiskerRight {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (eHomWhiskerRight SSet f Z).app _ (homEquiv' Y Z g) =
      (sHomComp X Y Z).app _ (homEquiv' X Y f, homEquiv' Y Z g) := by
  rfl

lemma homEquiv'_symm_eHomWhiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) (x : (sHom Y Z) _⦋0⦌) :
    (homEquiv' X Z).symm ((eHomWhiskerRight SSet f Z).app _ x) = f ≫ (homEquiv' Y Z).symm x := by
  obtain ⟨g, rfl⟩ := (homEquiv' Y Z).surjective x
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, homEquiv'_comp]
  exact homEquiv'_eHomWhiskerRight f g

/-- Precomposition with `f`, from the morphisms over `β` to the morphisms over `π f ≫ β`. -/
noncomputable def precompOver {X Y : C} (f : X ⟶ Y) (Z : C) (β : π.obj Y ⟶ π.obj Z) :
    (sHomOver π β : SSet) ⟶ sHomOver π (π.map f ≫ β) :=
  fullEnhancedSubcategory.map (eHomWhiskerRight SSet f Z) fun x hx ↦ by
    rw [homEquiv'_symm_eHomWhiskerRight, π.map_comp, hx]

lemma precompOver_ι {X Y : C} (f : X ⟶ Y) (Z : C) (β : π.obj Y ⟶ π.obj Z) :
    precompOver π f Z β ≫ (sHomOver π (π.map f ≫ β)).ι =
      (sHomOver π β).ι ≫ eHomWhiskerRight SSet f Z :=
  fullEnhancedSubcategory.map_ι _ _

end

variable {B : Type (max u v)} [SmallCategory B] (π : C ⥤ B) [IsLocallyConstant π]
  [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]

open BaseChange in
/-- **CoCartesian edges in simplicial nerves.** The edge given by a morphism `f : X ⟶ Y` is
coCartesian over the nerve of `B` if for all `β : π Y ⟶ π Z` precomposition with `f` is a trivial
fibration from the morphisms over `β` to the morphisms over `π f ≫ β`. -/
theorem isCoCartesian_edgeMk {X Y : C} (f : X ⟶ Y)
    (H : ∀ (Z : C) (β : π.obj Y ⟶ π.obj Z), (monomorphisms SSet).rlp (precompOver π f Z β)) :
    (edgeMk f).IsCoCartesian (projection π) := by
  refine Edge.isCoCartesian_of_hornFilling_zero _ _ fun n σ₀ τ hσ₀ hτ ↦ ?_
  obtain ⟨T, rfl⟩ : ∃ T : ComposableArrows B (n + 2),
      (SSet.yonedaEquiv (X := nerve B)).symm T = τ :=
    (SSet.yonedaEquiv (X := nerve B)).symm.surjective τ
  let s := lift σ₀ Λ[n + 2, 0].ι hτ
  have hs : s ≫ simplicialNerveMap (subcomplexes π T).incl = σ₀ :=
    lift_simplicialNerveMap_incl _ _ _
  -- The vertices of the horn.
  let v (i : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{max u v}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm i, by simp⟩
  let W (i : Fin (n + 3)) : BaseChange π T := vertexEquiv _ (s.app _ (v i))
  have hW (i : Fin (n + 3)) : (W i).idx.idx = i := idx_vertexEquiv_lift_app _ _ _ _
  -- The first edge.
  let ε := horn.edge.{max u v} (n + 2) 0 0 1 (Fin.zero_le _) (by simp)
  have hε₀ : (Λ[n + 2, 0] : SSet.{max u v}).δ 1 ε = v 0 :=
    Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  have hε₁ : (Λ[n + 2, 0] : SSet.{max u v}).δ 0 ε = v 1 :=
    Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl)
  obtain ⟨f', hf'⟩ := edgeMk_surjective (x := W 0) (y := W 1)
    (Edge.mk (s.app _ ε)
      ((δ_naturality_apply s 1 ε).symm.trans
        ((congrArg _ hε₀).trans ((vertexEquiv _).symm_apply_apply _).symm))
      ((δ_naturality_apply s 0 ε).symm.trans
        ((congrArg _ hε₁).trans ((vertexEquiv _).symm_apply_apply _).symm)))
  have hff' : Arrow.mk f'.hom = Arrow.mk f := by
    refine mk_eq_of_edgeMk_edge_eq (Eq.trans ?_ hσ₀)
    have h₁ := congrArg Edge.edge (edgeMk_map_simplicialNerveMap (subcomplexes π T).incl f')
    have h₂ : (eHomEquiv SSet).symm (eHomEquiv SSet f' ≫ (subcomplexes π T).incl.map _ _) =
        f'.hom := (Equiv.symm_apply_eq _).2 (eHomEquiv_incl f')
    rw [Edge.map_edge, hf'] at h₁
    refine (congrArg (fun k ↦ (edgeMk k).edge) h₂.symm).trans
      ((Edge.ofEq_edge _ _ _).symm.trans (h₁.symm.trans ?_))
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg (fun k ↦ k.app _ ε) hs)
  have H' (g : Arrow C) (hg : g = Arrow.mk f) (Z : C) (β : π.obj g.right ⟶ π.obj Z) :
      (monomorphisms SSet).rlp (precompOver π g.hom Z β) := by
    subst hg
    exact H Z β
  have hprec : (monomorphisms SSet).rlp (eHomWhiskerRight SSet f' (W (Fin.last _))) := by
    let Z := W (Fin.last _)
    have h : (W 1).idx.idx ⟶ Z.idx.idx := homOfLE (by rw [hW, hW]; exact Fin.le_last _)
    let β := eqToHom (W 1).idx.over ≫ T.map h ≫ eqToHom Z.idx.over.symm
    refine rlp_of_comp_eq (eHomWhiskerRight SSet f'.hom Z.idx.obj) _
      (funext fun x ↦ propext (isOver_iff h)) (funext fun x ↦ propext ?_) _
      (eHomWhiskerRight_incl f' Z) (H' _ hff' Z.idx.obj β)
    obtain ⟨h₀, hf₀⟩ : IsOver (W 0).idx (W 1).idx f'.hom := by
      have := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 f'.property
      rwa [Equiv.symm_apply_apply] at this
    rw [isOver_iff (h₀ ≫ h), show π.map (Arrow.mk f'.hom).hom = _ from hf₀]
    simp [β, Z]
  obtain ⟨σ, hσ⟩ := exists_extension_horn_zero_of_precomp s (edgeMk f')
    (z := (vertexEquiv _).symm (W (Fin.last _))) (congrArg Edge.edge hf').symm
    (fun w hw ↦ (vertexEquiv _).injective (by
      rw [Equiv.apply_symm_apply, show w = v (Fin.last _) from Subtype.ext hw]))
    (isWeakHomotopyEquivalence_precomp_edgeMk f' _ hprec)
  refine ⟨σ ≫ simplicialNerveMap (subcomplexes π T).incl, ?_, ?_⟩
  · rw [← Category.assoc, ← hσ, hs]
  · apply (SSet.yonedaEquiv (X := nerve B)).injective
    refine .trans ?_ ((SSet.yonedaEquiv (X := nerve B)).apply_symm_apply _).symm
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    refine projection_app_simplicialNerveMap_incl _ fun i ↦ ?_
    refine Eq.trans ?_ (hW i)
    have h₁ : W i = vertexEquiv _ (σ.app _ (stdSimplex.obj₀Equiv.symm i)) :=
      congrArg (vertexEquiv _) (congrArg (fun k ↦ k.app _ (v i)) hσ)
    obtain ⟨G, rfl⟩ := SSet.yonedaEquiv.symm.surjective σ
    rw [h₁, Equiv.apply_symm_apply, vertexEquiv_apply]
    exact congrArg (fun X : BaseChange π T ↦ X.idx.idx) (map_apply_obj _
      (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ i).op G ⟨⟨0⟩⟩).symm

end CategoryTheory.SimplicialNerve

end
