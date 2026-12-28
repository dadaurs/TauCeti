/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.InnerFibration
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Component
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Composition of coCartesian transports

Let `p : X ⟶ S` be an inner fibration of quasicategories and let `f : r ⟶ s`, `g : s ⟶ t` and
`h : r ⟶ t` be the edges of a `2`-simplex of `S`. If `f`, `g` and `h` have coCartesian transports,
then the functor `X_r ⟶ X_t` associated to `h` is equivalent to the composite of the functors
associated to `f` and `g` (`SSet.CoCartesianTransport.exists_isEquivalence_comp`).
The identity functor is a transport along a degenerate edge (`SSet.CoCartesianTransport.id`).

## References

* J. Lurie, *Higher Topos Theory*, Sections 2.1.1 and 2.4.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite

namespace SSet

variable {X S K : SSet.{u}}

/-- The constant family of `n`-simplices of `S`, as a simplex of `Fun(K, S)`. -/
private lemma δ_yonedaEquiv_curry {n : ℕ} (i : Fin (n + 2)) (y : S _⦋n + 1⦌) :
    ((ihom K).obj S).δ i (yonedaEquiv (curry (snd K Δ[n + 1] ≫ yonedaEquiv.symm y))) =
      yonedaEquiv (curry (snd K Δ[n] ≫ yonedaEquiv.symm (S.δ i y))) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, whiskerLeft_snd_assoc,
    stdSimplex.δ_comp_yonedaEquiv_symm]

/-- **Composition of natural transformations over a `2`-simplex**, with the components of the
composite. -/
theorem InnerFibration.exists_homotopy_comp_of_compStruct (p : X ⟶ S) [InnerFibration p]
    {r s t : S _⦋0⦌} {e : Edge r s} {e' : Edge s t} {e'' : Edge r t}
    (c : Edge.CompStruct e e' e'') {f g h : K ⟶ X} (α : Homotopy f g) (β : Homotopy g h)
    (hα : α.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e.edge)
    (hβ : β.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e'.edge) :
    ∃ γ : Homotopy f h, γ.h ≫ p = snd _ _ ≫ yonedaEquiv.symm e''.edge ∧
      ∀ x, Nonempty (Edge.CompStruct (α.component x) (β.component x) (γ.component x)) := by
  let q := (ihom K).map p
  have hq : InnerFibration q := inferInstance
  let a := (ihomEdgeEquiv f g).symm α
  let b := (ihomEdgeEquiv g h).symm β
  have ha : q.app _ a.edge = yonedaEquiv (curry (α.h ≫ p)) :=
    ihom_map_app_ihomEdgeEquiv_symm_edge _ _
  have hb : q.app _ b.edge = yonedaEquiv (curry (β.h ≫ p)) :=
    ihom_map_app_ihomEdgeEquiv_symm_edge _ _
  obtain ⟨d, σ, hσ⟩ := InnerFibration.exists_compStruct q
    (yonedaEquiv (curry (snd K Δ[2] ≫ yonedaEquiv.symm c.simplex))) a b
    (by rw [δ_yonedaEquiv_curry, ha, hα, c.d₂]) (by rw [δ_yonedaEquiv_curry, hb, hβ, c.d₀])
  have hd : q.app _ d.edge = yonedaEquiv (curry (snd K Δ[1] ≫ yonedaEquiv.symm e''.edge)) := by
    rw [← σ.d₁, δ_naturality_apply, hσ, δ_yonedaEquiv_curry, c.d₁]
  obtain ⟨γ, rfl⟩ := (ihomEdgeEquiv f h).symm.surjective d
  refine ⟨γ, ?_, fun x ↦ ?_⟩
  · rw [ihom_map_app_ihomEdgeEquiv_symm_edge] at hd
    exact curry_injective (yonedaEquiv.injective hd)
  · rw [Homotopy.component_eq_ofEq_map_evalAt, Homotopy.component_eq_ofEq_map_evalAt,
      Homotopy.component_eq_ofEq_map_evalAt]
    exact ⟨.mk (σ.map (evalAt x X)).simplex
      ((σ.map (evalAt x X)).d₂.trans (Edge.ofEq_edge _ _ _).symm)
      ((σ.map (evalAt x X)).d₀.trans (Edge.ofEq_edge _ _ _).symm)
      ((σ.map (evalAt x X)).d₁.trans (Edge.ofEq_edge _ _ _).symm)⟩

namespace CoCartesianTransport

variable {p : X ⟶ S} [InnerFibration p] {r s t : S _⦋0⦌} {e : Edge r s} {e' : Edge s t}
  {e'' : Edge r t}

/-- The identity functor of a fibre is a coCartesian transport along the degenerate edge. -/
@[expose]
def id [Quasicategory S] (p : X ⟶ S) [InnerFibration p] (s : S _⦋0⦌) :
    CoCartesianTransport p (Edge.id s) where
  functor := 𝟙 _
  homotopy := fst _ _ ≫ (fiber p s).ι
  ι₀_homotopy := by simp
  ι₁_homotopy := by simp
  homotopy_comp := by
    rw [Category.assoc, fiber.ι_comp, comp_const, Edge.id_edge, σ_zero_eq_yonedaEquiv_const,
      Equiv.symm_apply_apply, comp_const]
  isCoCartesian x := by
    have : Quasicategory X := quasicategory_of_innerFibration p
    refine Edge.IsEquivalence.isCoCartesian ?_ p
    refine (Edge.isEquivalence_iff_of_edge_eq (e := Edge.id x.val) ?_).1 (Edge.isEquivalence_id _)
    rw [lift_fst_assoc, const_comp, ← σ_zero_eq_yonedaEquiv_const, Edge.id_edge]
    rfl

@[simp]
lemma id_functor [Quasicategory S] (s : S _⦋0⦌) : (id p s).functor = 𝟙 _ := (rfl)

/-- **Transports compose**: the functor associated to a composite edge is equivalent to the
composite of the functors associated to the two edges. -/
theorem exists_isEquivalence_comp [Quasicategory S] (T : CoCartesianTransport p e)
    (T' : CoCartesianTransport p e') (T'' : CoCartesianTransport p e'')
    (c : Edge.CompStruct e e' e'') :
    ∃ α : Edge ((ihomObj₀Equiv _ _).symm (T.functor ≫ T'.functor))
      ((ihomObj₀Equiv _ _).symm T''.functor), α.IsEquivalence := by
  let α := Homotopy.mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy
  let β : Homotopy (T.functor ≫ (fiber p s).ι) ((T.functor ≫ T'.functor) ≫ (fiber p t).ι) :=
    Homotopy.mk' (T.functor ▷ _ ≫ T'.homotopy) (by simp) (by simp)
  obtain ⟨γ, hγ, hγ'⟩ := InnerFibration.exists_homotopy_comp_of_compStruct p c α β T.homotopy_comp
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) T'.homotopy_comp).trans
      (whiskerRight_snd_assoc _ _ _)))
  refine Homotopy.exists_isEquivalence_of_isCoCartesian γ
    (Homotopy.mk' T''.homotopy T''.ι₀_homotopy T''.ι₁_homotopy) hγ T''.homotopy_comp (fun x ↦ ?_)
    T''.isCoCartesian
  obtain ⟨c'⟩ := hγ' x
  refine (Edge.IsCoCartesian.of_compStruct ?_ ?_ c').of_edge_eq (γ.component_edge x)
  · exact (T.isCoCartesian x).of_edge_eq (α.component_edge x).symm
  · refine (T'.isCoCartesian (T.functor.app _ x)).of_edge_eq (.trans ?_ (β.component_edge x).symm)
    refine congrArg yonedaEquiv ?_
    change _ = lift (const x) (𝟙 Δ[1]) ≫ T.functor ▷ Δ[1] ≫ T'.homotopy
    rw [lift_whiskerRight_assoc, const_comp]

end CoCartesianTransport

end SSet
