/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardSquare
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.RelativeTransport
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.Stable
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardComposition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardInvariance
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCartesian
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Rectangle
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting

/-!
# Base change for the right adjoints of a coCartesian fibration

Let `q : Y ⟶ B` be a coCartesian fibration and let `f` and `g` be edges of `B` with the same source.
We say that `f` satisfies base change along `g` (`SSet.SatisfiesBaseChange q f g`) if pushforward
along the pushout squares

```
  s --f--> s'
  |        |
  g        g'
  v        v
  t --f'-> t'
```

from the first row to the second one preserves Cartesian edges. If the functors `f_!` and `f'_!`
attached to `f` and `f'` have right adjoints `f^*` and `f'^*`, this says that the natural map
`g_! f^* ⟶ f'^* g'_!` is an equivalence.

This property is stable under composition in `f` (`SSet.SatisfiesBaseChange.comp_left`) and in `g`
(`SSet.SatisfiesBaseChange.comp_right`), and holds if `f` is an equivalence
(`SSet.SatisfiesBaseChange.of_isEquivalence`). If `q` satisfies a Segal condition over the target of
`g`, then it can be checked for the composites of `g` with the projections to the factors
(`SSet.PushforwardPreservesCartesian.of_isSegalAlong`).

## References

* J. Lurie, *Higher Topos Theory*, §7.3.1 (adjointable squares).
-/

public section

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

variable {Y B : SSet.{u}} {q : Y ⟶ B}

/-- A horn `Λ[2, 2]` whose last edge is Cartesian lifts over every `2`-simplex of the base. -/
lemma Edge.IsCartesian.exists_lift_two {y z x : Y _⦋0⦌} {g : Y.Edge y z} (hg : g.IsCartesian q)
    {h : Y.Edge x z} (τ : Δ[2] ⟶ B) (h₁ : stdSimplex.δ 1 ≫ τ = yonedaEquiv.symm (q.app _ h.edge))
    (h₀ : stdSimplex.δ 0 ≫ τ = yonedaEquiv.symm (q.app _ g.edge)) :
    ∃ σ : Δ[2] ⟶ Y, σ ≫ q = τ ∧ stdSimplex.δ 1 ≫ σ = yonedaEquiv.symm h.edge ∧
      stdSimplex.δ 0 ≫ σ = yonedaEquiv.symm g.edge := by
  obtain ⟨t, ht₁, ht₀⟩ := horn₂₂.isPushout.exists_desc (yonedaEquiv.symm h.edge)
    (yonedaEquiv.symm g.edge) (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, h.tgt_eq,
        g.tgt_eq])
  have h₁' : horn₂₂.ι₀₂ ≫ (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι = stdSimplex.δ 1 :=
    horn.ι_ι ..
  have h₀' : horn₂₂.ι₁₂ ≫ (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι = stdSimplex.δ 0 :=
    horn.ι_ι ..
  have ht : t ≫ q = (Λ[2, 2] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ τ := horn₂₂.isPushout.hom_ext
    (by rw [reassoc_of% ht₁, reassoc_of% h₁', yonedaEquiv_symm_comp, h₁])
    (by rw [reassoc_of% ht₀, reassoc_of% h₀', yonedaEquiv_symm_comp, h₀])
  obtain ⟨σ, hσ, hσq⟩ := hg.exists_lift_horn_last (n := 0) t (by
    rw [← yonedaEquiv.apply_symm_apply g.edge, ← ht₀, yonedaEquiv_comp]
    exact congrArg (t.app _) (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by
      fin_cases i <;> rfl))) τ ht
  refine ⟨σ, hσq, ?_, ?_⟩
  · rw [← ht₁, ← hσ, ← h₁', Category.assoc]
    rfl
  · rw [← ht₀, ← hσ, ← h₀', Category.assoc]
    rfl

/-- The edge `e` of the base has a Cartesian lift with any given target. If `q` is a coCartesian
fibration, this says that the functor attached to `e` has a right adjoint. -/
def HasCartesianLifts (q : Y ⟶ B) (e : B _⦋1⦌) : Prop :=
  ∀ y : Y _⦋0⦌, q.app _ y = B.δ 0 e →
    ∃ (x : Y _⦋0⦌) (g : Y.Edge x y), g.IsCartesian q ∧ q.app _ g.edge = e

lemma hasCartesianLifts_iff {e : B _⦋1⦌} : HasCartesianLifts q e ↔ ∀ y : Y _⦋0⦌,
    q.app _ y = B.δ 0 e →
      ∃ (x : Y _⦋0⦌) (g : Y.Edge x y), g.IsCartesian q ∧ q.app _ g.edge = e := .rfl

namespace PushforwardPreservesCartesian

/-- If pushforward along a square preserves Cartesian edges, then the transport of a Cartesian edge
along this square is Cartesian. -/
lemma isCartesian_transport {θ : Δ[1] ⊗ Δ[1] ⟶ B}
    (h : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ)) {t : Δ[1] ⟶ Y}
    (R : RelativeTransport q t (𝟙 Δ[1]) θ)
    (ht : (Edge.mk' (yonedaEquiv t)).IsCartesian q) :
    (Edge.mk' (yonedaEquiv (ι₁ ≫ R.homotopy))).IsCartesian q := by
  have he (i : Fin 2) : (square.edgeSnd ((β_ _ _).hom ≫ R.homotopy) i).edge =
      yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ R.homotopy) := by
    rw [square.edgeSnd_flip_edge, square.edgeFst_edge, stdSimplex.obj₀Equiv_symm_apply]
  refine (h ((β_ _ _).hom ≫ R.homotopy) ?_ (fun i ↦ ?_) (ht.of_edge_eq ?_)).of_edge_eq ?_
  · rw [Category.assoc, R.homotopy_comp, id_whiskerRight, Category.id_comp]
  · refine (R.isCoCartesian (stdSimplex.obj₀Equiv.symm i)).of_edge_eq ?_
    rw [Edge.mk'_edge, square.edgeFst_flip_edge, square.edgeSnd_edge,
      stdSimplex.obj₀Equiv_symm_apply]
  · rw [he, lift_const_zero_eq_comp_ι₀, Category.id_comp, R.ι₀_homotopy, Edge.mk'_edge]
  · rw [he, lift_const_one_eq_comp_ι₁, Category.id_comp, Edge.mk'_edge]

/-- Pushforward along a square preserves Cartesian edges if the transports of Cartesian edges along
this square are Cartesian. -/
lemma of_forall_transport {θ : Δ[1] ⊗ Δ[1] ⟶ B}
    (h : ∀ (t : Δ[1] ⟶ Y) (R : RelativeTransport q t (𝟙 Δ[1]) θ),
      (Edge.mk' (yonedaEquiv t)).IsCartesian q →
        (Edge.mk' (yonedaEquiv (ι₁ ≫ R.homotopy))).IsCartesian q) :
    PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ) := by
  intro σ hσ hc hσ₀
  have he (i : Fin 2) : (square.edgeSnd σ i).edge =
      yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ (β_ _ _).hom ≫ σ) := by
    rw [← square.edgeFst_flip_edge, square.edgeFst_edge, stdSimplex.obj₀Equiv_symm_apply]
  let R : RelativeTransport q (ι₀ ≫ (β_ _ _).hom ≫ σ) (𝟙 Δ[1]) θ :=
    { homotopy := (β_ _ _).hom ≫ σ
      ι₀_homotopy := rfl
      homotopy_comp := by
        rw [Category.assoc, hσ, SymmetricCategory.symmetry_assoc, id_whiskerRight,
          Category.id_comp]
      isCoCartesian x := by
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        refine (hc j).of_edge_eq ?_
        rw [Edge.mk'_edge, ← square.edgeSnd_flip_edge, square.edgeSnd_edge,
          stdSimplex.obj₀Equiv_symm_apply] }
  refine (h _ R (hσ₀.of_edge_eq ?_)).of_edge_eq ?_
  · rw [he, lift_const_zero_eq_comp_ι₀, Category.id_comp, Edge.mk'_edge]
  · rw [he, lift_const_one_eq_comp_ι₁, Category.id_comp, Edge.mk'_edge]

/-- **Composition in the direction of the Cartesian edges.** Let `Θ : Δ[2] × Δ[1] ⟶ B`. If
pushforward along the squares given by the edges `0 ⟶ 1` and `1 ⟶ 2` of `Δ[2]` preserves Cartesian
edges, then so does pushforward along the square given by the edge `0 ⟶ 2`, provided that the first
two edges of the first row have Cartesian lifts. -/
theorem comp_fst [CoCartesianFibration q] (Θ : Δ[2] ⊗ Δ[1] ⟶ B)
    (h₂ : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ stdSimplex.δ 2 ▷ Δ[1] ≫ Θ))
    (h₀ : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ stdSimplex.δ 0 ▷ Δ[1] ≫ Θ))
    (hl₂ : HasCartesianLifts q (yonedaEquiv (stdSimplex.δ 2 ≫ ι₀ ≫ Θ)))
    (hl₀ : HasCartesianLifts q (yonedaEquiv (stdSimplex.δ 0 ≫ ι₀ ≫ Θ))) [Quasicategory B] :
    PushforwardPreservesCartesian q ((β_ _ _).hom ≫ stdSimplex.δ 1 ▷ Δ[1] ≫ Θ) := by
  have := quasicategory_of_innerFibration q
  refine of_forall_transport fun t R ht ↦ ?_
  have htq : t ≫ q = stdSimplex.δ 1 ≫ ι₀ ≫ Θ := by
    rw [← R.ι₀_homotopy, Category.assoc, R.homotopy_comp, id_whiskerRight, Category.id_comp,
      ι₀_comp_assoc]
  -- Factor the Cartesian edge.
  obtain ⟨x, g, hg, hgq⟩ := hl₀ (Y.δ 0 (yonedaEquiv t)) (by
    rw [δ_naturality_apply, ← yonedaEquiv_comp, htq, ← stdSimplex.yonedaEquiv_δ_comp,
      ← stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg yonedaEquiv ((stdSimplex.δ_comp_δ_assoc (le_refl (0 : Fin 2)) _).symm))
  obtain ⟨τ, hτq, hτ₁, hτ₀⟩ := hg.exists_lift_two (h := Edge.mk' (yonedaEquiv t)) (ι₀ ≫ Θ)
    (by rw [Edge.mk'_edge, ← yonedaEquiv_comp, Equiv.symm_apply_apply, htq])
    (by rw [hgq, Equiv.symm_apply_apply])
  rw [Edge.mk'_edge, Equiv.symm_apply_apply] at hτ₁
  -- Extend the transport of the composite to a transport of the triangle.
  obtain ⟨S, hS⟩ := RelativeTransport.exists_extension (q := q) (t := τ) (r := 𝟙 Δ[2]) (θ := Θ)
    (by rw [hτq, Category.id_comp]) (stdSimplex.δ 1)
    { homotopy := R.homotopy
      ι₀_homotopy := by rw [R.ι₀_homotopy, hτ₁]
      homotopy_comp := by
        rw [R.homotopy_comp, id_whiskerRight, Category.id_comp, Category.comp_id]
      isCoCartesian := R.isCoCartesian }
  let P (i : Fin 3) : RelativeTransport q (stdSimplex.δ i ≫ τ) (𝟙 Δ[1])
      (stdSimplex.δ i ▷ Δ[1] ≫ Θ) :=
    { homotopy := stdSimplex.δ i ▷ Δ[1] ≫ S.homotopy
      ι₀_homotopy := by rw [← S.precomp_homotopy, RelativeTransport.ι₀_homotopy]
      homotopy_comp := by
        rw [Category.assoc, S.homotopy_comp, id_whiskerRight, id_whiskerRight, Category.id_comp,
          Category.id_comp]
      isCoCartesian := by
        rw [← S.precomp_homotopy]
        exact (S.precomp _).isCoCartesian }
  have hP (i : Fin 3) : yonedaEquiv (ι₁ ≫ (P i).homotopy) =
      Y.δ i (yonedaEquiv (ι₁ ≫ S.homotopy)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ι₁_comp_assoc]
  obtain ⟨a₀, a₁, a₂, e, e', e'', c, hc⟩ := Edge.CompStruct.exists_of_simplex (yonedaEquiv τ)
  have hτ₂ : (Edge.mk' (yonedaEquiv (stdSimplex.δ 2 ≫ τ))).IsCartesian q := by
    have he : e.edge = yonedaEquiv (stdSimplex.δ 2 ≫ τ) := by
      rw [← c.d₂, hc, stdSimplex.yonedaEquiv_δ_comp]
    have he' : e'.edge = g.edge := by
      rw [← c.d₀, hc, ← stdSimplex.yonedaEquiv_δ_comp, hτ₀, Equiv.apply_symm_apply]
    have he'' : e''.edge = yonedaEquiv t := by
      rw [← c.d₁, hc, ← stdSimplex.yonedaEquiv_δ_comp, hτ₁]
    have heq : q.app _ e.edge = yonedaEquiv (stdSimplex.δ 2 ≫ ι₀ ≫ Θ) := by
      rw [he, ← yonedaEquiv_comp, Category.assoc, hτq]
    obtain ⟨z, k, hk, hkq⟩ := hl₂ a₁ (by rw [← heq, ← δ_naturality_apply, e.tgt_eq])
    exact ((hg.of_edge_eq he'.symm).left_of_compStruct_of_exists_lift
      (ht.of_edge_eq he''.symm) c ⟨z, k, hk, hkq.trans heq.symm⟩).of_edge_eq he
  obtain ⟨b₀, b₁, b₂, f, f', f'', d, hd⟩ :=
    Edge.CompStruct.exists_of_simplex (yonedaEquiv (ι₁ ≫ S.homotopy))
  have h₂' := (h₂.isCartesian_transport (P 2) hτ₂).of_edge_eq (f' := f)
    (by rw [Edge.mk'_edge, hP, ← hd, d.d₂])
  have h₀' := (h₀.isCartesian_transport (P 0) (hg.of_edge_eq
    (by rw [Edge.mk'_edge, hτ₀, Equiv.apply_symm_apply]))).of_edge_eq (f' := f')
      (by rw [Edge.mk'_edge, hP, ← hd, d.d₀])
  refine (h₂'.of_compStruct h₀' d).of_edge_eq ?_
  rw [Edge.mk'_edge, ← d.d₁, hd, ← hP]
  exact congrArg (fun k ↦ yonedaEquiv (ι₁ ≫ k)) hS

/-- **Detection on components.** Let `θ` be a square whose second row `φ` is the first row of
squares `θ' k` along which `q` satisfies the Segal condition. If pushforward along the vertical
composites of `θ` with the `θ' k` preserves Cartesian edges, then so does pushforward along
`θ`. -/
theorem of_isSegalAlong [Quasicategory B] [CoCartesianFibration q] {ι : Type v} [Finite ι]
    {θ : Δ[1] ⊗ Δ[1] ⟶ B} {θ' : ι → (Δ[1] ⊗ Δ[1] ⟶ B)} (hθ : ∀ k, ι₀ ≫ θ' k = ι₁ ≫ θ)
    (hs : ∀ i : Fin 2,
      IsSegalAlong q fun k ↦ homotopyEdge (hθ k) (stdSimplex.obj₀Equiv.symm i))
    (h : ∀ (k : ι) (Θ : Δ[2] ⊗ Δ[1] ⟶ B), rectangle.face 2 ≫ Θ = (β_ _ _).hom ≫ θ →
      rectangle.face 0 ≫ Θ = (β_ _ _).hom ≫ θ' k →
        PushforwardPreservesCartesian q (rectangle.face 1 ≫ Θ)) :
    PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ) := by
  have := quasicategory_of_innerFibration q
  intro σ hσ hc hσ₀
  have he : (square.edgeSnd σ 1).edge = yonedaEquiv (ι₁ ≫ (β_ _ _).hom ≫ σ) := by
    rw [← square.edgeFst_flip_edge, square.edgeFst_edge, ← stdSimplex.obj₀Equiv_symm_apply,
      lift_const_one_eq_comp_ι₁, Category.id_comp]
  have heq : q.app _ (square.edgeSnd σ 1).edge = yonedaEquiv (ι₁ ≫ θ) := by
    rw [he, ← yonedaEquiv_comp, Category.assoc, Category.assoc, hσ,
      SymmetricCategory.symmetry_assoc]
  have hR (k : ι) := RelativeTransport.nonempty (q := q) (r := 𝟙 Δ[1]) (θ := θ' k)
    (t := yonedaEquiv.symm (square.edgeSnd σ 1).edge)
    (by rw [yonedaEquiv_symm_comp, heq, Equiv.symm_apply_apply, hθ, Category.id_comp])
  let R (k : ι) := (hR k).some
  refine Edge.isCartesian_of_forall_isCartesian_transport hθ hs _ heq R fun k ↦ ?_
  -- Glue the square to the transport of its second vertical edge.
  let τ : Δ[1] ⊗ Δ[1] ⟶ Y := (β_ _ _).hom ≫ (R k).homotopy
  have hτ (i : Fin 2) : (square.edgeSnd τ i).edge =
      yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ (R k).homotopy) := by
    rw [square.edgeSnd_flip_edge, square.edgeFst_edge, stdSimplex.obj₀Equiv_symm_apply]
  obtain ⟨P, hP₂, hP₀⟩ := rectangle.exists_of_squares σ τ
    ((square.δ_rev_tensorHom_id_comp_eq_iff σ τ 1 0).2 (by
      rw [hτ, lift_const_zero_eq_comp_ι₀, Category.id_comp, (R k).ι₀_homotopy,
        Equiv.apply_symm_apply]))
  refine (h k (P ≫ q) (by rw [reassoc_of% hP₂, hσ]) (by
    rw [reassoc_of% hP₀, Category.assoc, (R k).homotopy_comp, id_whiskerRight, Category.id_comp])
    (rectangle.face 1 ≫ P) (Category.assoc _ _ _) (fun i ↦ ?_) (hσ₀.of_edge_eq ?_)).of_edge_eq ?_
  · obtain ⟨x, y, z, e₁, e₂, e₃, c, hc'⟩ := Edge.CompStruct.exists_of_simplex
      (yonedaEquiv (lift (𝟙 Δ[2]) (const (stdSimplex.const 1 i _)) ≫ P))
    have hP (j : Fin 3) : Y.δ j c.simplex = (square.edgeFst (rectangle.face j ≫ P) i).edge := by
      rw [rectangle.edgeFst_face_edge, hc']
    refine (((hc i).of_edge_eq (f' := e₁) (by rw [← c.d₂, hP, hP₂])).of_compStruct
      (((R k).isCoCartesian (stdSimplex.obj₀Equiv.symm i)).of_edge_eq (f' := e₂) ?_) c).of_edge_eq
        (by rw [← c.d₁, hP])
    rw [← c.d₀, hP, hP₀, Edge.mk'_edge, square.edgeFst_flip_edge]
    refine .trans ?_ (square.edgeSnd_edge _ _).symm
    rw [stdSimplex.obj₀Equiv_symm_apply]
  · rw [rectangle.edgeSnd_face_one_zero_edge, hP₂]
  · rw [rectangle.edgeSnd_face_one_one_edge, hP₀, hτ, lift_const_one_eq_comp_ι₁, Category.id_comp,
      Edge.mk'_edge]

end PushforwardPreservesCartesian

/-- The edge `f` satisfies base change along `g` if pushforward along the pushout squares on these
two edges, from the row of `f` to the opposite one, preserves Cartesian edges. -/
def SatisfiesBaseChange (q : Y ⟶ B) (f g : B _⦋1⦌) : Prop :=
  ∀ ⦃θ : Δ[1] ⊗ Δ[1] ⟶ B⦄, IsPushoutSquare θ → (square.edgeFst θ 0).edge = f →
    (square.edgeSnd θ 0).edge = g → PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ)

namespace SatisfiesBaseChange

variable [Quasicategory B] [CoCartesianFibration q]

omit [Quasicategory B] [CoCartesianFibration q] in
/-- Base change along a pushout square. -/
theorem pushforwardPreservesCartesian {f g : B _⦋1⦌} (h : SatisfiesBaseChange q f g)
    {θ : Δ[1] ⊗ Δ[1] ⟶ B} (hθ : IsPushoutSquare θ) (h₁ : (square.edgeFst θ 0).edge = f)
    (h₂ : (square.edgeSnd θ 0).edge = g) : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ) :=
  h hθ h₁ h₂

/-- Base change can be checked on one pushout square. -/
theorem of_isPushoutSquare {θ : Δ[1] ⊗ Δ[1] ⟶ B} (hθ : IsPushoutSquare θ)
    (h : PushforwardPreservesCartesian q ((β_ _ _).hom ≫ θ)) :
    SatisfiesBaseChange q (square.edgeFst θ 0).edge (square.edgeSnd θ 0).edge :=
  fun _ hθ' h₁ h₂ ↦ h.of_isPushoutSquare hθ hθ' h₁ h₂

/-- Equivalences satisfy base change. -/
theorem of_isEquivalence {s s' : B _⦋0⦌} {f : B.Edge s s'} (hf : f.IsEquivalence) (g : B _⦋1⦌) :
    SatisfiesBaseChange q f.edge g := by
  intro θ hθ h₁ _
  have h₀ := (Edge.isEquivalence_iff_of_edge_eq h₁).2 hf
  have h₀' := (square.isPushoutSquare_iff_isEquivalence_edgeFst h₀).1 hθ
  exact .of_isEquivalence (Fin.forall_fin_two.2
    ⟨(Edge.isEquivalence_iff_of_edge_eq (square.edgeSnd_flip_edge θ 0)).2 h₀,
      (Edge.isEquivalence_iff_of_edge_eq (square.edgeSnd_flip_edge θ 1)).2 h₀'⟩)

variable {s s' s'' : B _⦋0⦌}

/-- **Composition in the first variable.** -/
theorem comp_left {f : B.Edge s s'} {f' : B.Edge s' s''} {f'' : B.Edge s s''}
    (c : Edge.CompStruct f f' f'') {θ θ' : Δ[1] ⊗ Δ[1] ⟶ B} (hθ : IsPushoutSquare θ)
    (hθ' : IsPushoutSquare θ') (h₁ : (square.edgeFst θ 0).edge = f.edge)
    (h₁' : (square.edgeFst θ' 0).edge = f'.edge)
    (h₂ : (square.edgeSnd θ' 0).edge = (square.edgeSnd θ 1).edge)
    (h : SatisfiesBaseChange q f.edge (square.edgeSnd θ 0).edge)
    (h' : SatisfiesBaseChange q f'.edge (square.edgeSnd θ 1).edge)
    (hl : HasCartesianLifts q f.edge) (hl' : HasCartesianLifts q f'.edge) :
    SatisfiesBaseChange q f''.edge (square.edgeSnd θ 0).edge := by
  obtain ⟨p, hp₂, hp₀, hp⟩ := rectangle.exists_of_squares_of_compStruct 0 θ θ' h₂.symm h₁ h₁' c
  have hO := (rectangle.isPushoutSquare_paste_horiz_iff p (by rwa [hp₂])).1 (by rwa [hp₀])
  have e₁ : (square.edgeFst (rectangle.face 1 ≫ p) 0).edge = f''.edge := by
    rw [rectangle.edgeFst_face_edge, hp, c.d₁]
  have e₂ : (square.edgeSnd (rectangle.face 1 ≫ p) 0).edge = (square.edgeSnd θ 0).edge := by
    rw [rectangle.edgeSnd_face_one_zero_edge, hp₂]
  have hι : lift (𝟙 Δ[2]) (const (stdSimplex.const 1 0 _)) ≫ p = ι₀ ≫ p := by
    rw [← stdSimplex.obj₀Equiv_symm_apply, lift_const_zero_eq_comp_ι₀, Category.id_comp]
  rw [hι] at hp
  have hface (i : Fin 3) : stdSimplex.δ i ▷ Δ[1] ≫ p = rectangle.face i ≫ p := by
    rw [rectangle.face_def, tensorHom_id]
  rw [← e₁, ← e₂]
  refine of_isPushoutSquare hO ?_
  rw [← hface]
  refine .comp_fst p ?_ ?_ ?_ ?_
  · rw [hface, hp₂]
    exact h hθ h₁ rfl
  · rw [hface, hp₀]
    exact h' hθ' h₁' h₂
  · rwa [stdSimplex.yonedaEquiv_δ_comp, hp, c.d₂]
  · rwa [stdSimplex.yonedaEquiv_δ_comp, hp, c.d₀]

/-- **Composition in the second variable.** -/
theorem comp_right {g : B.Edge s s'} {g' : B.Edge s' s''} {g'' : B.Edge s s''}
    (c : Edge.CompStruct g g' g'') {θ θ' : Δ[1] ⊗ Δ[1] ⟶ B} (hθ : IsPushoutSquare θ)
    (hθ' : IsPushoutSquare θ') (h₂ : (square.edgeSnd θ 0).edge = g.edge)
    (h₂' : (square.edgeSnd θ' 0).edge = g'.edge)
    (h₁ : (square.edgeFst θ' 0).edge = (square.edgeFst θ 1).edge)
    (h : SatisfiesBaseChange q (square.edgeFst θ 0).edge g.edge)
    (h' : SatisfiesBaseChange q (square.edgeFst θ 1).edge g'.edge) :
    SatisfiesBaseChange q (square.edgeFst θ 0).edge g''.edge := by
  obtain ⟨p, hp₂, hp₀, hp⟩ := rectangle.exists_of_squares_of_compStruct 0 ((β_ _ _).hom ≫ θ)
    ((β_ _ _).hom ≫ θ') (by rw [square.edgeSnd_flip_edge, square.edgeSnd_flip_edge, h₁])
    (by rw [square.edgeFst_flip_edge, h₂]) (by rw [square.edgeFst_flip_edge, h₂']) c
  have hO := (rectangle.isPushoutSquare_paste_horiz_iff p
    (by rwa [hp₂, square.isPushoutSquare_flip_iff])).1
      (by rwa [hp₀, square.isPushoutSquare_flip_iff])
  have hO' : IsPushoutSquare ((β_ _ _).hom ≫ rectangle.face 1 ≫ p) :=
    (square.isPushoutSquare_flip_iff _).2 hO
  have e₁ : (square.edgeSnd ((β_ _ _).hom ≫ rectangle.face 1 ≫ p) 0).edge = g''.edge := by
    rw [square.edgeSnd_flip_edge, rectangle.edgeFst_face_edge, hp, c.d₁]
  have e₂ : (square.edgeFst ((β_ _ _).hom ≫ rectangle.face 1 ≫ p) 0).edge =
      (square.edgeFst θ 0).edge := by
    rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_zero_edge, hp₂,
      square.edgeSnd_flip_edge]
  have hface (i : Fin 3) : stdSimplex.δ i ▷ Δ[1] ≫ p = rectangle.face i ≫ p := by
    rw [rectangle.face_def, tensorHom_id]
  rw [← e₁, ← e₂]
  refine of_isPushoutSquare hO' ?_
  rw [SymmetricCategory.symmetry_assoc, ← hface]
  refine .comp p ?_ ?_
  · rw [hface, hp₂]
    exact h hθ rfl h₂
  · rw [hface, hp₀]
    exact h' hθ' h₁ h₂'

/-- **Detection on components.** Base change along `g` can be checked for the composites of `g` with
edges along which `q` satisfies the Segal condition. -/
theorem of_isSegalAlong {ι : Type v} [Finite ι] {θ : Δ[1] ⊗ Δ[1] ⟶ B}
    {θ' : ι → (Δ[1] ⊗ Δ[1] ⟶ B)} (hθP : IsPushoutSquare θ) (hθP' : ∀ k, IsPushoutSquare (θ' k))
    (hθ : ∀ k, ι₀ ≫ θ' k = ι₁ ≫ θ)
    (hs : ∀ i : Fin 2,
      IsSegalAlong q fun k ↦ homotopyEdge (hθ k) (stdSimplex.obj₀Equiv.symm i))
    (h : ∀ (k : ι) {x y z : B _⦋0⦌} (g : B.Edge x y) (g' : B.Edge y z) (g'' : B.Edge x z),
      g.edge = (square.edgeSnd θ 0).edge → g'.edge = (square.edgeSnd (θ' k) 0).edge →
        Edge.CompStruct g g' g'' → SatisfiesBaseChange q (square.edgeFst θ 0).edge g''.edge) :
    SatisfiesBaseChange q (square.edgeFst θ 0).edge (square.edgeSnd θ 0).edge := by
  refine of_isPushoutSquare hθP (.of_isSegalAlong hθ hs fun k Θ h₂ h₀ ↦ ?_)
  have hO := (rectangle.isPushoutSquare_paste_horiz_iff Θ
    (by rwa [h₂, square.isPushoutSquare_flip_iff])).1
      (by rw [h₀, square.isPushoutSquare_flip_iff]; exact hθP' k)
  obtain ⟨x, y, z, g, g', g'', c, hc⟩ := Edge.CompStruct.exists_of_simplex
    (yonedaEquiv (lift (𝟙 Δ[2]) (const (stdSimplex.const 1 0 _)) ≫ Θ))
  have e (i : Fin 3) : B.δ i c.simplex = (square.edgeFst (rectangle.face i ≫ Θ) 0).edge := by
    rw [rectangle.edgeFst_face_edge, hc]
  have := h k g g' g'' (by rw [← c.d₂, e, h₂, square.edgeFst_flip_edge])
    (by rw [← c.d₀, e, h₀, square.edgeFst_flip_edge]) c
    (θ := (β_ _ _).hom ≫ rectangle.face 1 ≫ Θ) ((square.isPushoutSquare_flip_iff _).2 hO)
    (by rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_zero_edge, h₂,
      square.edgeSnd_flip_edge])
    (by rw [square.edgeSnd_flip_edge, ← c.d₁, e])
  rwa [SymmetricCategory.symmetry_assoc] at this

end SatisfiesBaseChange

end SSet
