/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.Relative
public import TauCeti.AlgebraicTopology.Quasicategory.LiftCategory
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# The counit of a relative adjunction as a morphism of maps over the base

Let `L : C ⟶ D` and `R : D ⟶ C` be a relative adjunction over `S`, and let `e : C ⟶ X` be a trivial
fibration over `S` with a section `s`. We write `F = L ∘ s : X ⟶ D` and `V = e ∘ R : D ⟶ X`. The
unit gives `η : 𝟙 ⟶ V ∘ F`. We construct a counit `ε : F ∘ V ⟶ 𝟙` in the homotopy category of maps
`D ⟶ D` over `S` and we prove the triangle identity for `V`.

## Main results

* `SSet.RelativeAdjunction.exists_counit`
* `SSet.LiftCategory.precomp_map_transpose_comp`: transposition of transformations.

## References

* J. Lurie, *Higher Algebra*, Section 7.3.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial MorphismProperty

namespace SSet.RelativeAdjunction

open LiftCategory

variable {C D S X : SSet.{u}} {p : C ⟶ S} {q : D ⟶ S} (L : RelativeAdjunction p q)
  [InnerFibration p] [InnerFibration q]

/-- **The counit and its triangle identity** for a relative adjunction whose source is replaced by
the base of a trivial fibration with a section. -/
theorem exists_counit {e : C ⟶ X} {t : X ⟶ S} [InnerFibration t]
    (he : (monomorphisms SSet.{u}).rlp e) (ht : e ≫ t = p) {s : X ⟶ C} (hs : s ≫ e = 𝟙 X)
    {V : D ⟶ X} (hV : L.right ≫ e = V) (hVt : V ≫ t = q) (hF : (s ≫ L.left) ≫ q = t) :
    ∃ ε : of (p := q) (r := q) (V ≫ s ≫ L.left) (by rw [Category.assoc, hF, hVt]) ⟶
        of (𝟙 D) (Category.id_comp q),
      ∀ (η : Homotopy (𝟙 X) ((s ≫ L.left) ≫ V)) (hη : η.h ≫ t = fst _ _ ≫ t),
        η.h = s ▷ _ ≫ L.unit.h ≫ e →
        ((precomp V t hVt).map (homClass (a := of (𝟙 X) (Category.id_comp t))
          (b := of ((s ≫ L.left) ≫ V) (by rw [Category.assoc, hVt, hF])) η hη) :
            of V hVt ⟶ of (V ≫ (s ≫ L.left) ≫ V)
              (by rw [Category.assoc, Category.assoc, hVt, hF, hVt])) ≫
          (push V hVt q).map ε = 𝟙 (of V hVt) := by
  subst hV
  have hsp : s ≫ p = t := by rw [← ht, reassoc_of% hs]
  obtain ⟨Z, hZ⟩ := exists_homotopy_of_rlp_monomorphisms he (e ≫ s) (𝟙 C)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hZe : Z.h ≫ e = fst _ _ ≫ e := by rw [hZ, Category.assoc, hs, Category.comp_id]
  have hZp : Z.h ≫ p = fst _ _ ≫ p := by rw [← ht, reassoc_of% hZe]
  let ζ : of (p := p) (r := p) (e ≫ s) (by rw [Category.assoc, hsp, ht]) ⟶
    of (𝟙 C) (Category.id_comp p) := homClass Z hZp
  let υ : of (p := p) (r := p) (𝟙 C) (Category.id_comp p) ⟶
    of (L.left ≫ L.right) (by rw [Category.assoc, L.right_comp, L.left_comp]) :=
      homClass L.unit L.unit_comp
  let κ : of (p := q) (r := q) (L.right ≫ L.left)
    (by rw [Category.assoc, L.left_comp, L.right_comp]) ⟶
      of (𝟙 D) (Category.id_comp q) := homClass L.counit L.counit_comp
  have h₁ : of (p := t) (r := p) (e ≫ s ≫ e) (by rw [hs, Category.comp_id, ht]) =
    of e ht := Subtype.ext ((congrArg (e ≫ ·) hs).trans (Category.comp_id e))
  have hζ : (push e ht p).map ζ = eqToHom h₁ := by
    refine (push_map_homClass (a := of (e ≫ s) _) (b := of (𝟙 C) _) e ht Z hZp).trans ?_
    refine homClass_eq_eqToHom h₁ _ _ ((Homotopy.postcomp_h _ _).trans (hZe.trans ?_))
    exact congrArg (fst _ _ ≫ ·) ((congrArg (e ≫ ·) hs).trans (Category.comp_id e)).symm
  have htri : (precomp L.right p L.right_comp).map υ ≫ (push L.right L.right_comp q).map κ =
      𝟙 (of L.right L.right_comp) := by
    have e₁ := precomp_map_homClass (a := of (𝟙 C) (Category.id_comp p))
      (b := of (L.left ≫ L.right) (by rw [Category.assoc, L.right_comp, L.left_comp]))
      L.right L.right_comp L.unit L.unit_comp
    have e₂ := push_map_homClass (b := of (𝟙 D) (Category.id_comp q))
      (a := of (L.right ≫ L.left) (by rw [Category.assoc, L.left_comp, L.right_comp]))
      L.right L.right_comp L.counit L.counit_comp
    refine ((congrArg (· ≫ _) e₁).trans (congrArg (_ ≫ ·) e₂)).trans ?_
    exact (homClass_comp_homClass (a := of L.right L.right_comp)
      (b := of (L.right ≫ L.left ≫ L.right) _) (c := of L.right L.right_comp)
      (H₀₁ := L.unit.precomp L.right) (H₁₂ := L.counit.postcomp L.right)
      (H₀₂ := .mk' (fst _ _ ≫ L.right) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)) _ _
      (by rw [Homotopy.mk'_h, Category.assoc, L.right_comp]) L.triangle L.triangle_comp
      (L.δ_two_triangle.trans (Homotopy.precomp_h _ _).symm)
      (L.δ_zero_triangle.trans (Homotopy.postcomp_h _ _).symm) L.δ_one_triangle).trans
        (homClass_eq_id _ _ (Homotopy.mk'_h _ _ _))
  refine ⟨(precomp L.right q L.right_comp).map ((push L.left L.left_comp p).map ζ) ≫ κ,
    fun η hη hηe ↦ ?_⟩
  have h₂ : of (p := t) (r := t) (𝟙 X) (Category.id_comp t) =
    of (s ≫ 𝟙 C ≫ e) (by rw [Category.id_comp, hs, Category.id_comp]) :=
      Subtype.ext (hs.symm.trans (congrArg (s ≫ ·) (Category.id_comp e).symm))
  have hη' : homClass (a := of (𝟙 X) (Category.id_comp t))
      (b := of ((s ≫ L.left) ≫ L.right ≫ e) (by rw [Category.assoc, hVt, hF])) η hη =
        eqToHom h₂ ≫ (push e ht t).map ((precomp s p hsp).map υ) := by
    have e₁ := precomp_map_homClass (a := of (𝟙 C) (Category.id_comp p))
      (b := of (L.left ≫ L.right) (by rw [Category.assoc, L.right_comp, L.left_comp]))
      s hsp L.unit L.unit_comp
    have e₂ := push_map_homClass (a := (precomp s p hsp).obj (of (𝟙 C) (Category.id_comp p)))
      (b := (precomp s p hsp).obj (of (L.left ≫ L.right)
        (by rw [Category.assoc, L.right_comp, L.left_comp]))) e ht (L.unit.precomp s)
        (by rw [Homotopy.precomp_h, Category.assoc, L.unit_comp, whiskerRight_fst_assoc, hsp])
    refine .trans ?_ (congrArg (eqToHom h₂ ≫ ·) ((congrArg (push e ht t).map e₁).trans e₂)).symm
    refine (homClass_eq_eqToHom_comp h₂ rfl ?_ hη).trans
      (congrArg (eqToHom h₂ ≫ ·) (Category.comp_id _))
    exact hηe.trans (((Homotopy.postcomp_h (L.unit.precomp s) e).trans
      ((congrArg (· ≫ e) (Homotopy.precomp_h _ _)).trans (Category.assoc _ _ _))).symm)
  -- The three factors, before the application of `e`.
  let R' := precomp L.right p L.right_comp
  let M₁ := R'.map ((precomp (e ≫ s) p (by rw [Category.assoc, hsp, ht])).map υ)
  let M₂ := R'.map ((push (L.left ≫ L.right)
    (by rw [Category.assoc, L.right_comp, L.left_comp]) p).map ζ)
  let M₃ := (push L.right L.right_comp q).map κ
  have hN : (precomp (e ≫ s) p (by rw [Category.assoc, hsp, ht])).map υ ≫ (push (L.left ≫ L.right)
      (by rw [Category.assoc, L.right_comp, L.left_comp]) p).map ζ = ζ ≫ υ :=
    (push_map_comp_precomp_map υ ζ).symm.trans
      ((congrArg (· ≫ _) (push_id_map ζ)).trans (congrArg (ζ ≫ ·) (precomp_id_map υ)))
  have hM : M₁ ≫ M₂ ≫ M₃ = R'.map ζ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M₃) ((R'.map_comp _ _).symm.trans
      ((congrArg R'.map hN).trans (R'.map_comp _ _)))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (R'.map ζ ≫ ·) htri).trans (Category.comp_id _))
  have hP : (precomp (L.right ≫ e) t hVt).map ((push e ht t).map ((precomp s p hsp).map υ)) =
      (push e ht q).map M₁ := by
    refine (push_map_precomp_map e ht (L.right ≫ e) hVt _).symm.trans
      (congrArg (push e ht q).map ?_)
    exact (precomp_map_precomp_map s hsp (L.right ≫ e) hVt υ).trans
      (precomp_map_precomp_map (e ≫ s) _ L.right L.right_comp υ).symm
  have hQ : (push (L.right ≫ e) hVt q).map
      ((precomp L.right q L.right_comp).map ((push L.left L.left_comp p).map ζ) ≫ κ) =
        (push e ht q).map (M₂ ≫ M₃) := by
    refine (push_map_push_map L.right L.right_comp e ht _).symm.trans
      (congrArg (push e ht q).map ?_)
    refine (Functor.map_comp _ _ _).trans (congrArg (· ≫ M₃) ?_)
    exact (push_map_precomp_map L.right L.right_comp L.right L.right_comp _).trans
      (congrArg R'.map (push_map_push_map L.left L.left_comp L.right L.right_comp ζ))
  have hE : (push e ht q).map (R'.map ζ) =
      eqToHom (congrArg (precomp L.right t L.right_comp).obj h₁) :=
    (push_map_precomp_map e ht L.right L.right_comp ζ).trans
      ((congrArg (precomp L.right t L.right_comp).map hζ).trans (eqToHom_map _ h₁))
  have hP' := (congrArg (precomp (L.right ≫ e) t hVt).map hη').trans
    ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ h₂) hP))
  refine ((congrArg (· ≫ _) hP').trans (congrArg (_ ≫ ·) hQ)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((push e ht q).map_comp _ _).symm.trans
    ((congrArg (push e ht q).map hM).trans hE))).trans ?_)
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

end SSet.RelativeAdjunction

namespace SSet.LiftCategory

variable {D S X Y : SSet.{u}} {q : D ⟶ S} {t : X ⟶ S} {y : Y ⟶ S}
  [InnerFibration q] [InnerFibration t] [InnerFibration y]

/-- **Transposition along an adjunction.** Let `η : 𝟙 ⟶ V ∘ F` and `ε : F ∘ V ⟶ 𝟙` satisfy the
triangle identity for `V`. Then a transformation `H : T ∘ V ⟶ G` is recovered from the composite
`T ⟶ T ∘ V ∘ F ⟶ G ∘ F`. -/
lemma precomp_map_transpose_comp {F : X ⟶ D} {V : D ⟶ X} (hF : F ≫ q = t) (hV : V ≫ t = q)
    {T : X ⟶ Y} {G : D ⟶ Y} (hT : T ≫ y = t) (hG : G ≫ y = q)
    (η : of (p := t) (r := t) (𝟙 X) (Category.id_comp t) ⟶
      of (F ≫ V) (by rw [Category.assoc, hV, hF]))
    (ε : of (p := q) (r := q) (V ≫ F) (by rw [Category.assoc, hF, hV]) ⟶
      of (𝟙 D) (Category.id_comp q))
    (h : (precomp V t hV).map η ≫ (push V hV q).map ε = 𝟙 (of V hV))
    (H : of (p := y) (r := q) (V ≫ T) (by rw [Category.assoc, hT, hV]) ⟶ of G hG) :
    (precomp V y hV).map ((push T hT t).map η ≫ (precomp F y hF).map H) ≫
      (push G hG q).map ε = H := by
  have h₁ : (precomp V y hV).map ((push T hT t).map η) =
      (push T hT q).map ((precomp V t hV).map η) := (push_map_precomp_map T hT V hV η).symm
  have h₂ : (precomp V y hV).map ((precomp F y hF).map H) =
      (precomp (V ≫ F) y (by rw [Category.assoc, hF, hV])).map H :=
    precomp_map_precomp_map F hF V hV H
  have h₃ : (precomp (V ≫ F) y (by rw [Category.assoc, hF, hV])).map H ≫ (push G hG q).map ε =
      (push (V ≫ T) (by rw [Category.assoc, hT, hV]) q).map ε ≫ H :=
    (push_map_comp_precomp_map H ε).symm.trans (congrArg (_ ≫ ·) (precomp_id_map H))
  have h₄ : (push (V ≫ T) (by rw [Category.assoc, hT, hV]) q).map ε =
      (push T hT q).map ((push V hV q).map ε) := (push_map_push_map V hV T hT ε).symm
  have h₅ : (push T hT q).map ((precomp V t hV).map η) ≫
      (push T hT q).map ((push V hV q).map ε) = 𝟙 _ :=
    ((push T hT q).map_comp _ _).symm.trans ((congrArg (push T hT q).map h).trans
      ((push T hT q).map_id _))
  refine (congrArg (· ≫ _) ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) h₁ h₂))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₃.trans (congrArg (· ≫ H) h₄))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) h₅).trans (Category.id_comp H))

/-- If `η` and `ε` satisfy the triangle identity for `V`, then the composite of `η` with the image
under `V` of `F ⟶ F ∘ V ∘ F ⟶ F` is `η`. -/
lemma comp_push_map_zigzag {F : X ⟶ D} {V : D ⟶ X} (hF : F ≫ q = t) (hV : V ≫ t = q)
    (η : of (p := t) (r := t) (𝟙 X) (Category.id_comp t) ⟶
      of (F ≫ V) (by rw [Category.assoc, hV, hF]))
    (ε : of (p := q) (r := q) (V ≫ F) (by rw [Category.assoc, hF, hV]) ⟶
      of (𝟙 D) (Category.id_comp q))
    (h : (precomp V t hV).map η ≫ (push V hV q).map ε = 𝟙 (of V hV)) :
    η ≫ (push V hV t).map ((push F hF t).map η ≫ (precomp F q hF).map ε) = η := by
  have hFV : (F ≫ V) ≫ t = t := by rw [Category.assoc, hV, hF]
  have h₁ : (push V hV t).map ((push F hF t).map η) = (push (F ≫ V) hFV t).map η :=
    push_map_push_map F hF V hV η
  have h₂ : η ≫ (push (F ≫ V) hFV t).map η = η ≫ (precomp (F ≫ V) t hFV).map η :=
    (congrArg (· ≫ (push (F ≫ V) hFV t).map η) (precomp_id_map η)).symm.trans
      ((push_map_comp_precomp_map η η).symm.trans
      (congrArg (· ≫ _) (push_id_map η)))
  have h₃ : (precomp (F ≫ V) t hFV).map η = (precomp F t hF).map ((precomp V t hV).map η) :=
    (precomp_map_precomp_map V hV F hF η).symm
  have h₄ : (push V hV t).map ((precomp F q hF).map ε) =
      (precomp F t hF).map ((push V hV q).map ε) := push_map_precomp_map V hV F hF ε
  have h₅ : (precomp F t hF).map ((precomp V t hV).map η) ≫
      (precomp F t hF).map ((push V hV q).map ε) = 𝟙 _ :=
    ((precomp F t hF).map_comp _ _).symm.trans ((congrArg (precomp F t hF).map h).trans
      ((precomp F t hF).map_id _))
  refine (congrArg (η ≫ ·) ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) h₁ h₄))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₂.trans
    (congrArg (η ≫ ·) h₃))).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (η ≫ ·) h₅).trans (Category.comp_id η))

/-- Compatibility of the transpose of `L : T ⟶ G ∘ F` with the zigzag `F ⟶ F ∘ V ∘ F ⟶ F`. -/
lemma push_map_comp_precomp_map_transpose {F : X ⟶ D} {V : D ⟶ X} (hF : F ≫ q = t) (hV : V ≫ t = q)
    (η : of (p := t) (r := t) (𝟙 X) (Category.id_comp t) ⟶
      of (F ≫ V) (by rw [Category.assoc, hV, hF]))
    (ε : of (p := q) (r := q) (V ≫ F) (by rw [Category.assoc, hF, hV]) ⟶
      of (𝟙 D) (Category.id_comp q))
    {T : X ⟶ Y} (hT : T ≫ y = t) {G : D ⟶ Y} (hG : G ≫ y = q)
    (L : of (p := y) (r := t) T hT ⟶ of (F ≫ G) (by rw [Category.assoc, hG, hF])) :
    (push T hT t).map η ≫ (precomp F y hF).map
        ((precomp V y hV).map L ≫ (push G hG q).map ε) =
      L ≫ (push G hG t).map ((push F hF t).map η ≫ (precomp F q hF).map ε) := by
  have hFV : (F ≫ V) ≫ t = t := by rw [Category.assoc, hV, hF]
  have hFG : (F ≫ G) ≫ y = t := by rw [Category.assoc, hG, hF]
  have h₁ : (precomp F y hF).map ((precomp V y hV).map L) = (precomp (F ≫ V) y hFV).map L :=
    precomp_map_precomp_map V hV F hF L
  have h₂ : (precomp F y hF).map ((push G hG q).map ε) =
      (push G hG t).map ((precomp F q hF).map ε) := (push_map_precomp_map G hG F hF ε).symm
  have h₃ : (push T hT t).map η ≫ (precomp (F ≫ V) y hFV).map L =
      L ≫ (push (F ≫ G) hFG t).map η :=
    (push_map_comp_precomp_map L η).trans
      (congrArg (· ≫ (push (F ≫ G) hFG t).map η) (precomp_id_map L))
  have h₄ : (push (F ≫ G) hFG t).map η = (push G hG t).map ((push F hF t).map η) :=
    (push_map_push_map F hF G hG η).symm
  refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) h₁ h₂))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₃.trans
    (congrArg (L ≫ ·) h₄))).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (L ≫ ·) (Functor.map_comp _ _ _).symm)

end SSet.LiftCategory
