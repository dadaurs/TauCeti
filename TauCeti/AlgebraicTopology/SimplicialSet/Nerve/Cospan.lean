/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Horn
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Insertion
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract

/-!
# Posets whose limits are pullbacks

Let `A` be a preorder with elements `a ≤ c` and `b ≤ c` such that every element of `A` is above
`a` or `b`, and is above `c` as soon as it is above both. The cospan `a ⟶ c ⟵ b` is a deformation
retract of the nerve of `A`, and its inclusion `Λ[2, 2] ⟶ nerve A` is left anodyne
(`CategoryTheory.nerve.leftAnodyneExtensions_cospan`). Hence limits over `nerve A` are pullbacks.

We also record that two maps to the nerve of a preorder, one of which is pointwise below the
other, are homotopic (`CategoryTheory.nerve.homotopyOfLE`).
-/

public section

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.nerve

variable {P : Type u} [Preorder P] {X : SSet.{u}}

section

variable (f g : X ⟶ nerve P) (h : ∀ x : X _⦋0⦌, nerveEquiv (f.app _ x) ≤ nerveEquiv (g.app _ x))

/-- The value at the start of an edge of a standard simplex is at most the value at its end. -/
lemma le_of_edge_stdSimplex {n : ℕ} {s t : (Δ[n] : SSet.{u}) _⦋0⦌}
    (e : (Δ[n] : SSet.{u}).Edge s t) :
    s 0 ≤ t 0 := by
  have h := stdSimplex.monotone_apply e.edge (Fin.zero_le 1)
  have hs := congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.src_eq
  have ht := congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.tgt_eq
  rw [← hs, ← ht]
  exact h

/-- The homotopy between pointwise comparable maps to the nerve of a preorder, as a map out of
the cylinder. -/
noncomputable def cylinderOfLE : (X ⊗ Δ[1] : SSet.{u}) ⟶ nerve P :=
  homOfVertex (fun x ↦ if x.2 0 = 0 then nerveEquiv (f.app _ x.1) else nerveEquiv (g.app _ x.1))
    fun x y e ↦ by
      have hf : nerveEquiv (f.app _ x.1) ≤ nerveEquiv (f.app _ y.1) :=
        le_of_edge f (e.map (fst X Δ[1]))
      have hg : nerveEquiv (g.app _ x.1) ≤ nerveEquiv (g.app _ y.1) :=
        le_of_edge g (e.map (fst X Δ[1]))
      have hxy : x.2 0 ≤ y.2 0 := le_of_edge_stdSimplex (e.map (snd X Δ[1]))
      split_ifs with h₁ h₂ h₂
      · exact hf
      · exact hf.trans (h _)
      · exact (h₁ (le_antisymm (hxy.trans h₂.le) (Fin.zero_le _))).elim
      · exact hg

lemma nerveEquiv_cylinderOfLE_app (x : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    nerveEquiv ((cylinderOfLE f g h).app _ x) =
      if x.2 0 = 0 then nerveEquiv (f.app _ x.1) else nerveEquiv (g.app _ x.1) :=
  nerveEquiv_homOfVertex_app _ _ _

/-- Pointwise comparable maps to the nerve of a preorder are homotopic. -/
noncomputable def homotopyOfLE : SSet.Homotopy f g :=
  Homotopy.mk' (cylinderOfLE f g h)
    (hom_ext_of_preorder fun x ↦ (nerveEquiv_cylinderOfLE_app f g h _).trans (ite_eq_left rfl))
    (hom_ext_of_preorder fun x ↦ (nerveEquiv_cylinderOfLE_app f g h _).trans
      (ite_eq_right (show ¬ (1 : Fin 2) = 0 by decide)))

@[simp]
lemma homotopyOfLE_h : (homotopyOfLE f g h).h = cylinderOfLE f g h := by
  simp [homotopyOfLE]

/-- The homotopy between comparable maps is constant where the two maps agree. -/
lemma whiskerRight_comp_cylinderOfLE {Y : SSet.{u}} (j : Y ⟶ X) (hj : j ≫ f = j ≫ g) :
    j ▷ Δ[1] ≫ cylinderOfLE f g h = fst _ _ ≫ j ≫ g := by
  refine hom_ext_of_preorder fun x ↦ (nerveEquiv_cylinderOfLE_app f g h _).trans ?_
  split_ifs
  · exact congrArg (fun k ↦ nerveEquiv (k.app _ x.1)) hj
  · rfl

end

section

variable {a b c : P} (hac : a ≤ c) (hbc : b ≤ c)

/-- The cospan `a ⟶ c ⟵ b` in the nerve of a preorder. -/
noncomputable def cospan : (Λ[2, 2] : SSet.{u}) ⟶ nerve P :=
  horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm (leEdge hac).edge)
    (SSet.yonedaEquiv.symm (leEdge hbc).edge)
    (by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        (leEdge hac).tgt_eq, (leEdge hbc).tgt_eq])

@[reassoc (attr := simp)]
lemma ι₀₂_cospan : horn₂₂.ι₀₂ ≫ cospan hac hbc = SSet.yonedaEquiv.symm (leEdge hac).edge :=
  horn₂₂.isPushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma ι₁₂_cospan : horn₂₂.ι₁₂ ≫ cospan hac hbc = SSet.yonedaEquiv.symm (leEdge hbc).edge :=
  horn₂₂.isPushout.inr_desc _ _ _

lemma cospan_app_source_zero :
    (cospan hac hbc).app _ ((Λ[2, 2] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₀₂)) = vert a := by
  rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, ι₀₂_cospan, Equiv.apply_symm_apply]
  exact (leEdge hac).src_eq

lemma cospan_app_source_one :
    (cospan hac hbc).app _ ((Λ[2, 2] : SSet.{u}).δ 1 (SSet.yonedaEquiv horn₂₂.ι₁₂)) = vert b := by
  rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, ι₁₂_cospan, Equiv.apply_symm_apply]
  exact (leEdge hbc).src_eq

lemma cospan_app_target :
    (cospan hac hbc).app _ ((Λ[2, 2] : SSet.{u}).δ 0 (SSet.yonedaEquiv horn₂₂.ι₀₂)) = vert c := by
  rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, ι₀₂_cospan, Equiv.apply_symm_apply]
  exact (leEdge hac).tgt_eq

/-- Let `a ≤ c` and `b ≤ c` in a preorder, and let `χ` be a monotone map to `{0, 1, 2}` sending
`a`, `b`, `c` to `0`, `1`, `2`, such that the elements over `0`, `1`, `2` lie above `a`, `b`, `c`
and no element over `0` lies below an element over `1`. The inclusion of the cospan `a ⟶ c ⟵ b` in
the nerve is left anodyne. -/
theorem leftAnodyneExtensions_cospan (χ : P →o Fin 3) (ha : χ a = 0) (hb : χ b = 1) (hc : χ c = 2)
    (h₀ : ∀ w, χ w = 0 → a ≤ w) (h₁ : ∀ w, χ w = 1 → b ≤ w) (h₂ : ∀ w, χ w = 2 → c ≤ w)
    (h₀₁ : ∀ w w', χ w = 0 → χ w' = 1 → ¬ w ≤ w') :
    leftAnodyneExtensions (cospan hac hbc) := by
  let k : nerve P ⟶ (Λ[2, 2] : SSet.{u}) := Subcomplex.lift (toStdSimplex χ.monotone.functor) (by
    rintro ⟨⟨n⟩⟩ _ ⟨s, rfl⟩
    refine (mem_horn_iff _ _).2 fun h ↦ ?_
    have hv (i : Fin 3) (hi : i ≠ 2) : ∃ j, χ (s.obj j) = i := by
      obtain ⟨j, hj⟩ | hj := h.symm ▸ Set.mem_univ i
      · exact ⟨j, (toStdSimplex_app_apply χ.monotone.functor s j).symm.trans hj⟩
      · exact (hi hj).elim
    obtain ⟨j, hj⟩ := hv 0 (by decide)
    obtain ⟨j', hj'⟩ := hv 1 (by decide)
    obtain hjj | hjj := le_total j j'
    · exact h₀₁ _ _ hj hj' (s.monotone hjj)
    · have := χ.monotone (s.monotone hjj)
      rw [hj, hj'] at this
      exact absurd this (by decide))
  have hk : k ≫ Λ[2, 2].ι = toStdSimplex χ.monotone.functor := Subcomplex.lift_ι _ _
  have hr : cospan hac hbc ≫ k = 𝟙 _ := by
    rw [← cancel_mono Λ[2, 2].ι, Category.assoc, hk]
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · rw [ι₀₂_cospan_assoc, Category.id_comp, horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun j ↦ ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine (toStdSimplex_app_apply χ.monotone.functor _ j).trans ?_
      fin_cases j
      · exact ha
      · exact hc
    · rw [ι₁₂_cospan_assoc, Category.id_comp, horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      refine stdSimplex.ext _ _ fun j ↦ ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine (toStdSimplex_app_apply χ.monotone.functor _ j).trans ?_
      fin_cases j
      · exact hb
      · exact hc
  have hle (x : (nerve P) _⦋0⦌) :
      nerveEquiv ((k ≫ cospan hac hbc).app _ x) ≤
        nerveEquiv ((𝟙 (nerve P) : nerve P ⟶ nerve P).app _ x) := by
    have hx : (k.app _ x).val 0 = χ (nerveEquiv x) :=
      (congrArg (fun f ↦ f.app _ x 0) hk).trans (toStdSimplex_app_apply χ.monotone.functor x 0)
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    obtain h | h | h := horn₂₂.vertex_cases (k.app _ x)
    · rw [h, cospan_app_source_zero]
      refine h₀ _ (hx.symm.trans ?_)
      rw [h, horn₂₂.δ_one_yonedaEquiv_ι₀₂, horn.const_val_apply]
    · rw [h, cospan_app_source_one]
      refine h₁ _ (hx.symm.trans ?_)
      rw [h, horn₂₂.δ_one_yonedaEquiv_ι₁₂, horn.const_val_apply]
    · rw [h, cospan_app_target]
      refine h₂ _ (hx.symm.trans ?_)
      rw [h]
      rfl
  refine leftAnodyneExtensions_of_homotopy hr (homotopyOfLE _ _ hle) ?_
  rw [homotopyOfLE_h,
    whiskerRight_comp_cylinderOfLE _ _ _ _ (by rw [reassoc_of% hr, Category.comp_id]),
    Category.comp_id]

end

end CategoryTheory.nerve
