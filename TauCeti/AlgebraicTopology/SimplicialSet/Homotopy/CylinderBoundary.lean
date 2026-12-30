/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# The boundary of a relative cylinder

Let `i : K₀ ⟶ K` be a monomorphism of simplicial sets. We consider the union of the two ends of the
cylinder `K × Δ[1]` with the cylinder `K₀ × Δ[1]`, and construct maps out of its products with a
simplicial set by gluing. This is used to construct homotopies relative to `K₀`.

## Main definitions and results

* `SSet.cylinderBoundary i`: the union of the ends with the cylinder on `K₀`.
* `SSet.cylinderBoundary.exists_desc`, `SSet.cylinderBoundary.exists_whiskerRight_desc`: the gluing
  of maps.
* `SSet.cylinderBoundary.hom_ext`, `SSet.cylinderBoundary.whiskerRight_hom_ext`

## References

* J. Lurie, *Higher Topos Theory*, §2.1.2.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {K₀ K X Y Z : SSet.{u}} (i : K₀ ⟶ K)

/-- The union of the two ends of the cylinder `K × Δ[1]` with the cylinder `K₀ × Δ[1]`. -/
noncomputable def cylinderBoundary : (K ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (Subcomplex.range ι₀ ⊔ Subcomplex.range ι₁) ⊔ Subcomplex.range (i ▷ Δ[1])

namespace cylinderBoundary

/-- The inclusion of the end at `0`. -/
noncomputable def inl : K ⟶ (cylinderBoundary i : SSet) :=
  Subcomplex.lift ι₀ (le_sup_left.trans le_sup_left)

/-- The inclusion of the end at `1`. -/
noncomputable def inr : K ⟶ (cylinderBoundary i : SSet) :=
  Subcomplex.lift ι₁ (le_sup_right.trans le_sup_left)

/-- The inclusion of the cylinder on `K₀`. -/
noncomputable def side : K₀ ⊗ Δ[1] ⟶ (cylinderBoundary i : SSet) :=
  Subcomplex.lift (i ▷ Δ[1]) le_sup_right

@[reassoc (attr := simp)]
lemma inl_ι : inl i ≫ (cylinderBoundary i).ι = ι₀ := Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
lemma inr_ι : inr i ≫ (cylinderBoundary i).ι = ι₁ := Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
lemma side_ι : side i ≫ (cylinderBoundary i).ι = i ▷ Δ[1] := Subcomplex.lift_ι _ _

private lemma exists_app_eq {n : SimplexCategoryᵒᵖ} (x : (cylinderBoundary i : SSet).obj n) :
    (∃ k, (inl i).app n k = x) ∨ (∃ k, (inr i).app n k = x) ∨ ∃ z, (side i).app n z = x := by
  obtain ⟨x, (⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨z, rfl⟩⟩ := x
  · exact .inl ⟨k, rfl⟩
  · exact .inr (.inl ⟨k, rfl⟩)
  · exact .inr (.inr ⟨z, rfl⟩)

/-- The vertices of the boundary are the vertices of the two ends. -/
lemma exists_app_zero_eq (x : (cylinderBoundary i : SSet) _⦋0⦌) :
    (∃ k, (inl i).app _ k = x) ∨ ∃ k, (inr i).app _ k = x := by
  obtain h | h | ⟨⟨z, t⟩, rfl⟩ := exists_app_eq i x
  · exact .inl h
  · exact .inr h
  · obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases t
    · exact .inl ⟨i.app _ z, Subtype.ext (Prod.ext rfl rfl)⟩
    · exact .inr ⟨i.app _ z, Subtype.ext (Prod.ext rfl rfl)⟩

variable {i}

/-- Maps out of the boundary are determined on the ends and on the side. -/
lemma hom_ext {f g : (cylinderBoundary i : SSet) ⟶ X} (h₀ : inl i ≫ f = inl i ≫ g)
    (h₁ : inr i ≫ f = inr i ≫ g) (h : side i ≫ f = side i ≫ g) : f = g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨z, rfl⟩ := exists_app_eq i x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) k
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) k
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) z

/-- Maps out of a product with the boundary are determined on the ends and on the side. -/
lemma whiskerRight_hom_ext {f g : (cylinderBoundary i : SSet) ⊗ Y ⟶ X}
    (h₀ : inl i ▷ Y ≫ f = inl i ▷ Y ≫ g) (h₁ : inr i ▷ Y ≫ f = inr i ▷ Y ≫ g)
    (h : side i ▷ Y ≫ f = side i ▷ Y ≫ g) : f = g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨x, y⟩
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨z, rfl⟩ := exists_app_eq i x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ n) ((k, y) : (K ⊗ Y : SSet).obj n)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) ((k, y) : (K ⊗ Y : SSet).obj n)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app h n)
      ((z, y) : ((K₀ ⊗ Δ[1]) ⊗ Y : SSet).obj n)

/-- **Gluing.** Maps on the two ends and on the cylinder over `K₀` which agree on the intersections
extend to the boundary. -/
theorem exists_whiskerRight_desc [Mono i] (h₀ h₁ : K ⊗ Y ⟶ X) (h : (K₀ ⊗ Δ[1]) ⊗ Y ⟶ X)
    (e₀ : i ▷ Y ≫ h₀ = ι₀ ▷ Y ≫ h) (e₁ : i ▷ Y ≫ h₁ = ι₁ ▷ Y ≫ h) :
    ∃ H : (cylinderBoundary i : SSet) ⊗ Y ⟶ X,
      inl i ▷ Y ≫ H = h₀ ∧ inr i ▷ Y ≫ H = h₁ ∧ side i ▷ Y ≫ H = h := by
  let R {n : SimplexCategoryᵒᵖ} (x : (cylinderBoundary i : SSet).obj n) (y : Y.obj n)
      (w : X.obj n) : Prop :=
    (∃ k, (inl i).app n k = x ∧ h₀.app n (k, y) = w) ∨
      (∃ k, (inr i).app n k = x ∧ h₁.app n (k, y) = w) ∨
        ∃ z, (side i).app n z = x ∧ h.app n (z, y) = w
  have e₀' {n : SimplexCategoryᵒᵖ} (k : K₀.obj n) (y : Y.obj n) :
      h₀.app n (i.app n k, y) = h.app n (ι₀.app n k, y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e₀ n) ((k, y) : (K₀ ⊗ Y : SSet).obj n)
  have e₁' {n : SimplexCategoryᵒᵖ} (k : K₀.obj n) (y : Y.obj n) :
      h₁.app n (i.app n k, y) = h.app n (ι₁.app n k, y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e₁ n) ((k, y) : (K₀ ⊗ Y : SSet).obj n)
  have hi (n : SimplexCategoryᵒᵖ) : Function.Injective (i.app n) :=
    (mono_iff_injective _).1 inferInstance
  have key₀ {n : SimplexCategoryᵒᵖ} {k : K.obj n} {z : (K₀ ⊗ Δ[1] : SSet).obj n}
      (hk : (inl i).app n k = (side i).app n z) (y : Y.obj n) :
      h₀.app n (k, y) = h.app n (z, y) := by
    have h₁ : ι₀.app n k = (i ▷ Δ[1]).app n z := congrArg Subtype.val hk
    obtain ⟨z, t⟩ := z
    obtain rfl : k = i.app n z := congrArg Prod.fst h₁
    refine (e₀' z y).trans (congrArg (fun a ↦ h.app n (a, y)) (Prod.ext rfl ?_))
    have h₂ := congrArg Prod.snd h₁
    exact h₂
  have key₁ {n : SimplexCategoryᵒᵖ} {k : K.obj n} {z : (K₀ ⊗ Δ[1] : SSet).obj n}
      (hk : (inr i).app n k = (side i).app n z) (y : Y.obj n) :
      h₁.app n (k, y) = h.app n (z, y) := by
    have h₂ : ι₁.app n k = (i ▷ Δ[1]).app n z := congrArg Subtype.val hk
    obtain ⟨z, t⟩ := z
    obtain rfl : k = i.app n z := congrArg Prod.fst h₂
    refine (e₁' z y).trans (congrArg (fun a ↦ h.app n (a, y)) (Prod.ext rfl ?_))
    have h₃ := congrArg Prod.snd h₂
    exact h₃
  have key {n : SimplexCategoryᵒᵖ} {k k' : K.obj n} (hk : (inl i).app n k = (inr i).app n k') :
      False := by
    obtain ⟨⟨m⟩⟩ := n
    have h₁ : ι₀.app _ k = ι₁.app _ k' := congrArg Subtype.val hk
    have h₂ := (ι₀_app_snd_apply k 0).symm.trans ((congrArg
      (fun x : (K ⊗ Δ[1] : SSet) _⦋m⦌ ↦ x.2 (0 : Fin (m + 1))) h₁).trans (ι₁_app_snd_apply k' 0))
    exact absurd h₂ (by simp)
  have hR {n : SimplexCategoryᵒᵖ} {x : (cylinderBoundary i : SSet).obj n} {y : Y.obj n}
      {w w' : X.obj n} (hw : R x y w) (hw' : R x y w') : w = w' := by
    obtain ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ := hw <;>
      obtain ⟨k', hk, rfl⟩ | ⟨k', hk, rfl⟩ | ⟨z', hk, rfl⟩ := hw'
    · exact congrArg (fun a ↦ h₀.app n (a, y)) (congrArg Prod.fst (congrArg Subtype.val hk)).symm
    · exact (key hk.symm).elim
    · exact key₀ hk.symm y
    · exact (key hk).elim
    · exact congrArg (fun a ↦ h₁.app n (a, y)) (congrArg Prod.fst (congrArg Subtype.val hk)).symm
    · exact key₁ hk.symm y
    · exact (key₀ hk y).symm
    · exact (key₁ hk y).symm
    · have hz := congrArg Subtype.val hk
      refine congrArg (fun a ↦ h.app n (a, y)) (Prod.ext (hi n (congrArg Prod.fst hz)).symm
        (congrArg Prod.snd hz).symm)
  have hR' {n : SimplexCategoryᵒᵖ} (x : (cylinderBoundary i : SSet).obj n) (y : Y.obj n) :
      ∃ w, R x y w := by
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨z, rfl⟩ := exists_app_eq i x
    · exact ⟨_, .inl ⟨k, rfl, rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨k, rfl, rfl⟩)⟩
    · exact ⟨_, .inr (.inr ⟨z, rfl, rfl⟩)⟩
  have hRm {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) {x : (cylinderBoundary i : SSet).obj n}
      {y : Y.obj n} {w : X.obj n} (hw : R x y w) :
      R ((cylinderBoundary i : SSet).map a x) (Y.map a y) (X.map a w) := by
    obtain ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨z, rfl, rfl⟩ := hw
    · exact .inl ⟨K.map a k, (inl i).naturality_apply a k,
        h₀.naturality_apply a ((k, y) : (K ⊗ Y : SSet).obj n)⟩
    · exact .inr (.inl ⟨K.map a k, (inr i).naturality_apply a k,
        h₁.naturality_apply a ((k, y) : (K ⊗ Y : SSet).obj n)⟩)
    · exact .inr (.inr ⟨(K₀ ⊗ Δ[1] : SSet).map a z, (side i).naturality_apply a z,
        h.naturality_apply a ((z, y) : ((K₀ ⊗ Δ[1]) ⊗ Y : SSet).obj n)⟩)
  let H : (cylinderBoundary i : SSet) ⊗ Y ⟶ X :=
    { app n := ↾fun x ↦ (hR' x.1 x.2).choose
      naturality n m a := ConcreteCategory.hom_ext _ _ fun x ↦
        hR (hR' _ _).choose_spec (hRm a (hR' x.1 x.2).choose_spec) }
  refine ⟨H, ?_, ?_, ?_⟩ <;> refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ ?_)
  · exact hR (hR' _ _).choose_spec (.inl ⟨x.1, rfl, rfl⟩)
  · exact hR (hR' _ _).choose_spec (.inr (.inl ⟨x.1, rfl, rfl⟩))
  · exact hR (hR' _ _).choose_spec (.inr (.inr ⟨x.1, rfl, rfl⟩))

/-- Maps on the two ends and on the cylinder over `K₀` which agree on the intersections extend to
the boundary. -/
theorem exists_desc [Mono i] (h₀ h₁ : K ⟶ X) (h : K₀ ⊗ Δ[1] ⟶ X) (e₀ : i ≫ h₀ = ι₀ ≫ h)
    (e₁ : i ≫ h₁ = ι₁ ≫ h) :
    ∃ H : (cylinderBoundary i : SSet) ⟶ X, inl i ≫ H = h₀ ∧ inr i ≫ H = h₁ ∧ side i ≫ H = h := by
  obtain ⟨H, h₂, h₃, h₄⟩ := exists_whiskerRight_desc (i := i) (Y := 𝟙_ SSet) ((ρ_ _).hom ≫ h₀)
    ((ρ_ _).hom ≫ h₁) ((ρ_ _).hom ≫ h)
    (by rw [rightUnitor_naturality_assoc, rightUnitor_naturality_assoc, e₀])
    (by rw [rightUnitor_naturality_assoc, rightUnitor_naturality_assoc, e₁])
  refine ⟨(ρ_ _).inv ≫ H, ?_, ?_, ?_⟩
  · rw [rightUnitor_inv_naturality_assoc, h₂, Iso.inv_hom_id_assoc]
  · rw [rightUnitor_inv_naturality_assoc, h₃, Iso.inv_hom_id_assoc]
  · rw [rightUnitor_inv_naturality_assoc, h₄, Iso.inv_hom_id_assoc]

end cylinderBoundary

end SSet

end
