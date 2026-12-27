/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence

/-!
# Fully faithful and essentially surjective functors of quasicategories

A map of quasicategories is a categorical equivalence exactly when it is fully faithful and
essentially surjective. The path fibration `X ×_Y isom Y ⟶ Y` of a map `f : X ⟶ Y` replaces it by
an inner fibration which is surjective on vertices when `f` is essentially surjective. It is fully
faithful together with `f`, and a fully faithful inner fibration lifts against boundaries of
positive dimension.

## Main results

* `SSet.rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map`: an inner fibration
  to a quasicategory is a trivial fibration when it is surjective on vertices and induces weak
  homotopy equivalences of right mapping spaces.
* `SSet.isWeakHomotopyEquivalence_map_pathTarget`, `SSet.exists_pathTarget_app_eq`: mapping spaces
  and vertices of the path fibration.
* `SSet.QCat.isCategoricalEquivalence_of_rlp_pathTarget`: a map is a categorical equivalence if its
  path fibration is a trivial fibration.
* `SSet.QCat.isCategoricalEquivalence_iff`: the characterization of categorical equivalences.

Full faithfulness is stated with `SSet.IsWeakHomotopyEquivalence`, which implies the condition
`SSet.IsFullyFaithful` on realizations.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.10 and Definition 1.1.5.14.
* A. Joyal, *The theory of quasi-categories and its applications*.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Simplicial Opposite

universe u

namespace SSet

variable {X Y : SSet.{u}}

/-- An inner fibration to a quasicategory which is surjective on vertices and induces weak homotopy
equivalences of right mapping spaces is a trivial fibration. -/
theorem rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p]
    (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y p))
    (hp : Function.Surjective (p.app (op ⦋0⦌))) : (monomorphisms SSet.{u}).rlp p := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨_ | n⟩
  · refine ⟨fun {t b} _ ↦ ?_⟩
    obtain ⟨x, hx⟩ := hp (yonedaEquiv b)
    refine ⟨⟨⟨yonedaEquiv.symm x, by ext, ?_⟩⟩⟩
    rw [yonedaEquiv_symm_comp, hx, Equiv.symm_apply_apply]
  · exact rightMappingSpace.hasLiftingProperty_boundary_succ p h n

/-- The faces of a map out of `∂Δ[1]` are its values at the vertices. -/
private lemma yonedaEquiv_ι_comp {Z : SSet.{u}} (g : (∂Δ[1] : SSet.{u}) ⟶ Z) (j : Fin 2) :
    yonedaEquiv (boundary.ι (n := 0) j ≫ g) = g.app _ (boundary.vertex 0 (j.succAbove 0)) := by
  rw [yonedaEquiv_comp, ← boundary.map_const_yonedaEquiv_ι]
  congr 1
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
  rw [this, op_id]
  exact (congrArg (fun k : (∂Δ[1] : SSet.{u}) _⦋0⦌ ⟶ _ ↦ (ConcreteCategory.hom k) _)
    ((∂Δ[1] : SSet.{u}).map_id _)).symm

/-- Maps to `Fun(∂Δ[1], Y)` agree when they agree after evaluation at both vertices. -/
private lemma ihom_boundary_one_hom_ext {Z : SSet.{u}}
    {a b : Z ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y}
    (h : ∀ i, a ≫ evalAt (boundary.vertex 0 i) Y = b ≫ evalAt (boundary.vertex 0 i) Y) :
    a = b := by
  apply (ihomSwapEquiv _ _ _).injective
  refine boundary.hom_ext fun j ↦ yonedaEquiv.injective ?_
  rw [yonedaEquiv_ι_comp, yonedaEquiv_ι_comp]
  apply (ihomObj₀Equiv _ _).injective
  rw [ihomObj₀Equiv_ihomSwapEquiv_app, ihomObj₀Equiv_ihomSwapEquiv_app, h]

variable (Y) in
/-- The source of an equivalence. -/
noncomputable abbrev isomSource : (isom Y : SSet.{u}) ⟶ Y :=
  (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 0) Y

variable (Y) in
/-- The target of an equivalence. -/
noncomputable abbrev isomTarget : (isom Y : SSet.{u}) ⟶ Y :=
  (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm 1) Y

/-- Families of equivalences with prescribed sources and targets extend along inner horn
inclusions. -/
private lemma exists_lift_isom [Y.Quasicategory] {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i)
    (hn : i < Fin.last (n + 2)) (t : (Λ[n + 2, i] : SSet.{u}) ⟶ isom Y) (a b : Δ[n + 2] ⟶ Y)
    (ha : t ≫ isomSource Y = Λ[n + 2, i].ι ≫ a) (hb : t ≫ isomTarget Y = Λ[n + 2, i].ι ≫ b) :
    ∃ l : Δ[n + 2] ⟶ isom Y,
      Λ[n + 2, i].ι ≫ l = t ∧ l ≫ isomSource Y = a ∧ l ≫ isomTarget Y = b := by
  have : InnerFibration (isom Y).ι := by rw [isom_def]; infer_instance
  let e : Δ[n + 2] ⟶ (ihom (∂Δ[1] : SSet.{u})).obj Y := (ihomSwapEquiv _ _ _).symm
    (boundary.descOne ((ihomObj₀Equiv _ Y).symm a) ((ihomObj₀Equiv _ Y).symm b))
  have he₀ : e ≫ evalAt (boundary.vertex 0 0) Y = a := by
    have h := yonedaEquiv_ι_comp (boundary.descOne ((ihomObj₀Equiv _ Y).symm a)
      ((ihomObj₀Equiv _ Y).symm b)) 1
    rw [boundary.ι_one_comp_descOne, Equiv.apply_symm_apply] at h
    rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm
  have he₁ : e ≫ evalAt (boundary.vertex 0 1) Y = b := by
    have h := yonedaEquiv_ι_comp (boundary.descOne ((ihomObj₀Equiv _ Y).symm a)
      ((ihomObj₀Equiv _ Y).symm b)) 0
    rw [boundary.ι_zero_comp_descOne, Equiv.apply_symm_apply] at h
    rw [← ihomObj₀Equiv_ihomSwapEquiv_app, Equiv.apply_symm_apply]
    exact ((Equiv.symm_apply_eq _).1 h).symm
  have hv (j : Fin 2) : ∂Δ[1].ι.app _ (boundary.vertex.{u} 0 j) = stdSimplex.obj₀Equiv.symm j :=
    boundary.vertex_val 0 j
  have sq : CommSq t Λ[n + 2, i].ι ((isom Y).ι ≫ (pre ∂Δ[1].ι).app Y) e := ⟨by
    refine ihom_boundary_one_hom_ext fun j ↦ ?_
    simp only [Category.assoc, pre_app_comp_evalAt]
    rw [hv]
    fin_cases j
    · exact ha.trans (congrArg _ he₀.symm)
    · exact hb.trans (congrArg _ he₁.symm)⟩
  have := innerFibrations.comp_mem _ _ (mem_innerFibrations (isom Y).ι)
    (mem_innerFibrations ((pre ∂Δ[1].ι).app Y)) _ (horn_ι_mem_innerHornInclusions h0 hn)
  have hl (j : Fin 2) : sq.lift ≫ (isom Y).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm j) Y =
      e ≫ evalAt (boundary.vertex 0 j) Y := by
    rw [← hv, ← pre_app_comp_evalAt]
    simpa only [Category.assoc] using sq.fac_right =≫ evalAt (boundary.vertex 0 j) Y
  exact ⟨sq.lift, sq.fac_left, (hl 0).trans he₀, (hl 1).trans he₁⟩

/-- The path fibration of `f`: pairs of a point `x` of `X` and an equivalence of `Y` out of its
image, sent to the target of the equivalence. -/
noncomputable abbrev pathTarget (f : X ⟶ Y) : pullback f (isomSource Y) ⟶ Y :=
  pullback.snd _ _ ≫ isomTarget Y

instance [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    InnerFibration (pathTarget f) := by
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {t b} sq ↦ ?_⟩
  -- Extend the first component, and then the family of equivalences, whose sources and targets
  -- are prescribed.
  obtain ⟨a, ha⟩ := Quasicategory.hornFilling h0 hn (t ≫ pullback.fst _ _)
  obtain ⟨l, hl, hl₀, hl₁⟩ := exists_lift_isom h0 hn (t ≫ pullback.snd _ _) (a ≫ f) b
    (by rw [Category.assoc, ← pullback.condition, ← Category.assoc, ha, Category.assoc])
    (by rw [Category.assoc, sq.w])
  exact ⟨⟨{
    l := pullback.lift a l hl₀.symm
    fac_left := by ext1 <;> simp [ha, hl]
    fac_right := by rw [← Category.assoc, pullback.lift_snd, hl₁] }⟩⟩

/-- The path fibration of `f` induces weak homotopy equivalences of right mapping spaces between
vertices over `x` and `y` if `f` does so between `x` and `y`. -/
theorem isWeakHomotopyEquivalence_map_pathTarget [Y.Quasicategory] (f : X ⟶ Y)
    (x y : (pullback f (isomSource Y)) _⦋0⦌)
    (h : IsWeakHomotopyEquivalence (rightMappingSpace.map ((pullback.fst f (isomSource Y)).app _ x)
      ((pullback.fst f (isomSource Y)).app _ y) f)) :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y (pathTarget f)) := by
  have h₀ := isom.rlp_evalAt (C := Y) 0
  have h₁ := isom.rlp_evalAt (C := Y) 1
  have hw {A B : SSet.{u}} {g : A ⟶ B} (hg : (monomorphisms SSet.{u}).rlp g) (a b : A _⦋0⦌) :
      IsWeakHomotopyEquivalence (rightMappingSpace.map a b g) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms (rightMappingSpace.rlp_map hg a b)
  have := hw (MorphismProperty.pullback_fst f (isomSource Y) h₀) x y
  have h₂ : IsWeakHomotopyEquivalence
      (rightMappingSpace.map x y (pullback.fst f (isomSource Y) ≫ f)) := by
    rw [rightMappingSpace.map_comp]
    infer_instance
  rw [pullback.condition, rightMappingSpace.map_comp] at h₂
  let H := pullback.snd f (isomSource Y)
  have := hw h₀ (H.app _ x) (H.app _ y)
  have := hw h₁ (H.app _ x) (H.app _ y)
  have := IsWeakHomotopyEquivalence.of_postcomp (rightMappingSpace.map x y H)
    (rightMappingSpace.map _ _ (isomSource Y))
  rw [rightMappingSpace.map_comp]
  infer_instance

/-- An equivalence `f x ⟶ y` is a vertex of the path fibration of `f` over `y`. -/
theorem exists_pathTarget_app_eq (f : X ⟶ Y) {x : X _⦋0⦌} {y : Y _⦋0⦌} (e : Edge (f.app _ x) y)
    (he : e.IsEquivalence) : ∃ z : (pullback f (isomSource Y)) _⦋0⦌,
      (pullback.fst f (isomSource Y)).app _ z = x ∧ (pathTarget f).app _ z = y := by
  let w : (isom Y : SSet.{u}) _⦋0⦌ := ⟨(ihomObj₀Equiv _ Y).symm (yonedaEquiv.symm e.edge), by
    rw [mem_isom_obj_zero_iff, Equiv.apply_symm_apply]
    have h : stdSimplex.edge 1 0 1 (Fin.zero_le _) = yonedaEquiv (𝟙 Δ[1]) := by
      ext i
      fin_cases i <;> rfl
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
    rw [Edge.mk'_edge, h, ← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
  have hw₀ : (isomSource Y).app _ w = f.app _ x :=
    (evalAt_app_ihomObj₀Equiv_symm _ _).trans e.yonedaEquiv_symm_edge_app_zero
  have hw₁ : (isomTarget Y).app _ w = y :=
    (evalAt_app_ihomObj₀Equiv_symm _ _).trans e.yonedaEquiv_symm_edge_app_one
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm w) (by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hw₀])), ?_, ?_⟩
  · rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pullback.lift_snd_assoc, yonedaEquiv_symm_comp, hw₁,
      Equiv.apply_symm_apply]

/-- The path fibration of a map which is surjective up to equivalence and induces weak homotopy
equivalences of right mapping spaces is a trivial fibration. -/
private lemma rlp_pathTarget [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : ∀ x y : X _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y f))
    (hf : ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (e : Edge (f.app _ x) y), e.IsEquivalence) :
    (monomorphisms SSet.{u}).rlp (pathTarget f) := by
  refine rlp_monomorphisms_of_isWeakHomotopyEquivalence_rightMappingSpace_map _
    (fun x y ↦ isWeakHomotopyEquivalence_map_pathTarget f x y (h _ _)) fun y ↦ ?_
  obtain ⟨x, e, he⟩ := hf y
  obtain ⟨z, -, hz⟩ := exists_pathTarget_app_eq f e he
  exact ⟨z, hz⟩

namespace QCat

/-- A map of quasicategories is a categorical equivalence if its path fibration is a trivial
fibration. -/
theorem isCategoricalEquivalence_of_rlp_pathTarget {X Y : QCat.{u}} (f : X ⟶ Y)
    (hq : (monomorphisms SSet.{u}).rlp (pathTarget f.hom)) : IsCategoricalEquivalence f := by
  have := quasicategory_of_innerFibration (pathTarget f.hom)
  let P : QCat.{u} := ⟨pullback f.hom (isomSource Y.obj), this⟩
  let π : P ⟶ X := ObjectProperty.homMk (pullback.fst _ _)
  let q : P ⟶ Y := ObjectProperty.homMk (pathTarget f.hom)
  let c : Y.obj ⟶ isom Y.obj := Subcomplex.lift _ (isom.range_constMaps_le (C := Y.obj))
  have hc₀ : c ≫ isomSource Y.obj = 𝟙 _ := by simp [c]
  have hc₁ : c ≫ isomTarget Y.obj = 𝟙 _ := by simp [c]
  let s : X ⟶ P := ObjectProperty.homMk (pullback.lift (𝟙 _) (f.hom ≫ c) (by
    rw [Category.assoc, hc₀, Category.comp_id, Category.id_comp]))
  have hsπ : s ≫ π = 𝟙 X := by
    ext1
    exact pullback.lift_fst _ _ _
  have hsq : s ≫ q = f := by
    ext1
    exact (pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans ((congrArg _ hc₁).trans (Category.comp_id _)))
  have hs : IsCategoricalEquivalence s :=
    .of_comp_right (g := π) (.of_rlp_monomorphisms
      (MorphismProperty.pullback_fst _ _ (isom.rlp_evalAt (C := Y.obj) 0))) (hsπ ▸ .id X)
  exact hsq ▸ hs.comp (.of_rlp_monomorphisms hq)

/-- **A map of quasicategories is a categorical equivalence exactly when it is fully faithful and
essentially surjective**: it induces weak homotopy equivalences of right mapping spaces, and every
vertex of the target receives an equivalence from a vertex of the image. -/
theorem isCategoricalEquivalence_iff {X Y : QCat.{u}} (f : X ⟶ Y) :
    IsCategoricalEquivalence f ↔
      (∀ x y : X.obj _⦋0⦌, IsWeakHomotopyEquivalence (rightMappingSpace.map x y f.hom)) ∧
      ∀ y : Y.obj _⦋0⦌, ∃ (x : X.obj _⦋0⦌) (e : Edge (f.hom.app _ x) y), e.IsEquivalence := by
  refine ⟨fun hf ↦ ⟨hf.isWeakHomotopyEquivalence_rightMappingSpace_map, hf.exists_isEquivalence⟩,
    fun ⟨h, hf⟩ ↦ ?_⟩
  exact isCategoricalEquivalence_of_rlp_pathTarget f (rlp_pathTarget f.hom h hf)

end QCat

end SSet
