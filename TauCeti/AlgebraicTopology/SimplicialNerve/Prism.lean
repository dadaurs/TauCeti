/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
import TauCeti.AlgebraicTopology.SimplicialCategory.WideSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening

/-!
# Prisms in the simplicial nerve

Let `C` be a simplicial category and `i ≫ g = f ≫ F` a commutative square in `C`, with
`i : X ⟶ X'`, `F : Y ⟶ Z`, `f : X ⟶ Y` and `g : X' ⟶ Z`. It gives two triangles `(f, F)` and
`(i, g)` in the simplicial nerve of `C`, which have an edge from `X` to `Z` in common. A `3`-simplex
of the simplicial nerve with these two faces, with vertices `X`, `X'`, `Y`, `Z`, consists of a
morphism `f' : X' ⟶ Y` and of homotopies from `f` to `i ≫ f'` and from `g` to `f' ≫ F` whose images
in the mapping simplicial set from `X` to `Z` are homotopic relative to their endpoints. We prove
the direct implication, in terms of simplices of the mapping simplicial sets.

The `3`-simplex is a simplicial functor on the simplicial thickening of a linear order with four
elements. Its mapping simplicial sets are nerves of posets of paths, and we describe simplices of
these nerves by chains of finite subsets.

## Main results

* `CategoryTheory.SimplicialNerve.exists_homotopies_of_prism`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory

universe v u

namespace CategoryTheory.SimplicialNerve

open SimplicialThickening

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section Whisker

variable {J : Type v} [LinearOrder J] (G : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)

/-- Adding a path to the paths from `b` to `c` corresponds to precomposition. -/
private lemma whisker_pathVertex_comp_map {a b : J} (h : a ≤ b) (c : SimplicialThickening J) :
    (λ_ _).inv ≫ (pathVertex (i := ⟨a⟩) (j := ⟨b⟩) h ▷ _) ≫ eComp SSet _ _ c ≫ G.map ⟨a⟩ c =
      G.map ⟨b⟩ c ≫ eHomWhiskerRight SSet ((toFunctor G).map (homOfLE h)) (G.obj c) := by
  rw [G.map_comp, eHomWhiskerRight, eHomEquiv_toFunctor_map]
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
  ext n x
  rfl

/-- Adding a path to the paths from `a` to `b` corresponds to postcomposition. -/
private lemma whisker_comp_pathVertex_map {b c : J} (h : b ≤ c) (a : SimplicialThickening J) :
    (ρ_ _).inv ≫ (_ ◁ pathVertex (i := ⟨b⟩) (j := ⟨c⟩) h) ≫ eComp SSet a _ _ ≫ G.map a ⟨c⟩ =
      G.map a ⟨b⟩ ≫ eHomWhiskerLeft SSet (G.obj a) ((toFunctor G).map (homOfLE h)) := by
  rw [G.map_comp, eHomWhiskerLeft, eHomEquiv_toFunctor_map]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  ext n x
  rfl

private lemma toUnit_eHomEquiv_app {a b : C} (p : a ⟶ b) {K : SSet.{v}} (n : SimplexCategoryᵒᵖ)
    (x : K.obj n) : (toUnit K ≫ eHomEquiv SSet p).app n x =
      (sHom a b).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (homEquiv' a b p) :=
  ConcreteCategory.congr_hom ((eHomEquiv SSet p).naturality
    (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit

end Whisker

section Chain

variable {m : ℕ}

/-- The condition that all sets `S t` are paths from `a` to `b` and increase with `t`. -/
private abbrev IsChain (a b : Fin m) {d : ℕ} (S : Fin (d + 1) → Finset (Fin m)) : Prop :=
  (∀ t, a ∈ S t ∧ b ∈ S t ∧ ∀ k ∈ S t, a ≤ k ∧ k ≤ b) ∧ ∀ t t', t ≤ t' → S t ⊆ S t'

/-- The chain of paths given by a chain of finite sets. -/
private def chain (a b : Fin m) {d : ℕ} (S : Fin (d + 1) → Finset (Fin m)) (hS : IsChain a b S) :
    nerve ((⟨⟨a⟩⟩ : SimplicialThickening (ULift.{v} (Fin m))) ⟶ ⟨⟨b⟩⟩) _⦋d⦌ :=
  { obj t :=
      { I := {x | x.down ∈ S t}
        left := (hS.1 t).1
        right := (hS.1 t).2.1
        left_le k hk := ((hS.1 t).2.2 k.down hk).1
        le_right k hk := ((hS.1 t).2.2 k.down hk).2 }
    map h := InducedCategory.homMk (homOfLE fun _ hk ↦ hS.2 _ _ (leOfHom h) hk) }

private lemma map_chain {m' : ℕ} (φ : Fin m →o Fin m') {a b : Fin m} {d : ℕ}
    {S : Fin (d + 1) → Finset (Fin m)} (hS : IsChain a b S) {S' : Fin (d + 1) → Finset (Fin m')}
    (hS' : IsChain (φ a) (φ b) S') (h : ∀ t, (S t).image φ = S' t) :
    (nerveMap (functorMap φ.uliftMap ⟨⟨a⟩⟩ ⟨⟨b⟩⟩)).app _ (chain.{v} a b S hS) =
      chain (φ a) (φ b) S' hS' :=
  nerve.ext_of_isThin (C := Path (⟨φ a⟩ : ULift.{v} (Fin m')) ⟨φ b⟩) (funext fun t ↦ Path.ext (by
    ext ⟨x⟩
    refine Iff.trans ?_ (Finset.ext_iff.1 (h t) x)
    rw [Finset.mem_image]
    exact ⟨fun ⟨⟨y⟩, hy, hy'⟩ ↦ ⟨y, hy, congrArg ULift.down hy'⟩,
      fun ⟨y, hy, hy'⟩ ↦ ⟨⟨y⟩, hy, congrArg ULift.up hy'⟩⟩))

/-- The path between consecutive elements. -/
private lemma pathVertex_eq {a b : Fin m} (h : a ≤ b) (hab : b.val ≤ a.val + 1) :
    pathVertex (i := (⟨⟨a⟩⟩ : SimplicialThickening (ULift.{v} (Fin m)))) (j := ⟨⟨b⟩⟩) h =
      (SSet.unitHomEquiv _).symm (chain a b (d := 0) (fun _ ↦ {a, b})
        ⟨fun _ ↦ ⟨by simp, by simp, by simp [h]⟩, fun _ _ _ ↦ subset_rfl⟩) := by
  have : Subsingleton (Path (⟨a⟩ : ULift.{v} (Fin m)) ⟨b⟩) :=
    Path.subsingleton_of_forall_not_lt fun k h₁ h₂ ↦ by
      have h₁ : a < k.down := h₁
      have h₂ : k.down < b := h₂
      omega
  exact hom_ext_of_subsingleton _ _

variable (G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin m))) C)

private lemma δ_map_chain {a b : Fin m} {d : ℕ} {S : Fin (d + 2) → Finset (Fin m)}
    (hS : IsChain a b S) (k : Fin (d + 2)) {S' : Fin (d + 1) → Finset (Fin m)}
    (hS' : IsChain a b S')
    (hSS' : ∀ t, S (k.succAbove t) = S' t) :
    (G.obj ⟨⟨a⟩⟩ ⟶[SSet] G.obj ⟨⟨b⟩⟩).δ k ((G.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).app _ (chain a b S hS)) =
      (G.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).app _ (chain a b S' hS') := by
  obtain rfl : (fun t ↦ S (k.succAbove t)) = S' := funext hSS'
  refine (SSet.δ_naturality_apply (G.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩) k _).symm.trans ?_
  exact congrArg ((G.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).app _)
    (nerve.ext_of_isThin (C := Path (⟨a⟩ : ULift.{v} (Fin m)) ⟨b⟩) rfl)

private lemma map_chain_eq_whiskerRight {a b c : Fin m} (h : a ≤ b) (hab : b.val ≤ a.val + 1)
    {d : ℕ} {S : Fin (d + 1) → Finset (Fin m)} (hS : IsChain b c S)
    {S' : Fin (d + 1) → Finset (Fin m)} (hS' : IsChain a c S') (hSS' : ∀ t, S' t = {a, b} ∪ S t) :
    (G.map ⟨⟨a⟩⟩ ⟨⟨c⟩⟩).app _ (chain a c S' hS') =
      (eHomWhiskerRight SSet ((toFunctor G).map (homOfLE h)) _).app _
        ((G.map ⟨⟨b⟩⟩ ⟨⟨c⟩⟩).app _ (chain b c S hS)) := by
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app (op ⦋d⦌) (chain b c S hS))
    (whisker_pathVertex_comp_map G (a := ⟨a⟩) (b := ⟨b⟩) h ⟨⟨c⟩⟩))
  rw [pathVertex_eq h hab]
  refine congrArg ((G.map ⟨⟨a⟩⟩ ⟨⟨c⟩⟩).app _) ?_
  refine nerve.ext_of_isThin (C := Path (⟨a⟩ : ULift.{v} (Fin m)) ⟨c⟩)
    (funext fun t ↦ Path.ext (Set.ext fun ⟨x⟩ ↦ ?_))
  exact (Finset.ext_iff.1 (hSS' t) x).trans Finset.mem_union

private lemma map_chain_eq_whiskerLeft {a b c : Fin m} (h : b ≤ c) (hbc : c.val ≤ b.val + 1)
    {d : ℕ} {S : Fin (d + 1) → Finset (Fin m)} (hS : IsChain a b S)
    {S' : Fin (d + 1) → Finset (Fin m)} (hS' : IsChain a c S') (hSS' : ∀ t, S' t = S t ∪ {b, c}) :
    (G.map ⟨⟨a⟩⟩ ⟨⟨c⟩⟩).app _ (chain a c S' hS') =
      (eHomWhiskerLeft SSet _ ((toFunctor G).map (homOfLE h))).app _
        ((G.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).app _ (chain a b S hS)) := by
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.app (op ⦋d⦌) (chain a b S hS))
    (whisker_comp_pathVertex_map G (b := ⟨b⟩) (c := ⟨c⟩) h ⟨⟨a⟩⟩))
  rw [pathVertex_eq h hbc]
  refine congrArg ((G.map ⟨⟨a⟩⟩ ⟨⟨c⟩⟩).app _) ?_
  refine nerve.ext_of_isThin (C := Path (⟨a⟩ : ULift.{v} (Fin m)) ⟨c⟩)
    (funext fun t ↦ Path.ext (Set.ext fun ⟨x⟩ ↦ ?_))
  exact (Finset.ext_iff.1 (hSS' t) x).trans Finset.mem_union

private lemma homEquiv'_toFunctor_map {a b : Fin m} (h : a ≤ b) (hab : b.val ≤ a.val + 1) (hS) :
    homEquiv' _ _ ((toFunctor G).map (homOfLE h : (⟨a⟩ : ULift.{v} (Fin m)) ⟶ ⟨b⟩)) =
      (G.map ⟨⟨a⟩⟩ ⟨⟨b⟩⟩).app _ (chain a b (d := 0) (fun _ ↦ {a, b}) hS) := by
  refine (congrArg (SSet.unitHomEquiv _) (eHomEquiv_toFunctor_map G (homOfLE h))).trans ?_
  rw [pathVertex_eq h hab]
  rfl

private lemma map_eq_of_eq {J : Type v} [LinearOrder J]
    {G G' : EnrichedFunctor SSet.{v} (SimplicialThickening J) C} (h : G = G') (a b) :
    HEq (G.map a b) (G'.map a b) := by
  rw [h]

/-- The values of a simplicial functor whose restriction along `φ` is given by a functor. -/
private lemma app_chain_of_comp_eq {m' : ℕ}
    (φ : Fin m' →o Fin m) {x y : C} {p : x ⟶ y} {a b : Fin m'}
    {M : nerve ((⟨⟨φ a⟩⟩ : SimplicialThickening (ULift.{v} (Fin m))) ⟶ ⟨⟨φ b⟩⟩) ⟶ (x ⟶[SSet] y)}
    (h : nerveMap (functorMap φ.uliftMap ⟨⟨a⟩⟩ ⟨⟨b⟩⟩) ≫ M = toUnit _ ≫ eHomEquiv SSet p) {d : ℕ}
    {S : Fin (d + 1) → Finset (Fin m')} (hS : IsChain a b S) {S' : Fin (d + 1) → Finset (Fin m)}
    (hS' : IsChain (φ a) (φ b) S') (hSS' : ∀ t, (S t).image φ = S' t) :
    M.app _ (chain _ _ S' hS') =
      (sHom x y).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op (homEquiv' x y p) := by
  rw [← map_chain φ hS hS' hSS']
  exact (congrArg (fun ψ ↦ ψ.app (op ⦋d⦌) (chain a b S hS)) h).trans (toUnit_eHomEquiv_app p _ _)

end Chain

variable {X X' Y Z : C} {i : X ⟶ X'} {g : X' ⟶ Z} {f : X ⟶ Y} {F : Y ⟶ Z}

/-- **Prisms in the simplicial nerve.** A `3`-simplex of the simplicial nerve whose faces opposite
to the vertices `1` and `2` are the triangles given by `f ≫ F` and by `i ≫ g` gives a morphism `f'`,
a homotopy `h` from `f` to `i ≫ f'` and a homotopy `k` from `g` to `f' ≫ F`. The `2`-simplices `s`
and `t` show that the images of `h` and `k` are homotopic relative to their endpoints. -/
theorem exists_homotopies_of_prism (r : (SimplicialNerve C) _⦋3⦌)
    (h₁ : (SimplicialNerve C).δ 1 r = (fromNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f F))
    (h₂ : (SimplicialNerve C).δ 2 r = (fromNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ i g)) :
    ∃ (f' : X' ⟶ Y) (h : (sHom X Y) _⦋1⦌) (k : (sHom X' Z) _⦋1⦌) (s t : (sHom X Z) _⦋2⦌),
      (sHom X Y).δ 1 h = homEquiv' X Y f ∧ (sHom X Y).δ 0 h = homEquiv' X Y (i ≫ f') ∧
      (sHom X' Z).δ 1 k = homEquiv' X' Z g ∧ (sHom X' Z).δ 0 k = homEquiv' X' Z (f' ≫ F) ∧
      (sHom X Z).δ 2 s = (sHom X Z).σ 0 (homEquiv' X Z (f ≫ F)) ∧
      (sHom X Z).δ 0 s = (eHomWhiskerLeft SSet X F).app _ h ∧
      (sHom X Z).δ 2 t = (sHom X Z).σ 0 (homEquiv' X Z (i ≫ g)) ∧
      (sHom X Z).δ 0 t = (eHomWhiskerRight SSet i Z).app _ k ∧
      (sHom X Z).δ 1 s = (sHom X Z).δ 1 t := by
  replace h₁ := h₁.trans (fromNerve_app_apply C _ _)
  replace h₂ := h₂.trans (fromNerve_app_apply C _ _)
  let G : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 4))) C := r
  let ob (a : Fin 3) (E : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C) :=
    E.obj ⟨⟨a⟩⟩
  obtain rfl : X = G.obj ⟨⟨0⟩⟩ := (congrArg (ob 0) h₁).symm
  obtain rfl : X' = G.obj ⟨⟨1⟩⟩ := (congrArg (ob 1) h₂).symm
  obtain rfl : Y = G.obj ⟨⟨2⟩⟩ := (congrArg (ob 1) h₁).symm
  obtain rfl : Z = G.obj ⟨⟨3⟩⟩ := (congrArg (ob 2) h₁).symm
  let φ (k : Fin 4) : Fin 3 →o Fin 4 := (SimplexCategory.δ k).toOrderHom
  have a₀₂ : nerveMap (functorMap (φ 1).uliftMap ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) ≫
      G.map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩ = toUnit _ ≫ eHomEquiv SSet (f ≫ F) :=
    Eq.trans (eq_of_heq (map_eq_of_eq h₁ ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)) (ofFunctor_map_eq _ bot_le)
  have a₀₁ : nerveMap (functorMap (φ 1).uliftMap ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
      G.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩ = toUnit _ ≫ eHomEquiv SSet f :=
    Eq.trans (eq_of_heq (map_eq_of_eq h₁ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)) (ofFunctor_map_eq _ bot_le)
  have a₁₂ : nerveMap (functorMap (φ 1).uliftMap ⟨⟨1⟩⟩ ⟨⟨2⟩⟩) ≫
      G.map ⟨⟨2⟩⟩ ⟨⟨3⟩⟩ = toUnit _ ≫ eHomEquiv SSet F :=
    Eq.trans (eq_of_heq (map_eq_of_eq h₁ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩)) (ofFunctor_map_eq _ le_top)
  have b₀₂ : nerveMap (functorMap (φ 2).uliftMap ⟨⟨0⟩⟩ ⟨⟨2⟩⟩) ≫
      G.map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩ = toUnit _ ≫ eHomEquiv SSet (i ≫ g) :=
    Eq.trans (eq_of_heq (map_eq_of_eq h₂ ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)) (ofFunctor_map_eq _ bot_le)
  have b₀₁ : nerveMap (functorMap (φ 2).uliftMap ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) ≫
      G.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ = toUnit _ ≫ eHomEquiv SSet i :=
    Eq.trans (eq_of_heq (map_eq_of_eq h₂ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩)) (ofFunctor_map_eq _ bot_le)
  have b₁₂ : nerveMap (functorMap (φ 2).uliftMap ⟨⟨1⟩⟩ ⟨⟨2⟩⟩) ≫
      G.map ⟨⟨1⟩⟩ ⟨⟨3⟩⟩ = toUnit _ ≫ eHomEquiv SSet g :=
    Eq.trans (eq_of_heq (map_eq_of_eq h₂ ⟨⟨1⟩⟩ ⟨⟨2⟩⟩)) (ofFunctor_map_eq _ le_top)
  have map_const₀ {x y : C} (a : (sHom x y) _⦋0⦌) :
      (sHom x y).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a := by
    simp [SimplexCategory.const_eq_id]
  have map_const₁ {x y : C} (a : (sHom x y) _⦋0⦌) :
      (sHom x y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a = (sHom x y).σ 0 a :=
    congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ ↦ (sHom x y).map q.op a) (Subsingleton.elim _ _)
  have whiskerRight_app {x y z : C} (p : x ⟶ y) (q : y ⟶ z) :
      (eHomWhiskerRight SSet p z).app _ (homEquiv' y z q) = homEquiv' x z (p ≫ q) := by
    rw [homEquiv'_comp]
    rfl
  let i' := (toFunctor G).map (homOfLE (by exact (by decide : (0 : Fin 4) ≤ 1)) :
    (⟨0⟩ : ULift.{v} (Fin 4)) ⟶ ⟨1⟩)
  let f' := (toFunctor G).map (homOfLE (by exact (by decide : (1 : Fin 4) ≤ 2)) :
    (⟨1⟩ : ULift.{v} (Fin 4)) ⟶ ⟨2⟩)
  let F' := (toFunctor G).map (homOfLE (by exact (by decide : (2 : Fin 4) ≤ 3)) :
    (⟨2⟩ : ULift.{v} (Fin 4)) ⟶ ⟨3⟩)
  have hi' : i' = i := (homEquiv' _ _).injective ((homEquiv'_toFunctor_map G (a := 0) (b := 1)
    (by decide) (by decide) (by decide)).trans ((app_chain_of_comp_eq (φ 2) (a := 0) (b := 1) b₀₁
      (S := fun _ ↦ {0, 1}) (by decide) (by decide) (by decide)).trans (map_const₀ _)))
  have hF' : F' = F := (homEquiv' _ _).injective ((homEquiv'_toFunctor_map G (a := 2) (b := 3)
    (by decide) (by decide) (by decide)).trans ((app_chain_of_comp_eq (φ 1) (a := 1) (b := 2) a₁₂
      (S := fun _ ↦ {1, 2}) (by decide) (by decide) (by decide)).trans (map_const₀ _)))
  let h := (G.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).app _ (chain 0 2 (d := 1) ![{0, 2}, {0, 1, 2}] (by decide))
  let k := (G.map ⟨⟨1⟩⟩ ⟨⟨3⟩⟩).app _ (chain 1 3 (d := 1) ![{1, 3}, {1, 2, 3}] (by decide))
  let s := (G.map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩).app _
    (chain 0 3 (d := 2) ![{0, 3}, {0, 2, 3}, {0, 1, 2, 3}] (by decide))
  let t := (G.map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩).app _
    (chain 0 3 (d := 2) ![{0, 3}, {0, 1, 3}, {0, 1, 2, 3}] (by decide))
  refine ⟨f', h, k, s, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (δ_map_chain G (a := 0) (b := 2) _ 1 (S' := fun _ ↦ {0, 2}) (by decide)
      (by decide)).trans ?_
    exact (app_chain_of_comp_eq (φ 1) (a := 0) (b := 1) a₀₁
      (S := fun _ ↦ {0, 1}) (by decide) (by decide) (by decide)).trans (map_const₀ _)
  · refine (δ_map_chain G (a := 0) (b := 2) _ 0 (S' := fun _ ↦ {0, 1, 2}) (by decide)
      (by decide)).trans ?_
    refine (map_chain_eq_whiskerRight G (a := 0) (b := 1) (c := 2) (by decide) (by decide)
      (S := fun _ ↦ {1, 2}) (by decide) _ (by decide)).trans ?_
    rw [← whiskerRight_app, ← hi']
    exact congrArg ((eHomWhiskerRight SSet _ _).app _) (homEquiv'_toFunctor_map G (a := 1) (b := 2)
      (by decide) (by decide) (by decide)).symm
  · refine (δ_map_chain G (a := 1) (b := 3) _ 1 (S' := fun _ ↦ {1, 3}) (by decide)
      (by decide)).trans ?_
    exact (app_chain_of_comp_eq (φ 2) (a := 1) (b := 2) b₁₂
      (S := fun _ ↦ {1, 2}) (by decide) (by decide) (by decide)).trans (map_const₀ _)
  · refine (δ_map_chain G (a := 1) (b := 3) _ 0 (S' := fun _ ↦ {1, 2, 3}) (by decide)
      (by decide)).trans ?_
    refine (map_chain_eq_whiskerRight G (a := 1) (b := 2) (c := 3) (by decide) (by decide)
      (S := fun _ ↦ {2, 3}) (by decide) _ (by decide)).trans ?_
    rw [← whiskerRight_app, ← hF']
    exact congrArg ((eHomWhiskerRight SSet _ _).app _) (homEquiv'_toFunctor_map G (a := 2) (b := 3)
      (by decide) (by decide) (by decide)).symm
  · refine (δ_map_chain G (a := 0) (b := 3) _ 2 (S' := ![{0, 3}, {0, 2, 3}]) (by decide)
      (by decide)).trans ?_
    exact (app_chain_of_comp_eq (φ 1) (a := 0) (b := 2) a₀₂ (S := ![{0, 2}, {0, 1, 2}])
      (S' := ![{0, 3}, {0, 2, 3}]) (by decide) (by decide) (by decide)).trans (map_const₁ _)
  · refine (δ_map_chain G (a := 0) (b := 3) _ 0 (S' := ![{0, 2, 3}, {0, 1, 2, 3}]) (by decide)
      (by decide)).trans ?_
    refine (map_chain_eq_whiskerLeft G (a := 0) (b := 2) (c := 3) (by decide) (by decide)
      (S := ![{0, 2}, {0, 1, 2}]) (by decide) _ (by decide)).trans ?_
    rw [← hF']
  · refine (δ_map_chain G (a := 0) (b := 3) _ 2 (S' := ![{0, 3}, {0, 1, 3}]) (by decide)
      (by decide)).trans ?_
    exact (app_chain_of_comp_eq (φ 2) (a := 0) (b := 2) b₀₂ (S := ![{0, 2}, {0, 1, 2}])
      (S' := ![{0, 3}, {0, 1, 3}]) (by decide) (by decide) (by decide)).trans (map_const₁ _)
  · refine (δ_map_chain G (a := 0) (b := 3) _ 0 (S' := ![{0, 1, 3}, {0, 1, 2, 3}]) (by decide)
      (by decide)).trans ?_
    refine (map_chain_eq_whiskerRight G (a := 0) (b := 1) (c := 3) (by decide) (by decide)
      (S := ![{1, 3}, {1, 2, 3}]) (by decide) _ (by decide)).trans ?_
    rw [← hi']
  · exact (δ_map_chain G (a := 0) (b := 3) _ 1 (S' := ![{0, 3}, {0, 1, 2, 3}]) (by decide)
      (by decide)).trans (δ_map_chain G (a := 0) (b := 3) _ 1 (by decide) (by decide)).symm

end CategoryTheory.SimplicialNerve
