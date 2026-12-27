/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.SimplicialNerve.HornThickening.Basic

/-!
# Triangles in the simplicial nerve

A triangle in the simplicial nerve of a simplicial category `C` with edges `f : x ⟶ y`,
`g : y ⟶ z` and `k : x ⟶ z` is the same as an edge from `k` to `f ≫ g` in the mapping simplicial set
from `x` to `z`. We construct the triangle from the edge
(`CategoryTheory.SimplicialNerve.exists_compStruct`).

The simplicial functor `C[Δ²] ⥤ C` is obtained from the one which is given by the strict composite
`x ⟶ y ⟶ z`, by changing its value on the mapping simplicial set from `0` to `2`, which is a
1-simplex. This does not affect the restriction to the horn `C[Λ²₁]`, which only contains the final
vertex of this 1-simplex.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory

universe v u

namespace CategoryTheory.SimplicialNerve

open SimplicialThickening TauCeti

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The linear order with three elements. -/
private abbrev J₃ := ULift.{v} (Fin 3)

private abbrev c₃ : J₃.{v} := ⟨1⟩

open scoped Classical in
/-- Whether the paths of a chain from `0` to `2` pass through `1`. -/
private noncomputable def throughHom {i j : J₃.{v}} {d : ℕ} (x : ComposableArrows (Path i j) d) :
    Fin (d + 1) →o Fin 2 where
  toFun t := if c₃ ∈ (x.obj t).I then 1 else 0
  monotone' := fun _ _ h ↦ by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (monotone_chain x h h₁) h₂
    · exact Fin.zero_le _
    · exact le_rfl

/-- Whether a chain of paths from `0` to `2` passes through `1`, as a simplex of `Δ[1]`. -/
private noncomputable def through {i j : J₃.{v}} : nerve (Path i j) ⟶ Δ[1] where
  app n := ↾fun x ↦ SSet.stdSimplex.objMk (m := n) (throughHom x)
  naturality _ _ _ := rfl

private lemma yonedaEquiv_symm_app_const {K : SSet.{v}} (w : K _⦋1⦌) (n : SimplexCategoryᵒᵖ)
    (a : Fin 2) (φ : Fin (n.unop.len + 1) →o Fin 2) (h : ∀ t, φ t = a) :
    (SSet.yonedaEquiv.symm w).app n (SSet.stdSimplex.objMk φ) =
      K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ a).op w) := by
  obtain rfl : φ = OrderHom.const _ a := OrderHom.ext _ _ (funext h)
  rw [← Functor.map_comp_apply]
  rfl

variable {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z}

private lemma toUnit_eHomEquiv_app {a b : C} (f : a ⟶ b) {X : SSet.{v}} (n : SimplexCategoryᵒᵖ)
    (s : X.obj n) : (toUnit X ≫ eHomEquiv SSet f).app n s =
      (sHom a b).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (homEquiv' a b f) := by
  have := ConcreteCategory.congr_hom ((eHomEquiv SSet f).naturality
    (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
  exact this

variable (e : (sHom x z).Edge (homEquiv' x z k) (homEquiv' x z (f ≫ g)))

/-- The value of the simplicial functor of a triangle on the mapping simplicial set from `0` to
`2`. -/
private noncomputable def longMap : nerve (Path (⊥ : J₃.{v}) ⊤) ⟶ sHom x z :=
  through ≫ SSet.yonedaEquiv.symm e.edge

private lemma longMap_app_of_mem {n : SimplexCategoryᵒᵖ} (s : (nerve (Path (⊥ : J₃.{v}) ⊤)).obj n)
    (h : ∀ t, c₃ ∈ (s.obj t).I) : (longMap e).app n s =
      (toUnit _ ≫ eHomEquiv SSet (f ≫ g)).app n s := by
  have hδ : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
    ext t
    fin_cases t
    rfl
  rw [toUnit_eHomEquiv_app, ← e.tgt_eq, SimplicialObject.δ, hδ]
  exact yonedaEquiv_symm_app_const e.edge n 1 (throughHom s) fun t ↦ ite_eq_left (h t)

private lemma longMap_app_of_notMem {n : SimplexCategoryᵒᵖ}
    (s : (nerve (Path (⊥ : J₃.{v}) ⊤)).obj n) (h : ∀ t, c₃ ∉ (s.obj t).I) :
    (longMap e).app n s = (toUnit _ ≫ eHomEquiv SSet k).app n s := by
  have hδ : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
    ext t
    fin_cases t
    rfl
  rw [toUnit_eHomEquiv_app, ← e.src_eq, SimplicialObject.δ, hδ]
  exact yonedaEquiv_symm_app_const e.edge n 0 (throughHom s) fun t ↦ ite_eq_right (h t)

variable (f g) in
/-- The composable pair `x ⟶ y ⟶ z`. -/
private abbrev pair : J₃.{v} ⥤ C :=
  (Monotone.functor (f := (ULift.down : J₃.{v} → _)) fun _ _ h ↦ h) ⋙ ComposableArrows.mk₂ f g

private lemma comp_ofFunctor_pair_map {a b : SimplicialThickening J₃.{v}} (h : a.as ≤ b.as)
    (φ : 𝟙_ SSet.{v} ⟶ (a ⟶[SSet] b)) :
    φ ≫ (ofFunctor (pair f g)).map a b = eHomEquiv SSet ((pair f g).map (homOfLE h)) := by
  rw [ofFunctor_map_eq _ h, comp_toUnit_assoc, toUnit_unit, Category.id_comp]

private lemma comp_longMap (φ : 𝟙_ SSet.{v} ⟶ nerve (Path (⊥ : J₃.{v}) ⊤))
    (h : ∀ n t, c₃ ∉ ((φ.app n PUnit.unit).obj t).I) : φ ≫ longMap e = eHomEquiv SSet k := by
  have : φ ≫ longMap e = φ ≫ toUnit _ ≫ eHomEquiv SSet k := by
    ext n ⟨⟩
    exact longMap_app_of_notMem e _ (h n)
  rw [this, comp_toUnit_assoc, toUnit_unit, Category.id_comp]

private instance (i j : ULift.{v} (Fin 2)) : Subsingleton (Path i j) :=
  Path.subsingleton_of_forall_not_lt fun k hik hkj ↦ by
    have h₁ : i.down.val < k.down.val := hik
    have h₂ : k.down.val < j.down.val := hkj
    omega

private abbrev J₂ := ULift.{v} (Fin 2)

/-- A 1-simplex of the simplicial nerve is the edge of its underlying morphism. -/
private lemma eq_edgeMk_edge
    (T : EnrichedFunctor SSet.{v} (SimplicialThickening J₂.{v}) C) :
    T = (edgeMk ((toFunctor T).map (homOfLE (by exact Fin.zero_le _) :
      (⟨0⟩ : J₂.{v}) ⟶ ⟨1⟩))).edge := by
  refine ((functorEquiv.apply_symm_apply T).symm.trans (functorEquiv_apply _)).trans ?_
  rw [edgeMk_edge]
  refine Eq.trans (congrArg ofFunctor ?_) (fromNerve_app_apply C (op ⦋1⦌) _).symm
  rw [functorEquiv_symm_apply]
  refine Functor.ext (fun ⟨i⟩ ↦ by fin_cases i <;> rfl) fun ⟨i⟩ ⟨j⟩ h ↦ ?_
  have h' : i ≤ j := (leOfHom h : (⟨i⟩ : J₂.{v}) ≤ ⟨j⟩)
  fin_cases i <;> fin_cases j
  · exact ((toFunctor T).map_id _).trans (by simp; rfl)
  · refine Eq.trans ?_ (by simp; rfl)
    rfl
  · exact absurd h' (by decide)
  · exact ((toFunctor T).map_id _).trans (by simp; rfl)

include e in
/-- **Triangles in the simplicial nerve.** An edge from `k` to `f ≫ g` in the mapping simplicial set
gives a triangle in the simplicial nerve with edges `f`, `g` and `k`. -/
theorem nonempty_compStruct :
    Nonempty (SSet.Edge.CompStruct (edgeMk f) (edgeMk g) (edgeMk k)) := by
  let G := ofFunctor (pair f g)
  let F := (HornThickening.ι J₃.{v} c₃).comp SSet G
  obtain ⟨m, hm, hm'⟩ : ∃ m : ∀ a b : J₃.{v}, (SimplicialThickening.mk a ⟶[SSet] .mk b) ⟶
      (G.obj (.mk a) ⟶[SSet] G.obj (.mk b)), m ⊥ ⊤ = longMap e ∧
        ∀ a b, ¬ (a = ⊥ ∧ b = ⊤) → m a b = G.map (.mk a) (.mk b) := by
    classical
    let m₀ : ∀ p : J₃.{v} × J₃.{v}, (SimplicialThickening.mk p.1 ⟶[SSet] .mk p.2) ⟶
      (G.obj (.mk p.1) ⟶[SSet] G.obj (.mk p.2)) := fun p ↦ G.map (.mk p.1) (.mk p.2)
    refine ⟨fun a b ↦ Function.update m₀ (⊥, ⊤) (longMap e) (a, b), Function.update_self .., ?_⟩
    exact fun a b h ↦ Function.update_of_ne (fun h' ↦ h (Prod.ext_iff.1 h')) _ _
  have hF (a b : J₃.{v}) : (hornHom c₃ a b).ι ≫ m a b = F.map ⟨a⟩ ⟨b⟩ := by
    by_cases h : a = ⊥ ∧ b = ⊤
    · obtain ⟨rfl, rfl⟩ := h
      rw [hm]
      ext n ⟨s, hs⟩
      rw [hornHom_bot_top] at hs
      refine (longMap_app_of_mem e s fun t ↦ ?_).trans ?_
      · obtain ⟨⟨k⟩, h₁, h₂, hk, -⟩ | ⟨⟨k⟩, h₁, h₂, hk⟩ := (mem_hornPaths_iff c₃ s).1 hs
        · have h₁ : (0 : Fin 3) < k := h₁
          have h₂ : k < (2 : Fin 3) := h₂
          exact absurd (congrArg ULift.up (by omega : k = 1)) hk
        · have h₁ : (0 : Fin 3) < k := h₁
          have h₂ : k < (2 : Fin 3) := h₂
          obtain rfl : k = 1 := by omega
          exact monotone_chain s (Fin.zero_le t) hk
      · exact ConcreteCategory.congr_hom (congrArg (fun φ ↦ NatTrans.app φ n)
          (ofFunctor_map_eq (pair f g) (i := .mk ⊥) (j := .mk ⊤) bot_le).symm) s
    · rw [hm' a b h]
      rfl
  let H : (SimplicialNerve C) _⦋2⦌ := HornThickening.extend F m hF
  refine ⟨SSet.Edge.CompStruct.mk H ?_ ?_ ?_⟩
  · refine (eq_edgeMk_edge _).trans ?_
    change (edgeMk (x := x) (y := y) _).edge = _
    refine congrArg (fun f ↦ (edgeMk f).edge) ((eHomEquiv SSet).injective ?_)
    refine (eHomEquiv_toFunctor_map _ _).trans ?_
    refine (congrArg (fun φ ↦ _ ≫ _ ≫ φ) (hm' ⟨0⟩ ⟨1⟩ (by rintro ⟨-, h⟩; cases h))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (comp_ofFunctor_pair_map (by exact Fin.zero_le _) _)
  · refine (eq_edgeMk_edge _).trans ?_
    change (edgeMk (x := y) (y := z) _).edge = _
    refine congrArg (fun f ↦ (edgeMk f).edge) ((eHomEquiv SSet).injective ?_)
    refine (eHomEquiv_toFunctor_map _ _).trans ?_
    refine (congrArg (fun φ ↦ _ ≫ _ ≫ φ) (hm' ⟨1⟩ ⟨2⟩ (by rintro ⟨h, -⟩; cases h))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (comp_ofFunctor_pair_map (by exact Fin.le_last _) _)
  · refine (eq_edgeMk_edge _).trans ?_
    change (edgeMk (x := x) (y := z) _).edge = _
    refine congrArg (fun f ↦ (edgeMk f).edge) ((eHomEquiv SSet).injective ?_)
    refine (eHomEquiv_toFunctor_map _ _).trans ?_
    refine (congrArg (fun φ ↦ _ ≫ _ ≫ φ) hm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (comp_longMap e _ fun n t ↦ ?_)
    rintro ⟨⟨i⟩, -, hi⟩
    have hi : (SimplexCategory.δ (1 : Fin 3)) i = 1 := congrArg ULift.down hi
    exact Fin.succAbove_ne 1 i hi

/-- Composition in the homotopy category of the simplicial nerve of `C` is given by composition in
`C`. -/
theorem homMk_edgeMk_comp (f : x ⟶ y) (g : y ⟶ z) :
    SSet.HomotopyCategory.homMk (edgeMk f) ≫ SSet.HomotopyCategory.homMk (edgeMk g) =
      SSet.HomotopyCategory.homMk (edgeMk (f ≫ g)) :=
  have ⟨h⟩ := nonempty_compStruct (.id (homEquiv' x z (f ≫ g)))
  SSet.HomotopyCategory.homMk_comp_homMk h

/-- Morphisms of `C` which are joined by an edge of the mapping simplicial set agree in the homotopy
category of the simplicial nerve. -/
theorem homMk_edgeMk_eq {f f' : x ⟶ y} (e : (sHom x y).Edge (homEquiv' x y f) (homEquiv' x y f')) :
    SSet.HomotopyCategory.homMk (edgeMk f) = SSet.HomotopyCategory.homMk (edgeMk f') := by
  have ⟨h⟩ := nonempty_compStruct (f := f') (g := 𝟙 y) (k := f)
    (e.ofEq rfl (by rw [Category.comp_id]))
  have ⟨h'⟩ := nonempty_compStruct (f := f') (g := 𝟙 y) (k := f')
    (.ofEq (.id _) rfl (by rw [Category.comp_id]))
  exact (SSet.HomotopyCategory.homMk_comp_homMk h).symm.trans
    (SSet.HomotopyCategory.homMk_comp_homMk h')

/-- The class of the edge of an identity is an identity. -/
theorem homMk_edgeMk_id (x : C) :
    SSet.HomotopyCategory.homMk (edgeMk (𝟙 x)) = 𝟙 (SSet.HomotopyCategory.mk _) := by
  obtain ⟨h, hh⟩ := edgeMk_surjective (SSet.Edge.id ((vertexEquiv C).symm x))
  have hid := (congrArg SSet.HomotopyCategory.homMk hh).trans (SSet.HomotopyCategory.homMk_id _)
  have := homMk_edgeMk_comp (𝟙 x) h
  rw [Category.id_comp, hid, Category.comp_id] at this
  exact this

/-- **Homotopy equivalences are equivalences in the simplicial nerve.** Let `f : x ⟶ y` and
`g : y ⟶ x` be morphisms of a simplicial category `C` such that the identities are joined to
`f ≫ g` and to `g ≫ f` by edges of the mapping simplicial sets. Then `f` is an equivalence in the
simplicial nerve of `C`. -/
theorem isEquivalence_edgeMk [(SimplicialNerve C).Quasicategory] {f : x ⟶ y} {g : y ⟶ x}
    (e : (sHom x x).Edge (homEquiv' x x (𝟙 x)) (homEquiv' x x (f ≫ g)))
    (e' : (sHom y y).Edge (homEquiv' y y (𝟙 y)) (homEquiv' y y (g ≫ f))) :
    (edgeMk f).IsEquivalence := by
  rw [SSet.Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
  refine ⟨SSet.HomotopyCategory.homMk (edgeMk g), ?_, ?_⟩
  · rw [homMk_edgeMk_comp, ← homMk_edgeMk_eq e, homMk_edgeMk_id]
  · rw [homMk_edgeMk_comp, ← homMk_edgeMk_eq e', homMk_edgeMk_id]

end CategoryTheory.SimplicialNerve
