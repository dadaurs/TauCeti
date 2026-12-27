/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
import TauCeti.AlgebraicTopology.SimplicialNerve.Projection

/-!
# Homotopic morphisms of a simplicial category

A triangle in the simplicial nerve of a simplicial category `C` with edges `f : x ⟶ y`, `g : y ⟶ z`
and `k : x ⟶ z` gives an edge from `k` to `f ≫ g` in the mapping simplicial set from `x` to `z`,
which is the image of the nondegenerate edge of `𝔠[Δ²](0, 2) = Δ¹`. This is the converse of
`CategoryTheory.SimplicialNerve.nonempty_compStruct`. If the simplicial nerve is a quasicategory, it
follows that two morphisms of `C` have the same class in the homotopy category of the simplicial
nerve exactly when they are joined by an edge of the mapping simplicial set.

## Main results

* `CategoryTheory.SimplicialNerve.nonempty_compStruct_iff`.
* `CategoryTheory.SimplicialNerve.homMk_edgeMk_eq_iff`.

## References

* J. Lurie, *Higher Topos Theory*, §1.1.5.
-/

public section

open CategoryTheory EnrichedCategory SimplicialCategory Opposite Simplicial SSet

universe v u

namespace CategoryTheory.SimplicialNerve

open SimplicialThickening

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The morphism of `C` given by an edge of the simplicial nerve. -/
private noncomputable def mor (T : (SimplicialNerve C) _⦋1⦌) : T.obj ⟨⟨0⟩⟩ ⟶ T.obj ⟨⟨1⟩⟩ :=
  (toFunctor T).map (homOfLE (by exact Fin.zero_le _) : (⟨0⟩ : ULift.{v} (Fin 2)) ⟶ ⟨1⟩)

private lemma edgeMk_mor (T : (SimplicialNerve C) _⦋1⦌) : (edgeMk (mor T)).edge = T :=
  (eq_edgeMk_edge T).symm

private lemma mor_eq (T : (SimplicialNerve C) _⦋1⦌) {x y : C} (f : x ⟶ y)
    (h : (edgeMk f).edge = T) : ∃ (hx : T.obj ⟨⟨0⟩⟩ = x) (hy : T.obj ⟨⟨1⟩⟩ = y),
      mor T = eqToHom hx ≫ f ≫ eqToHom hy.symm := by
  have hx : T.obj ⟨⟨0⟩⟩ = x := (vertexEquiv C).symm.injective
    ((edgeMk (mor T)).src_eq.symm.trans ((congrArg _ ((edgeMk_mor T).trans h.symm)).trans
      (edgeMk f).src_eq))
  have hy : T.obj ⟨⟨1⟩⟩ = y := (vertexEquiv C).symm.injective
    ((edgeMk (mor T)).tgt_eq.symm.trans ((congrArg _ ((edgeMk_mor T).trans h.symm)).trans
      (edgeMk f).tgt_eq))
  refine ⟨hx, hy, ?_⟩
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact edgeMk_injective (Edge.ext ((edgeMk_mor T).trans h.symm))

/-- The morphism given by a face of a simplex is given by a path. -/
private lemma exists_path {n : ℕ} (G : (SimplicialNerve C) _⦋n⦌) (φ : ⦋1⦌ ⟶ ⦋n⦌) :
    ∃ p : ((⟨⟨φ 0⟩⟩ : SimplicialThickening (ULift.{v} (Fin (n + 1)))) ⟶[SSet] ⟨⟨φ 1⟩⟩) _⦋0⦌,
      homEquiv' _ _ (mor ((SimplicialNerve C).map φ.op G)) =
        (G.map ⟨⟨φ 0⟩⟩ ⟨⟨φ 1⟩⟩).app (op ⦋0⦌) p :=
  ⟨_, homEquiv'_toFunctor_map ((SimplicialNerve C).map φ.op G) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) _⟩

private lemma mor_map_eq {n : ℕ} (G : (SimplicialNerve C) _⦋n⦌) (φ : ⦋1⦌ ⟶ ⦋n⦌)
    (h : (⟨φ 0⟩ : ULift.{v} (Fin (n + 1))) ⟶ ⟨φ 1⟩)
    [Subsingleton (Path (⟨φ 0⟩ : ULift.{v} (Fin (n + 1))) ⟨φ 1⟩)] :
    mor ((SimplicialNerve C).map φ.op G) = (toFunctor G).map h := by
  obtain ⟨p, hp⟩ := exists_path G φ
  refine (homEquiv' _ _).injective (hp.trans ?_)
  refine .trans ?_ (homEquiv'_toFunctor_map G (i := ⟨⟨φ 0⟩⟩) (j := ⟨⟨φ 1⟩⟩) h).symm
  exact congrArg _
    (nerveEquiv.injective (Subsingleton.elim (α := SimplicialThickening.Path _ _) _ _))

private lemma nonempty_edge_simplex (G : (SimplicialNerve C) _⦋2⦌) :
    Nonempty ((sHom (G.obj ⟨⟨0⟩⟩) (G.obj ⟨⟨2⟩⟩)).Edge
      (homEquiv' _ _ (mor ((SimplicialNerve C).map (SimplexCategory.δ (1 : Fin 3)).op G)))
      (homEquiv' _ _ (mor ((SimplicialNerve C).map (SimplexCategory.δ (2 : Fin 3)).op G) ≫
        mor ((SimplicialNerve C).map (SimplexCategory.δ (0 : Fin 3)).op G)))) := by
  obtain ⟨p, hp⟩ := exists_path G (SimplexCategory.δ (1 : Fin 3))
  have h₀₁ : (⟨0⟩ : ULift.{v} (Fin 3)) ≤ ⟨1⟩ := by exact (by decide : (0 : Fin 3) ≤ 1)
  have h₁₂ : (⟨1⟩ : ULift.{v} (Fin 3)) ≤ ⟨2⟩ := by exact (by decide : (1 : Fin 3) ≤ 2)
  have : Subsingleton (Path (⟨SimplexCategory.δ (2 : Fin 3) 0⟩ : ULift.{v} (Fin 3))
      ⟨SimplexCategory.δ (2 : Fin 3) 1⟩) :=
    Path.subsingleton_of_forall_not_lt fun k hik hkj ↦ by
      have h₁ : (0 : Fin 3) < k.down := hik
      have h₂ : k.down < (1 : Fin 3) := hkj
      omega
  have : Subsingleton (Path (⟨SimplexCategory.δ (0 : Fin 3) 0⟩ : ULift.{v} (Fin 3))
      ⟨SimplexCategory.δ (0 : Fin 3) 1⟩) :=
    Path.subsingleton_of_forall_not_lt fun k hik hkj ↦ by
      have h₁ : (1 : Fin 3) < k.down := hik
      have h₂ : k.down < (2 : Fin 3) := hkj
      omega
  have h₁ := mor_map_eq G (SimplexCategory.δ (2 : Fin 3)) (homOfLE h₀₁)
  have h₂ := mor_map_eq G (SimplexCategory.δ (0 : Fin 3)) (homOfLE h₁₂)
  have h := homEquiv'_toFunctor_map G (i := ⟨⟨0⟩⟩) (j := ⟨⟨2⟩⟩) (homOfLE (h₀₁.trans h₁₂))
  rw [← homOfLE_comp h₀₁ h₁₂, Functor.map_comp] at h
  let e : (nerve (Path (⟨0⟩ : ULift.{v} (Fin 3)) ⟨2⟩)).Edge p
      (nerveEquiv.symm (Path.Icc (h₀₁.trans h₁₂))) :=
    (nerve.edgeMk (x := nerveEquiv p) (y := Path.Icc (h₀₁.trans h₁₂))
      (InducedCategory.homMk (homOfLE fun k hk ↦
        (Path.Icc_I (h₀₁.trans h₁₂)).symm ▸
          ⟨(nerveEquiv p).left_le k hk, (nerveEquiv p).le_right k hk⟩))).ofEq
          (nerveEquiv.symm_apply_apply p) rfl
  refine ⟨(e.map (G.map ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)).ofEq hp.symm (h.symm.trans ?_)⟩
  exact congrArg (homEquiv' _ _) (congrArg₂ (· ≫ ·) h₁.symm h₂.symm)

/-- **Triangles in the simplicial nerve.** The simplicial nerve of `C` has a triangle with edges
`f`, `g` and `k` exactly when the mapping simplicial set has an edge from `k` to `f ≫ g`. -/
theorem nonempty_compStruct_iff {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {k : x ⟶ z} :
    Nonempty (SSet.Edge.CompStruct (edgeMk f) (edgeMk g) (edgeMk k)) ↔
      Nonempty ((sHom x z).Edge (homEquiv' x z k) (homEquiv' x z (f ≫ g))) := by
  refine ⟨fun ⟨σ⟩ ↦ ?_, fun ⟨e⟩ ↦ nonempty_compStruct e⟩
  obtain ⟨G, h₂, h₀, h₁⟩ : ∃ G, (SimplicialNerve C).δ 2 G = (edgeMk f).edge ∧
    (SimplicialNerve C).δ 0 G = (edgeMk g).edge ∧ (SimplicialNerve C).δ 1 G = (edgeMk k).edge :=
      ⟨σ.simplex, σ.d₂, σ.d₀, σ.d₁⟩
  clear σ
  have h := nonempty_edge_simplex G
  obtain ⟨hx, hy, hf⟩ := mor_eq _ f h₂.symm
  obtain ⟨hy', hz, hg⟩ := mor_eq _ g h₀.symm
  obtain ⟨hx', hz', hk⟩ := mor_eq _ k h₁.symm
  change G.obj ⟨⟨0⟩⟩ = x at hx
  change G.obj ⟨⟨1⟩⟩ = y at hy
  change G.obj ⟨⟨2⟩⟩ = z at hz
  subst hx hy hz
  have hf : mor _ = f := hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hg : mor _ = g := hg.trans ((Category.id_comp _).trans (Category.comp_id _))
  have hk : mor _ = k := hk.trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [← hf, ← hg, ← hk]
  exact h

/-- **Homotopic morphisms.** Suppose that the simplicial nerve of `C` is a quasicategory. Two
morphisms of `C` have the same class in the homotopy category of the simplicial nerve exactly when
they are joined by an edge of the mapping simplicial set. -/
theorem homMk_edgeMk_eq_iff [(SimplicialNerve C).Quasicategory] {x y : C} {f f' : x ⟶ y} :
    HomotopyCategory.homMk (edgeMk f) = HomotopyCategory.homMk (edgeMk f') ↔
      Nonempty ((sHom x y).Edge (homEquiv' x y f) (homEquiv' x y f')) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ homMk_edgeMk_eq e⟩
  have h' : HomotopyCategory.homMk (edgeMk f') ≫ HomotopyCategory.homMk (edgeMk (𝟙 y)) =
      HomotopyCategory.homMk (edgeMk f) := by
    rw [homMk_edgeMk_id, Category.comp_id, h]
  obtain ⟨e⟩ := nonempty_compStruct_iff.1 ((HomotopyCategory.homMk_comp_homMk_eq_iff _ _ _).1 h')
  exact ⟨e.ofEq rfl (congrArg _ (Category.comp_id f'))⟩

end CategoryTheory.SimplicialNerve
