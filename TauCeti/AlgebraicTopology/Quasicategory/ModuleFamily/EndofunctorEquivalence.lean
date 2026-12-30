/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeComparison
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberHom
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyComposition
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.SelfSection
import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Tensor
import TauCeti.AlgebraicTopology.Quasicategory.Monad.BarrBeckHomotopy

/-!
# Endofunctors of a category of modules under the base category are equivalences

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C` with fibrewise
realizations, and let `G` be a symmetric monoidal endofunctor of `Mod_A(C)` which preserves
realizations and the unit module `A`, with its structure of a commutative algebra. Suppose given a
natural transformation `A ⊗ M ⟶ G M` whose restriction along the unit of `A` is the identity for
`M = A`, and which induces equivalences `A ⊗ x ≃ G (A ⊗ x)` for `x` in `C`. This is what it means
that `G` is a functor under `C` which is compatible with the maps from `A` to the endomorphisms of
the unit. We show that `G` is an equivalence.

By `SSet.modulesOver.isIso_edge` the functor `G` preserves underlying objects, and it preserves the
free modules. Hence the claim follows from the Barr–Beck criterion.

## Main results

* `SSet.modulesOver.isCategoricalEquivalence_fiberMap`

## References

* J. Lurie, *Higher Algebra*, Corollary 4.7.3.16 and Section 4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory

/-- A natural transformation of functors on a fibre, over the identity, given by the composite of
two natural transformations. -/
private lemma exists_homotopy_fiber {X Y S : SSet.{u}} {p : X ⟶ S} {r : Y ⟶ S} [InnerFibration p]
    {V V₁ V₂ : Y ⟶ X} {s : S _⦋0⦌} {T T₂ : (fiber r s : SSet) ⟶ (fiber p s : SSet)}
    (hT : T ≫ (fiber p s).ι = (fiber r s).ι ≫ V) (hT₂ : T₂ ≫ (fiber p s).ι = (fiber r s).ι ≫ V₂)
    (α : Homotopy V V₁) (β : Homotopy V₁ V₂)
    (hα : α.h ≫ p = fst _ _ ≫ r) (hβ : β.h ≫ p = fst _ _ ≫ r) :
    ∃ γ : Homotopy T T₂, ∀ y,
      ∃ k : Edge (V.app _ ((fiber r s).ι.app _ y)) (V₂.app _ ((fiber r s).ι.app _ y)),
        ((γ.component y).map (fiber p s).ι).edge = k.edge ∧
        Nonempty (Edge.CompStruct (α.component ((fiber r s).ι.app _ y))
          (β.component ((fiber r s).ι.app _ y)) k) := by
  have hα' : (α.precomp (fiber r s).ι).h ≫ p = const s := by
    rw [Homotopy.precomp_h, Category.assoc, hα, whiskerRight_fst_assoc, fiber.ι_comp, comp_const]
  have hβ' : (β.precomp (fiber r s).ι).h ≫ p = snd _ _ ≫ yonedaEquiv.symm (Edge.id s).edge := by
    rw [Homotopy.precomp_h, Category.assoc, hβ, whiskerRight_fst_assoc, fiber.ι_comp, comp_const,
      Edge.id_edge, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply, comp_const]
  obtain ⟨γ, hγ, hγ'⟩ := InnerFibration.exists_homotopy_comp p (Edge.id s) _ _ hα' hβ'
  rw [Edge.id_edge, σ_zero_eq_yonedaEquiv_const, Equiv.symm_apply_apply, comp_const] at hγ
  let γ' : Homotopy T T₂ :=
    .mk' (fiber.lift γ.h p s hγ)
      ((cancel_mono (fiber p s).ι).1 (by
        rw [Category.assoc, fiber.lift_ι, γ.h₀, hT]))
      ((cancel_mono (fiber p s).ι).1 (by
        rw [Category.assoc, fiber.lift_ι, γ.h₁, hT₂]))
  refine ⟨γ', fun y ↦ ⟨γ.component y, ?_, ?_⟩⟩
  · rw [Edge.map_edge, Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc, Homotopy.mk'_h,
      fiber.lift_ι]
    exact (γ.component_edge y).symm
  · have h := hγ' y
    rw [Homotopy.component_precomp, Homotopy.component_precomp] at h
    exact h

private lemma homMk_eq_of_edge_eq {X : SSet.{u}} [X.Quasicategory] {a b a' b' : X _⦋0⦌}
    {f g : Edge a b} {f' g' : Edge a' b'} (h : homMk f' = homMk g') (hf : f.edge = f'.edge)
    (hg : g.edge = g'.edge) : homMk f = homMk g := by
  obtain rfl : a = a' := by rw [← f.src_eq, hf, f'.src_eq]
  obtain rfl : b = b' := by rw [← f.tgt_eq, hf, f'.tgt_eq]
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  exact h

namespace modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {A : (commAlgebras q : SSet) _⦋0⦌}

private lemma forget_eq_map : forget A = fiber.map (value A modShape) value_modShape_comp _ := by
  refine (cancel_mono (fiber q _).ι).1 ?_
  rw [fiber.map_ι, ← forgetTensor_eq_value, forget_eq, Category.assoc, underlying_ι,
    fiberIso_hom_ι_assoc, modules.toFamily_forgetAction_evalMod, modules.ι_forget]

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal'
    [SymmetricMonoidal q] : CoCartesianFibration q :=
  SymmetricMonoidal.toCoCartesianFibration

variable [SymmetricMonoidal q] (c : UnitalCleavage q) {s : X ⟶ bare A}
  {G : CoCartesianFunctor (π A) (π A)}

/-- **Endofunctors of `Mod_A(C)` under `C` are equivalences.** Let `G` be a symmetric monoidal
endofunctor of `Mod_A(C)` which preserves realizations and the commutative algebra `A`. Let
`h : A ⊗ M ⟶ G M` be a natural transformation such that `A ⟶ A ⊗ A ⟶ G A` is the identity of `A`
and `A ⊗ x ⟶ A ⊗ (A ⊗ x) ⟶ G (A ⊗ x)` is an equivalence for each `x`. Then `G` induces an
equivalence of `Mod_A(C)`. -/
theorem isCategoricalEquivalence_fiberMap
    [(fiber (π A) (FinPointed.mk 1).vertex : SSet).Quasicategory]
    (hq : HasFiberwiseRealizations q) (hs : s ≫ bareEval A = 𝟙 X)
    (hG : self A ≫ G.hom = self A)
    (hGr : ∀ φ : join simplicialShape.{u} Δ[0] ⟶ modulesOver A,
      φ ≫ π A = const (FinPointed.mk 1).vertex → IsColimitCocone φ → IsColimitCocone (φ ≫ G.hom))
    (h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom)
    (hh : h.h ≫ π A = fst _ _ ≫ π A)
    (hself : ∀ t : Edge
      ((value A modShape).app _ (G.hom.app _ ((self A).app _ (FinPointed.mk 1).vertex)))
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)),
      t.edge = (Edge.id
        ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex))).edge →
      (homMk ((freeUnit c hs).component _) ≫
        homMk ((h.component _).map (value A modShape))) ≫ homMk t = 𝟙 _)
    (hi : ∀ x, IsIso (homMk (((freeUnit c hs).component x).map
      (s ≫ (freeTensorAdjunction A c).left)) ≫
        homMk (h.component ((s ≫ (freeTensorAdjunction A c).left).app _ x)))) :
    QCat.IsCategoricalEquivalence (X := ⟨fiber (π A) (FinPointed.mk 1).vertex, inferInstance⟩)
      (Y := ⟨fiber (π A) (FinPointed.mk 1).vertex, inferInstance⟩)
      (ObjectProperty.homMk (G.fiberMap (FinPointed.mk 1).vertex)) := by
  have hi' : InnerFibration q := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  let V := value A modShape
  let F := s ≫ (freeTensorAdjunction A c).left
  let n : (nerve FinPointed.{u}) _⦋0⦌ := (FinPointed.mk 1).vertex
  have hF : F ≫ π A = q := free_comp c hs
  have hV : V ≫ q = π A := value_modShape_comp
  obtain ⟨γ₀, κ, hκγ, hκ⟩ := exists_underlyingTransformation c hs h hh hself
  obtain ⟨L, ⟨adj⟩, hW, -⟩ := exists_adjunction_forget.{0} A hq
  let W : (fiber (π A) n : SSet) ⟶ (fiber q n : SSet) := forget A
  have hWV : W = fiber.map V hV n := forget_eq_map
  have hWι : W ≫ (fiber q n).ι = (fiber (π A) n).ι ≫ V := by rw [hWV, fiber.map_ι]
  let G₁ := G.fiberMap n
  have hG₁ : G₁ ≫ (fiber (π A) n).ι = (fiber (π A) n).ι ≫ G.hom := fiber.map_ι _ _ _
  obtain ⟨γ, hγ⟩ := exists_homotopy_fiber (T := W) (T₂ := G₁ ≫ W) (V := V) (V₂ := G.hom ≫ V) hWι
    (by rw [Category.assoc, hWι, reassoc_of% hG₁]) ((freeUnit c hs).precomp V) (h.postcomp V)
    (by rw [Homotopy.precomp_h, Category.assoc, freeUnit_h_comp, whiskerRight_fst_assoc, hV])
    (by rw [Homotopy.postcomp_h, Category.assoc, hV, hh])
  have hγκ (N : (fiber (π A) n : SSet) _⦋0⦌) : ∃ k : Edge (V.app _ ((fiber (π A) n).ι.app _ N))
      (V.app _ (G.hom.app _ ((fiber (π A) n).ι.app _ N))),
        ((γ.component N).map (fiber q n).ι).edge = k.edge ∧ homMk k = homMk (κ.edge _) := by
    obtain ⟨k, hk, ⟨hk'⟩⟩ := hγ N
    rw [Homotopy.component_precomp, Homotopy.component_postcomp] at hk'
    exact ⟨k, hk, (homMk_comp_homMk hk').symm.trans (hκ _).symm⟩
  have hπn (N : (fiber (π A) n : SSet) _⦋0⦌) : (π A).app _ ((fiber (π A) n).ι.app _ N) = n :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) N) (fiber.ι_comp (π A) n)).trans rfl
  refine QCat.isCategoricalEquivalence_of_homotopy adj hW γ (fun N ↦ ?_) fun x ↦ ?_
  · obtain ⟨k, hk, hk'⟩ := hγκ N
    have hκN := isIso_edge c hq hs hG hGr h hh κ γ₀ hκγ hκ hi (hπn N)
    rw [← hk', ← Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hκN
    exact fiber.isEquivalence_of_map_ι _ (hκN.of_edge_eq hk.symm)
  · let x₀ : X _⦋0⦌ := (fiber q n).ι.app _ x
    have hx : q.app _ x₀ = n :=
      (congrArg (fun f ↦ f.app (op ⦋0⦌) x) (fiber.ι_comp q n)).trans rfl
    let d : (fiber (π A) n : SSet) _⦋0⦌ := ⟨F.app _ x₀, mem_fiber_of_app_eq_map _ _ _ (𝟙 _)
      ((congrArg (fun f ↦ f.app (op ⦋0⦌) x₀) hF).trans (hx.trans (by simp)))⟩
    have hσ : (nerve FinPointed.{u}).σ 0 n = (nerve.edgeMk (𝟙 (FinPointed.mk 1))).edge :=
      nerve.σ_zero_nerveEquiv_symm _
    have hu : (((freeUnit c hs).component x₀).map q).edge = (nerve FinPointed.{u}).σ 0 n :=
      (map_component_edge (freeUnit c hs) (by rw [freeUnit_h_comp, Category.id_comp]) hx).trans
        hσ.symm
    obtain ⟨η, hη⟩ : ∃ η : Edge x (W.app _ d), IsUniversalArrow W η := by
      rw [hWV]
      obtain ⟨η, -, hη⟩ := (isUniversalArrow_freeUnit c hq hs x₀).exists_fiber (p := q) (r := π A)
        (x := x) (y := d) hV (s := n) hu
      exact ⟨η, hη⟩
    obtain ⟨e, he, heq, heκ⟩ := exists_edge_of_free c hq hs hG h hh κ hκ hx
    have hd : (fiber (π A) n).ι.app _ (G₁.app _ d) = G.hom.app _ (F.app _ x₀) :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) d) hG₁
    obtain ⟨e₁, he₁⟩ := fiber.exists_edge (p := π A) (s := n) (x := d) (y := G₁.app _ d)
      (e.ofEq rfl hd.symm) ((congrArg ((π A).app _) (Edge.ofEq_edge e rfl hd.symm)).trans
        (heq.trans hσ.symm))
    have he₁' : (e₁.map (fiber (π A) n).ι).edge = e.edge :=
      (congrArg Edge.edge he₁).trans (Edge.ofEq_edge e rfl hd.symm)
    have hee : e.IsEquivalence := by
      rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk, he]
      exact hi x₀
    obtain ⟨k, hk, hk'⟩ := hγκ d
    have key : homMk (γ.component d) = homMk (e₁.map W) := by
      refine fiber.hom_ext_of_map_ι (homMk_eq_of_edge_eq (hk'.trans heκ) hk ?_)
      exact (congrArg (fun f ↦ f.app (op ⦋1⦌) e₁.edge) hWι).trans (congrArg (V.app _) he₁')
    exact ⟨d, η, e₁, hη, fiber.isEquivalence_of_map_ι _ (hee.of_edge_eq he₁'.symm),
      congrArg (homMk η ≫ ·) key⟩

end modulesOver

end SSet
