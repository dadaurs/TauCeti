/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionAlgebra
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.SectionFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeFunctor
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence

/-!
# Maps from a constant family of algebras to the units

Let `f_t : C ⟶ D_t` be a strict natural family of symmetric monoidal functors, for `t` in a
category `T`, and let `A` be a commutative algebra of `C`. A coherent family of maps of commutative
algebras `f_t A ⟶ 1`, for `t` in `T`, gives a map from the image of `A` in the coherent sections of
`D_t` to a unit algebra.

## Main definitions and results

* `SSet.constantAlgebra T A`: the constant family of algebras with value `A`.
* `SSet.sectionFunctor.exists_edge_unit`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  Functor

open scoped Prod

namespace SSet

open InfinityOperad

variable {T : Type u} [SmallCategory T]

/-- A map to the coherent sections is determined by the family which it defines. -/
lemma sectionMonoid.hom_ext {X : FinPointed.{u} × T ⥤ SSet.{u}} {W : SSet.{u}}
    {a b : W ⟶ sectionMonoid X} (h : a ≫ sectionMonoid.π X = b ≫ sectionMonoid.π X)
    (h' : nerve T ◁ (a ≫ markedFamily.ι _ _ _) ≫ ihomFamily.ev _ _ =
      nerve T ◁ (b ≫ markedFamily.ι _ _ _) ≫ ihomFamily.ev _ _) : a = b := by
  rw [← cancel_mono (markedFamily.ι _ _ _)]
  exact ihomFamily.hom_ext (by simpa only [Category.assoc] using h) h'

variable {V : FinPointed.{u} ⥤ SSet.{u}}

variable (T) in
/-- The constant family of commutative algebras with value `A`. -/
noncomputable def constantAlgebra (A : (commAlgebras (weightedNerve.π V) : SSet) _⦋0⦌) :
    nerve (FinPointed.{u} × T) ⟶
      (CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).weightedNerve :=
  (nerve.prodIso FinPointed.{u} T).hom ≫ (β_ _ _).hom ≫
    nerve T ◁ modulesOver.algebraSection A ≫ constantFamily T V

variable (A : (commAlgebras (weightedNerve.π V) : SSet) _⦋0⦌)

@[reassoc]
lemma sectionBase_constantAlgebra : sectionBase T ≫ constantAlgebra T A =
    nerve T ◁ modulesOver.algebraSection A ≫ constantFamily T V := by
  rw [sectionBase_def, constantAlgebra, Category.assoc, Iso.inv_hom_id_assoc,
    SymmetricCategory.symmetry_assoc]

@[reassoc (attr := simp)]
lemma constantAlgebra_baseChange : constantAlgebra T A ≫
    weightedNerve.baseChange V (CategoryTheory.Prod.fst FinPointed.{u} T) =
      nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T) ≫ modulesOver.algebraSection A := by
  rw [constantAlgebra, Category.assoc, Category.assoc, Category.assoc, constantFamily_baseChange,
    whiskerLeft_snd, braiding_hom_snd_assoc, nerve.prodIso_hom_fst_assoc]

@[reassoc (attr := simp)]
lemma constantAlgebra_π : constantAlgebra T A ≫ weightedNerve.π _ = 𝟙 _ := by
  rw [constantAlgebra, Category.assoc, Category.assoc, Category.assoc, constantFamily_π,
    ← MonoidalCategory.whiskerLeft_comp_assoc, modulesOver.algebraSection_comp,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, sectionBase_def,
    SymmetricCategory.symmetry_assoc, Iso.hom_inv_id]

variable [∀ n, Quasicategory (V.obj n)] {X : FinPointed.{u} × T ⥤ SSet.{u}}
  [∀ l, Quasicategory (X.obj l)] (f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X)

/-- The constant family of algebras is coCartesian in the direction of `T`, and on inert maps. -/
lemma isCoCartesian_map_constantAlgebra {t t' : T} {m n : FinPointed.{u}} (h : t ⟶ t')
    (g : m ⟶ n) (hg : FinPointed.inert g) :
    ((nerve.edgeMk (g ×ₘ h)).map (constantAlgebra T A ≫ weightedNerve.map f)).IsCoCartesian
      (weightedNerve.π X) := by
  have (l : FinPointed.{u} × T) :
      Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj l) :=
    inferInstanceAs (Quasicategory (V.obj l.1))
  have h₁ : ((nerve.edgeMk (g ×ₘ h)).map (constantAlgebra T A)).IsCoCartesian
      (weightedNerve.π _) := by
    refine (Edge.isCoCartesian_iff_map_of_isPullback (weightedNerve.isPullback_baseChange V _) _).2
      ((modulesOver.isCoCartesian_map_algebraSection A (nerve.edgeMk g) hg).of_edge_eq ?_)
    refine .trans ?_ (congrArg (fun F ↦ F.app (op ⦋1⦌) (nerve.edgeMk (g ×ₘ h)).edge)
      (constantAlgebra_baseChange (T := T) A)).symm
    exact congrArg ((modulesOver.algebraSection A).app (op ⦋1⦌)) ((Edge.map_edge _ _).symm.trans
      ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap (CategoryTheory.Prod.fst FinPointed.{u} T)
        (g ×ₘ h))).trans (Edge.ofEq_edge _ _ _))).symm
  exact ((weightedNerve.mapCoCartesianFunctor f).isCoCartesian_map _ h₁).of_edge_eq
    (congrArg (fun F ↦ F.app (op ⦋1⦌) ((nerve.edgeMk (g ×ₘ h)).map (constantAlgebra T A)).edge)
      (weightedNerve.mapCoCartesianFunctor_hom f))

/-- **The map to the unit.** A coherent family of maps from the images of `A` to units, given by a
homotopy over `N(Fin_* × T)`, defines a map from the image of `A` to a unit algebra in the coherent
sections. -/
theorem sectionFunctor.exists_edge_unit
    {H : nerve (FinPointed.{u} × T) ⊗ Δ[1] ⟶ X.weightedNerve}
    (hH : H ≫ weightedNerve.π X = fst _ _) (h₀ : ι₀ ≫ H = constantAlgebra T A ≫ weightedNerve.map f)
    (h₁ : ∀ {a b : (nerve (FinPointed.{u} × T)) _⦋0⦌} (e : Edge a b),
      (e.map (ι₁ ≫ H)).IsCoCartesian (weightedNerve.π X)) :
    ∃ (u : (commAlgebras (sectionMonoid.π X) : SSet) _⦋0⦌)
      (φ : Edge ((sectionFunctor f).mapAlgebras.app _ A) u), modulesOver.IsUnit u ∧
      nerve T ◁ (nerve FinPointed.{u} ◁ yonedaEquiv.symm φ.edge ≫
        moduleFamily.univAlgebra (sectionMonoid.π X) ≫ markedFamily.ι _ _ _) ≫ ihomFamily.ev _ _ =
          sectionMonoid.reorder H := by
  have h₀' {a b : (nerve (FinPointed.{u} × T)) _⦋0⦌} (e : Edge a b)
      (he : (e.map (ι₀ ≫ H)).IsCoCartesian (weightedNerve.π X)) (z : Δ[1] _⦋0⦌) :
      ((e.tensor (Edge.id z)).map H).IsCoCartesian (weightedNerve.π X) := by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    · exact he.of_edge_eq (congrArg (H.app (op ⦋1⦌)) (lift_id_const_app_one _ _))
    · exact (h₁ e).of_edge_eq (congrArg (H.app (op ⦋1⦌)) (lift_id_const_app_one _ _))
  have hT (z : Δ[1] _⦋0⦌) (n : FinPointed.{u}) {t t' : T} (h : t ⟶ t') :
      (((nerve.edgeMk (𝟙 n ×ₘ h)).tensor (Edge.id z)).map H).IsCoCartesian
        (weightedNerve.π X) := by
    refine h₀' _ ?_ z
    rw [h₀]
    exact isCoCartesian_map_constantAlgebra A f h (𝟙 n) (FinPointed.inert.id_mem n)
  have hF (z : Δ[1] _⦋0⦌) (t : T) {m n : FinPointed.{u}} (g : m ⟶ n) (hg : FinPointed.inert g) :
      (((nerve.edgeMk (g ×ₘ 𝟙 t)).tensor (Edge.id z)).map H).IsCoCartesian
        (weightedNerve.π X) := by
    refine h₀' _ ?_ z
    rw [h₀]
    exact isCoCartesian_map_constantAlgebra A f (𝟙 t) g hg
  let Φ := sectionMonoid.toCommAlgebras H hH hT hF
  let ε : Edge (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    .mk (yonedaEquiv (𝟙 _)) (stdSimplex.obj₀Equiv.injective rfl)
      (stdSimplex.obj₀Equiv.injective rfl)
  have hs : Φ.app _ (stdSimplex.obj₀Equiv.symm 0) = (sectionFunctor f).mapAlgebras.app _ A := by
    refine algebraSection_injective ?_
    rw [CoCartesianFunctor.algebraSection_mapAlgebras,
      sectionMonoid.algebraSection_toCommAlgebras]
    refine sectionMonoid.hom_ext ?_ ?_
    · rw [Category.assoc, sectionMonoid.sectionMap_π, lift_fst, Category.assoc,
        CoCartesianFunctor.hom_comp, modulesOver.algebraSection_comp]
    · rw [Category.assoc, Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc (nerve T) (modulesOver.algebraSection A),
        sectionMonoid.whiskerLeft_sectionMap_ev,
        whiskerLeft_sectionFunctor_ev, sectionMonoid.whiskerLeft_lift_reorder]
      exact (congrArg (sectionBase T ≫ ·) h₀).trans (sectionBase_constantAlgebra_assoc A _)
  refine ⟨Φ.app _ (stdSimplex.obj₀Equiv.symm 1), .mk (ε.map Φ).edge ((ε.map Φ).src_eq.trans hs)
    (ε.map Φ).tgt_eq, sectionMonoid.isUnit_toCommAlgebras H hH hT hF fun t m n g ↦
      (h₁ (nerve.edgeMk (g ×ₘ 𝟙 t))).of_edge_eq (congrArg (H.app (op ⦋1⦌))
        (lift_id_const_app_one _ _)), ?_⟩
  have hΦ : yonedaEquiv.symm (ε.map Φ).edge = Φ := by
    rw [Equiv.symm_apply_eq]
    exact (Edge.map_edge _ _).trans ((yonedaEquiv_comp (𝟙 _) Φ).symm.trans
      (congrArg yonedaEquiv (Category.id_comp Φ)))
  refine (congrArg (fun g ↦ nerve T ◁ (nerve FinPointed.{u} ◁ g ≫
    moduleFamily.univAlgebra (sectionMonoid.π X) ≫ markedFamily.ι _ _ _) ≫ ihomFamily.ev _ _)
      hΦ).trans ?_
  rw [← Category.assoc, sectionMonoid.whiskerLeft_toCommAlgebras_univAlgebra,
    sectionMonoid.whiskerLeft_sectionMap_ev]

end SSet

end
