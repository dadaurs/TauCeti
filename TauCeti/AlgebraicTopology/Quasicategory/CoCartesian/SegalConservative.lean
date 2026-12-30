/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
public import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.CoherentIso

/-!
# Equivalences under a Segal condition

Let `p : X ⟶ S` satisfy the Segal condition along a family of edges `s ⟶ r i`. An edge of the fibre
`X_s` is an equivalence if it induces equivalences between the coCartesian transports to all
`X_{r i}`.

## Main results

* `SSet.Edge.isEquivalence_of_forall_map_π`: equivalences in a product are detected on the factors.
* `SSet.IsSegalAlong.isEquivalence_of_forall_square`.

## References

* J. Lurie, *Higher Algebra*, §2.1.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory

/-- An edge of a product of quasicategories is an equivalence if its components are. -/
theorem Edge.isEquivalence_of_forall_map_π {ι : Type v} (C : ι → SSet.{u}) [HasProduct C]
    [∀ i, (C i).Quasicategory] {x y : (∏ᶜ C) _⦋0⦌} (e : Edge x y)
    (h : ∀ i, (e.map (Pi.π C i)).IsEquivalence) : e.IsEquivalence := by
  have h' (i : ι) : ∃ g : coherentIso ⟶ C i, coherentIso.edgeInclusion ≫ g =
      yonedaEquiv.symm e.edge ≫ Pi.π C i := by
    refine (exists_extension_coherentIso_iff _).2
      ((Edge.isEquivalence_iff_of_edge_eq ?_).1 (h i))
    rw [Edge.map_edge, Edge.mk'_edge, yonedaEquiv_comp, Equiv.apply_symm_apply]
  choose g hg using h'
  refine (Edge.isEquivalence_iff_of_edge_eq (Equiv.apply_symm_apply _ _)).1
    (isEquivalence_of_extension_coherentIso (f := yonedaEquiv.symm e.edge) (g := Pi.lift g)
      (Pi.hom_ext _ _ fun i ↦ ?_))
  rw [Category.assoc, limit.lift_π]; exact hg i

variable {X S : SSet.{u}} [S.Quasicategory] {ι : Type v} {s : S _⦋0⦌}

/-- The transport of an edge of a fibre is an equivalence if this holds for some choice of
coCartesian edges. -/
private lemma isEquivalence_map_functor {p : X ⟶ S} [CoCartesianFibration p] {t : S _⦋0⦌}
    {ε : Edge s t} (T : CoCartesianTransport p ε) {x y : (fiber p s : SSet) _⦋0⦌}
    (g : Edge x y) {x' y' : X _⦋0⦌}
    {c : Edge x.val x'} {c' : Edge y.val y'} {g' : Edge x' y'} (hc : c.IsCoCartesian p)
    (hc' : c'.IsCoCartesian p) (hp' : (c'.map p).edge = ε.edge) (hg' : g'.IsEquivalence)
    (h : homMk (g.map (fiber p s).ι) ≫ homMk c' = homMk c ≫ homMk g') :
    (g.map T.functor).IsEquivalence := by
  have : X.Quasicategory := quasicategory_of_innerFibration p
  let H : Homotopy (fiber p s).ι (T.functor ≫ (fiber p t).ι) :=
    .mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy
  have hH (z) : (H.component z).IsCoCartesian p :=
    (T.isCoCartesian z).of_edge_eq (H.component_edge z).symm
  have hHp (z) : p.app _ (H.component z).edge = ε.edge := by
    rw [H.component_edge, Homotopy.mk'_h, ← yonedaEquiv_comp, Category.assoc, T.homotopy_comp,
      lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨θ, σ, hσ⟩ := hc'.exists_compStruct (H.component y) ((hHp y).trans hp'.symm)
  have hθ : θ.IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map θ p).2
      ⟨hc'.right_of_compStruct (hH y) σ, ?_⟩
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (Edge.isEquivalence_id (S.δ 0 ε.edge))
    refine (Edge.id_edge _).trans ?_
    rw [Edge.map_edge, ← σ.d₀, δ_naturality_apply, hσ, ← hp', Edge.map_edge]
    exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) (Fin.zero_le _) _).symm
  obtain ⟨a, ⟨τ⟩⟩ : ∃ a : Edge x.val _, Nonempty (Edge.CompStruct c g' a) := by
    obtain ⟨a, ha⟩ := homMk_surjective (homMk c ≫ homMk g')
    exact ⟨a, (homMk_comp_homMk_eq_iff _ _ _).1 ha.symm⟩
  have ha : a.IsCoCartesian p := hc.of_compStruct (hg'.isCoCartesian p) τ
  obtain ⟨b, hb⟩ := homMk_surjective (homMk a ≫ homMk θ)
  obtain ⟨β⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hb.symm
  refine Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := p) ?_
  have h₁ : homMk (g.map (fiber p s).ι) ≫ homMk (H.component y) = homMk b := by
    refine (congrArg (homMk (g.map (fiber p s).ι) ≫ ·) (homMk_comp_homMk σ).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ homMk θ) h).trans ?_)
    exact (congrArg (· ≫ homMk θ) (homMk_comp_homMk τ)).trans hb.symm
  obtain ⟨γ⟩ := (homMk_comp_homMk_eq_iff (H.component x) (g.map (T.functor ≫ (fiber p t).ι)) b).1
    ((H.homMk_component_naturality g).symm.trans h₁)
  exact (hH x).right_of_compStruct (ha.of_compStruct (hθ.isCoCartesian p) β) γ

/-- **Equivalences are detected on Segal components.** Let `p` satisfy the Segal condition along the
edges `e i : s ⟶ r i`. An edge `g : x ⟶ y` of the fibre over `s` is an equivalence if for all `i`
there are coCartesian edges `x ⟶ x'` and `y ⟶ y'` over `e i` and an equivalence `x' ⟶ y'` compatible
with `g`. -/
theorem IsSegalAlong.isEquivalence_of_forall_square {p : X ⟶ S} [CoCartesianFibration p]
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    (hp : IsSegalAlong p e) {x y : (fiber p s : SSet) _⦋0⦌} (g : Edge x y)
    (h : ∀ i, ∃ (x' y' : X _⦋0⦌) (c : Edge x.val x') (c' : Edge y.val y') (g' : Edge x' y'),
      c.IsCoCartesian p ∧ c'.IsCoCartesian p ∧ (c'.map p).edge = (e i).edge ∧ g'.IsEquivalence ∧
        homMk (g.map (fiber p s).ι) ≫ homMk c' = homMk c ≫ homMk g') : g.IsEquivalence := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff p e).1 hp
  refine (hT.isEquivalence_map_iff g).1 (Edge.isEquivalence_of_forall_map_π _ _ fun i ↦ ?_)
  obtain ⟨x', y', c, c', g', hc, hc', hp', hg', hcg⟩ := h i
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (isEquivalence_map_functor (T i) g hc hc' hp' hg' hcg)
  exact (congrArg (fun f ↦ f.app _ g.edge) (CoCartesianTransport.piFunctor_π T i)).symm

/-- The version of `SSet.IsSegalAlong.isEquivalence_of_forall_square` for an edge of `X` over the
identity of `s`. -/
theorem IsSegalAlong.isEquivalence_of_forall_square_of_map_eq {p : X ⟶ S} [CoCartesianFibration p]
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} [HasProduct fun i ↦ (fiber p (r i) : SSet)]
    (hp : IsSegalAlong p e) {x y : X _⦋0⦌} (g : Edge x y) (hg : (g.map p).edge = S.σ 0 s)
    (h : ∀ i, ∃ (x' y' : X _⦋0⦌) (c : Edge x x') (c' : Edge y y') (g' : Edge x' y'),
      c.IsCoCartesian p ∧ c'.IsCoCartesian p ∧ (c'.map p).edge = (e i).edge ∧ g'.IsEquivalence ∧
        homMk g ≫ homMk c' = homMk c ≫ homMk g') : g.IsEquivalence := by
  have hx : p.app _ x = S.map ((SimplexCategory.const _ _ 0 : ⦋0⦌ ⟶ ⦋0⦌)).op s := by
    rw [← (g.map p).src_eq, hg]
    refine (δ_comp_σ_succ_apply (0 : Fin 1) s).trans ?_
    rw [Subsingleton.elim (SimplexCategory.const _ _ 0 : ⦋0⦌ ⟶ ⦋0⦌) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hy : p.app _ y = S.map ((SimplexCategory.const _ _ 0 : ⦋0⦌ ⟶ ⦋0⦌)).op s := by
    rw [← (g.map p).tgt_eq, hg]
    refine (δ_comp_σ_self_apply (0 : Fin 1) s).trans ?_
    rw [Subsingleton.elim (SimplexCategory.const _ _ 0 : ⦋0⦌ ⟶ ⦋0⦌) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  let g₀ : Edge (X := (fiber p s : SSet)) ⟨x, mem_fiber_of_app_eq_map p s x _ hx⟩
      ⟨y, mem_fiber_of_app_eq_map p s y _ hy⟩ :=
    Edge.mk ⟨g.edge, mem_fiber_of_app_eq_map p s g.edge (SimplexCategory.σ 0) hg⟩
      (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  exact (hp.isEquivalence_of_forall_square g₀ h).map (fiber p s).ι

end SSet
