/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.CoCartesianTransformation
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.OverBase
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalHom
import TauCeti.AlgebraicTopology.Quasicategory.Comma.Edge

/-!
# The homotopy categories of the fibres over a category

Let `p : X ⟶ N(C)` be an inner fibration over the nerve of a category. The morphisms of the homotopy
category of the fibre over `c` are the morphisms of the homotopy category of `X` over the identity
of `c`. We deduce that equivalences and universal arrows in the fibres can be tested in the total
quasicategories.

## Main results

* `SSet.fiber.exists_edge`: edges over identities are edges of the fibre.
* `SSet.fiber.isEquivalence_of_map_ι`: equivalences of the total quasicategory.
* `SSet.IsUniversalArrow.exists_fiber`: universal arrows for functors over the base.

## References

* J. Lurie, *Higher Topos Theory*, Section 2.4.
-/

public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

open HomotopyCategory

variable {C : Type u} [Category.{u} C] {X Y : SSet.{u}} {p : X ⟶ nerve C} {r : Y ⟶ nerve C}
  {s : (nerve C) _⦋0⦌}

private lemma σ_zero_eq (s : (nerve C) _⦋0⦌) :
    (nerve C).σ 0 s = (nerve.edgeMk (𝟙 (nerveEquiv s))).edge :=
  (congrArg _ (nerveEquiv.symm_apply_apply s).symm).trans (nerve.σ_zero_nerveEquiv_symm _)

/-- Edges between objects of a fibre which lie over the identity are edges of the fibre. -/
lemma fiber.exists_edge {x y : (fiber p s : SSet) _⦋0⦌}
    (e : Edge ((fiber p s).ι.app _ x) ((fiber p s).ι.app _ y))
    (he : (e.map p).edge = (nerve C).σ 0 s) : ∃ e' : Edge x y, e'.map (fiber p s).ι = e :=
  ⟨.mk ⟨e.edge, mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0) he⟩ (Subtype.ext e.src_eq)
    (Subtype.ext e.tgt_eq), rfl⟩

/-- The edges of a fibre lie over the identity. -/
lemma fiber.map_map_ι_edge {x y : (fiber p s : SSet) _⦋0⦌} (e : Edge x y) :
    ((e.map (fiber p s).ι).map p).edge = (nerve C).σ 0 s := by
  rw [e.map_map_edge_of_comp_eq (fiber.ι_comp p s), Edge.map_edge, const_app_one, Edge.id_edge]

private lemma isHomLift_map_ι {x y : (fiber p s : SSet) _⦋0⦌} (e : Edge x y) :
    (toBase p).IsHomLift (𝟙 (nerveEquiv s)) (homMk (e.map (fiber p s).ι)) :=
  isHomLift_homMk_iff.2 ((fiber.map_map_ι_edge e).trans (σ_zero_eq s))

/-- A morphism over the identity is the image of a morphism of the fibre. -/
private lemma exists_homMk_eq [X.Quasicategory] {x y : (fiber p s : SSet) _⦋0⦌}
    (φ : HomotopyCategory.mk ((fiber p s).ι.app _ x) ⟶ .mk ((fiber p s).ι.app _ y))
    (hφ : (toBase p).IsHomLift (𝟙 (nerveEquiv s)) φ) :
    ∃ e : Edge x y, homMk (e.map (fiber p s).ι) = φ := by
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  obtain ⟨e', rfl⟩ := fiber.exists_edge e ((isHomLift_homMk_iff.1 hφ).trans (σ_zero_eq s).symm)
  exact ⟨e', rfl⟩

/-- If a composite and its first factor lie over the identity, then so does the second factor. -/
private lemma isHomLift_right {c : C} {a b d : X.HomotopyCategory} (φ : a ⟶ b) (ψ : b ⟶ d)
    (hφ : (toBase p).IsHomLift (𝟙 c) φ) (h : (toBase p).IsHomLift (𝟙 c) (φ ≫ ψ)) :
    (toBase p).IsHomLift (𝟙 c) ψ := by
  obtain rfl := IsHomLift.codomain_eq (toBase p) (𝟙 c) φ
  have hd := IsHomLift.codomain_eq (toBase p) (𝟙 ((toBase p).obj b)) (φ ≫ ψ)
  have h₁ := IsHomLift.fac' (toBase p) (𝟙 ((toBase p).obj b)) φ
  have h₂ := IsHomLift.fac' (toBase p) (𝟙 ((toBase p).obj b)) (φ ≫ ψ)
  refine IsHomLift.of_fac' _ _ _ rfl hd ?_
  rw [Functor.map_comp, h₁] at h₂
  simp only [Category.id_comp, eqToHom_refl, Category.comp_id] at h₂ ⊢
  rw [← cancel_epi (eqToHom (IsHomLift.domain_eq (toBase p) (𝟙 _) φ)), h₂, eqToHom_trans]

/-- The inclusion of a fibre is faithful on homotopy categories. -/
lemma fiber.hom_ext_of_map_ι [InnerFibration p] [X.Quasicategory] {x y : (fiber p s : SSet) _⦋0⦌}
    {φ ψ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y}
    (h : (mapHomotopyCategory (fiber p s).ι).map φ = (mapHomotopyCategory (fiber p s).ι).map ψ) :
    φ = ψ := by
  obtain ⟨φ, rfl⟩ := homMk_surjective φ
  obtain ⟨ψ, rfl⟩ := homMk_surjective ψ
  exact homMk_eq_of_map_ι h

/-- An edge of a fibre is an equivalence if it is one in the total quasicategory. -/
lemma fiber.isEquivalence_of_map_ι [InnerFibration p] [X.Quasicategory]
    {x y : (fiber p s : SSet) _⦋0⦌} (e : Edge x y) (he : (e.map (fiber p s).ι).IsEquivalence) :
    e.IsEquivalence := by
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at he ⊢
  have h₀ := isHomLift_map_ι e
  have hi : (toBase p).IsHomLift (𝟙 (nerveEquiv s)) (inv (homMk (e.map (fiber p s).ι))) := by
    refine isHomLift_right _ _ h₀ ?_
    rw [IsIso.hom_inv_id]
    exact IsHomLift.id (IsHomLift.domain_eq (toBase p) (𝟙 (nerveEquiv s))
      (homMk (e.map (fiber p s).ι)))
  obtain ⟨e', he'⟩ := exists_homMk_eq _ hi
  refine ⟨homMk e', fiber.hom_ext_of_map_ι ?_, fiber.hom_ext_of_map_ι ?_⟩
  · refine (Functor.map_comp _ _ _).trans
      (.trans ?_ ((mapHomotopyCategory (fiber p s).ι).map_id _).symm)
    exact (congrArg (homMk (e.map (fiber p s).ι) ≫ ·) he').trans (IsIso.hom_inv_id _)
  · refine (Functor.map_comp _ _ _).trans
      (.trans ?_ ((mapHomotopyCategory (fiber p s).ι).map_id _).symm)
    exact (congrArg (· ≫ homMk (e.map (fiber p s).ι)) he').trans (IsIso.inv_hom_id _)

/-- **Universal arrows in the fibres.** Let `R : Y ⟶ X` be a map over `N(C)`, and let `η : x ⟶ R y`
be a universal arrow which lies over the identity of an object. Then `η` is a universal arrow for
the functor which `R` induces on the fibres over this object. -/
theorem IsUniversalArrow.exists_fiber [InnerFibration p] [InnerFibration r] [X.Quasicategory]
    [Y.Quasicategory] {R : Y ⟶ X} (hR : R ≫ p = r) {x : (fiber p s : SSet) _⦋0⦌}
    {y : (fiber r s : SSet) _⦋0⦌}
    {η : Edge ((fiber p s).ι.app _ x) (R.app _ ((fiber r s).ι.app _ y))}
    (hη : IsUniversalArrow R η) (hs : (η.map p).edge = (nerve C).σ 0 s) :
    ∃ η' : Edge x ((fiber.map R hR s).app _ y),
      (η'.map (fiber p s).ι).edge = η.edge ∧ IsUniversalArrow (fiber.map R hR s) η' := by
  let Rs := fiber.map R hR s
  have hRs : Rs ≫ (fiber p s).ι = (fiber r s).ι ≫ R := fiber.map_ι R hR s
  have hz (z : (fiber r s : SSet) _⦋0⦌) : R.app _ ((fiber r s).ι.app _ z) =
      (fiber p s).ι.app _ (Rs.app _ z) := (congrArg (fun k ↦ k.app (op ⦋0⦌) z) hRs).symm
  have hf {y z : (fiber r s : SSet) _⦋0⦌} (f : Edge y z) :
      ((f.map Rs).map (fiber p s).ι).edge = ((f.map (fiber r s).ι).map R).edge :=
    congrArg (fun k ↦ k.app (op ⦋1⦌) f.edge) hRs
  have hη₀ : (η.ofEq rfl (hz y)).edge = η.edge := Edge.ofEq_edge η rfl (hz y)
  obtain ⟨η', hη'⟩ := fiber.exists_edge (η.ofEq rfl (hz y)) ((congrArg (p.app _) hη₀).trans hs)
  have hη'' : (η'.map (fiber p s).ι).edge = η.edge := (congrArg Edge.edge hη').trans hη₀
  refine ⟨η', hη'', fun z ↦ ⟨fun φ ψ h ↦ ?_, fun φ ↦ ?_⟩⟩
  · obtain ⟨φ, rfl⟩ := homMk_surjective φ
    obtain ⟨ψ, rfl⟩ := homMk_surjective ψ
    refine fiber.hom_ext_of_map_ι ((hη _).1 ?_)
    have h' : homMk (η'.map (fiber p s).ι) ≫ homMk ((φ.map Rs).map (fiber p s).ι) =
        homMk (η'.map (fiber p s).ι) ≫ homMk ((ψ.map Rs).map (fiber p s).ι) :=
      ((mapHomotopyCategory (fiber p s).ι).map_comp _ _).symm.trans
        ((congrArg (mapHomotopyCategory (fiber p s).ι).map h).trans
          ((mapHomotopyCategory (fiber p s).ι).map_comp _ _))
    exact homMk_square_of_edge_eq h' hη'' (hf φ) hη'' (hf ψ)
  · obtain ⟨g, rfl⟩ := homMk_surjective φ
    let g₀ := (g.map (fiber p s).ι).ofEq rfl (hz z).symm
    have hg₀ : g₀.edge = (g.map (fiber p s).ι).edge := Edge.ofEq_edge _ rfl (hz z).symm
    obtain ⟨φ, hφ⟩ := (hη ((fiber r s).ι.app _ z)).2 (homMk g₀)
    obtain ⟨f, rfl⟩ := homMk_surjective φ
    replace hφ : homMk η ≫ homMk (f.map R) = homMk g₀ := hφ
    have hfs : (toBase p).IsHomLift (𝟙 (nerveEquiv s)) (homMk (f.map R)) := by
      refine isHomLift_right _ _ (isHomLift_homMk_iff.2 (hs.trans (σ_zero_eq s))) ?_
      rw [hφ]
      exact isHomLift_homMk_iff.2 ((congrArg (p.app _) hg₀).trans
        ((fiber.map_map_ι_edge g).trans (σ_zero_eq s)))
    obtain ⟨f', rfl⟩ := fiber.exists_edge (p := r) f (((congrArg (fun k ↦ k.app (op ⦋1⦌) f.edge)
      hR).symm.trans (isHomLift_homMk_iff.1 hfs)).trans (σ_zero_eq s).symm)
    refine ⟨homMk f', fiber.hom_ext_of_map_ι ?_⟩
    refine ((mapHomotopyCategory (fiber p s).ι).map_comp _ _).trans ?_
    exact homMk_comp_homMk_eq_of_edge_eq (e' := η'.map (fiber p s).ι)
      (f' := (f'.map Rs).map (fiber p s).ι) (g' := g.map (fiber p s).ι) hη''.symm (hf f').symm
      hg₀ hφ

end SSet
