/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CommAlgebra.UnderlyingFunctor
public import TauCeti.AlgebraicTopology.Quasicategory.EndAlgebra.Strict
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.WeightedNerveTerminal
import TauCeti.AlgebraicTopology.Quasicategory.LeftComma.Universal

/-!
# The universal property of the underlying object of the endomorphism algebra

Let `f_t : C ⟶ D_t` be a strict family of symmetric monoidal functors with compatible objects
`x_t` of `D_t`, and `R` the functor from `t` to the endomorphism algebras of `x_t`. We show that the
maps from an object `c` of `C` to the object underlying `R_t` are the maps `f_t c ⟶ x_t`, naturally
in `t`.

## Main definitions and results

* `SSet.commAlgebras.underlying`: the functor of underlying objects of a functor to the commutative
  algebras of a strict symmetric monoidal quasicategory.
* `SSet.IsEndAlgebra.exists_counit`: the universal property, stated with the counits
  `ε_t : f_t (R t) ⟶ x_t`.

## References

* P. Scholze, *Geometry and Higher Category Theory*, Theorem 3.11.
* J. Lurie, *Higher Algebra*, Section 4.7.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial Opposite TauCeti Functor.weightedNerve

open scoped Prod

namespace SSet

open InfinityOperad HomotopyCategory

variable {T : Type u} [SmallCategory T] {V : FinPointed.{u} ⥤ SSet.{u}}

/-- The underlying objects of a functor `R` to the commutative algebras of a strict symmetric
monoidal quasicategory. -/
noncomputable def commAlgebras.underlying {W : SSet.{u}} (R : W ⟶ commAlgebras (π V)) :
    W ⟶ V.obj (.mk 1) :=
  R ≫ (commAlgebrasIso (π V)).hom ≫ algebraFunctors.forget (π V) ≫ (fiberIso V (.mk 1)).hom

lemma commAlgebras.underlying_def {W : SSet.{u}} (R : W ⟶ commAlgebras (π V)) :
    underlying R = R ≫ (commAlgebrasIso (π V)).hom ≫ algebraFunctors.forget (π V) ≫
      (fiberIso V (.mk 1)).hom := (rfl)

lemma commAlgebras.underlying_comp_ι (R : nerve T ⟶ commAlgebras (π V)) :
    underlying R ≫ ι V (.mk 1) =
      nerveMap (CategoryTheory.Prod.sectR (FinPointed.mk.{u} 1) T) ≫ toDiagram R := by
  rw [nerveMap_sectR_toDiagram, underlying, Category.assoc, Category.assoc, Category.assoc,
    fiberIso_hom_ι]
  rfl

variable {X : FinPointed.{u} × T ⥤ SSet.{u}} [∀ n, Quasicategory (V.obj n)]
  [∀ l, Quasicategory (X.obj l)] {f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X}
  {x : ∀ l, (X.obj l) _⦋0⦌} {hx : ∀ {l l' : FinPointed.{u} × T} (g : l ⟶ l'),
    (X.map g).app _ (x l) = x l'}

/-- The functor `C ⟶ D_t` of a strict family. -/
abbrev strictFamilyMap (f : CategoryTheory.Prod.fst _ _ ⋙ V ⟶ X) (t : T) :
    V.obj (.mk 1) ⟶ X.obj (.mk 1, t) :=
  f.app (.mk 1, t)

omit [∀ n, Quasicategory (V.obj n)] [∀ l, Quasicategory (X.obj l)] in
private lemma arrowsToBase_app_ι (l : FinPointed.{u} × T)
    (z : (leftComma (f.app l) (x l)) _⦋0⦌) :
    (arrowsToBase f x hx).app (op ⦋0⦌) ((ι (leftComma.diagram f x hx) l).app _ z) =
      (ι V l.1).app _ ((leftComma.π (f.app l) (x l)).app (op ⦋0⦌) z) := by
  have h : ι (leftComma.diagram f x hx) l ≫ arrowsToBase f x hx =
      leftComma.π (f.app l) (x l) ≫ ι V l.1 := by
    rw [arrowsToBase_def, ι_map_assoc, ι_baseChange]
    rfl
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) z

omit [∀ n, Quasicategory (V.obj n)] [∀ l, Quasicategory (X.obj l)] in
private lemma eq_of_ι_app_eq {t t' : T} (g : t ⟶ t')
    {z : (leftComma (f.app (.mk 1, t)) (x (.mk 1, t))) _⦋0⦌}
    {z' : (leftComma (f.app (.mk 1, t')) (x (.mk 1, t'))) _⦋0⦌}
    (e : Edge (((leftComma.diagram f x hx).map
      (𝟙 (FinPointed.mk 1) ×ₘ g : (.mk 1, t) ⟶ (.mk 1, t'))).app _ z) z')
    {y : (V.obj (.mk 1)) _⦋1⦌} (h : (ι V (.mk 1)).app _ y = (arrowsToBase f x hx).app _
      (edgeMk (Φ := leftComma.diagram f x hx) (𝟙 (FinPointed.mk 1) ×ₘ g) e).edge) :
    y = (leftComma.π (f.app (.mk 1, t')) (x (.mk 1, t'))).app _ e.edge := by
  rw [arrowsToBase_def] at h
  have h₁ := congrArg (fun s : V.weightedNerve _⦋1⦌ ↦
    (⟨s.base.obj 1, s.fib 1⟩ : Σ n, (V.obj n) _⦋1⦌)) h
  exact (ι_app_fib_last (Φ := V) (.mk 1) y).symm.trans (eq_of_heq (Sigma.mk.inj h₁).2)

/-- The factorization property only depends on the edges. -/
private lemma bijective_of_eq {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    {b : B _⦋0⦌} {z : (leftComma f b) _⦋0⦌} (hz : (leftComma f b).IsTerminalVertex z)
    {a : A _⦋0⦌} (ha : a = (leftComma.π f b).app _ z) {ε : Edge (f.app _ a) b}
    (hε : ε.edge = (leftComma.leg z).edge) (c : A _⦋0⦌) :
    Function.Bijective fun φ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk a ↦
      (mapHomotopyCategory f).map φ ≫ homMk ε := by
  subst ha
  obtain rfl : ε = leftComma.leg z := Edge.ext hε
  exact leftComma.bijective_of_isTerminalVertex hz c

/-- Compatibility of the arrows only depends on the edges. -/
private lemma homMk_comp_of_eq {A B : SSet.{u}} [B.Quasicategory] {f : A ⟶ B}
    {b : B _⦋0⦌} {z z' : (leftComma f b) _⦋0⦌} (e : Edge z z') {a a' : A _⦋0⦌}
    (ha : a = (leftComma.π f b).app _ z) (ha' : a' = (leftComma.π f b).app _ z')
    {ε : Edge (f.app _ a) b} {ε' : Edge (f.app _ a') b} (hε : ε.edge = (leftComma.leg z).edge)
    (hε' : ε'.edge = (leftComma.leg z').edge) (k : Edge a a')
    (hk : k.edge = (leftComma.π f b).app _ e.edge) :
    homMk (k.map f) ≫ homMk ε' = homMk ε := by
  subst ha ha'
  obtain rfl : ε = leftComma.leg z := Edge.ext hε
  obtain rfl : ε' = leftComma.leg z' := Edge.ext hε'
  obtain rfl : k = e.map _ := Edge.ext (hk.trans (Edge.map_edge _ _).symm)
  exact leftComma.homMk_comp_homMk_leg e

omit [∀ n, Quasicategory (V.obj n)] [∀ l, Quasicategory (X.obj l)] in
/-- **The universal property of the endomorphism object.** The maps from `c` to the object
underlying `R t` are the maps from `f_t c` to `x_t`. The correspondence is given by counits
`ε_t : f_t (R t) ⟶ x_t`, which are natural in `t`. -/
theorem IsEndAlgebra.exists_counit [∀ n, Quasicategory (V.obj n)]
    [∀ l, Quasicategory (X.obj l)] {R : nerve T ⟶ commAlgebras (π V)}
    (hR : IsEndAlgebra f x hx R) :
    ∃ ε : ∀ t : T, Edge ((strictFamilyMap f t).app _
        ((commAlgebras.underlying R).app _ (nerveEquiv.symm t))) (x (.mk 1, t)),
      (∀ (t : T) (c : (V.obj (.mk 1)) _⦋0⦌), Function.Bijective
        fun φ : HomotopyCategory.mk c ⟶
            HomotopyCategory.mk ((commAlgebras.underlying R).app _ (nerveEquiv.symm t)) ↦
          (mapHomotopyCategory (strictFamilyMap f t)).map φ ≫ homMk (ε t)) ∧
      ∀ {t t' : T} (g : t ⟶ t') (ε' : Edge ((strictFamilyMap f t').app _
          ((commAlgebras.underlying R).app _ (nerveEquiv.symm t))) (x (.mk 1, t'))),
        ε'.edge = (X.map (𝟙 (FinPointed.mk 1) ×ₘ g)).app _ (ε t).edge →
        homMk (((nerve.edgeMk g).map (commAlgebras.underlying R)).map (strictFamilyMap f t')) ≫
          homMk (ε t') = homMk ε' := by
  obtain ⟨s, hs, hs', hR⟩ := hR
  have hF : commAlgebras.underlying R ≫ ι V (.mk 1) =
      nerveMap (CategoryTheory.Prod.sectR (FinPointed.mk.{u} 1) T) ≫ s ≫ arrowsToBase f x hx := by
    rw [commAlgebras.underlying_comp_ι, hR]
  choose z hz hz' using fun t : T ↦ exists_isTerminalVertex_of_section hs hs' (FinPointed.mk 1, t)
  have hF₀ (t : T) : (commAlgebras.underlying R).app (op ⦋0⦌) (nerveEquiv.symm t) =
      (leftComma.π (f.app (.mk 1, t)) (x (.mk 1, t))).app (op ⦋0⦌) (z t) := by
    refine ι_app_injective (Φ := V) (.mk 1) (op ⦋0⦌) ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌))
      (nerveEquiv.symm t)).trans ?_
    exact (congrArg ((arrowsToBase f x hx).app (op ⦋0⦌)) (hz' t)).trans
      (arrowsToBase_app_ι (.mk 1, t) (z t))
  have (t : T) : Quasicategory ((CategoryTheory.Prod.fst FinPointed.{u} T ⋙ V).obj (.mk 1, t)) :=
    inferInstanceAs (Quasicategory (V.obj (.mk 1)))
  obtain ⟨ε, hε⟩ : ∃ ε : ∀ t : T, Edge ((strictFamilyMap f t).app _
      ((commAlgebras.underlying R).app _ (nerveEquiv.symm t))) (x (.mk 1, t)),
        ∀ t, (ε t).edge = (leftComma.leg (z t)).edge :=
    ⟨fun t ↦ (leftComma.leg (z t)).ofEq
      (congrArg ((strictFamilyMap f t).app (op ⦋0⦌)) (hF₀ t).symm) rfl,
        fun t ↦ Edge.ofEq_edge _ (congrArg ((strictFamilyMap f t).app (op ⦋0⦌)) (hF₀ t).symm) rfl⟩
  refine ⟨ε, fun t c ↦ bijective_of_eq (hz t) (hF₀ t) (hε t) c, fun {t t'} g ε' hε' ↦ ?_⟩
  obtain ⟨g₀, e, he⟩ : ∃ (g₀ : (FinPointed.mk 1, t) ⟶ (FinPointed.mk 1, t'))
      (e : Edge (((leftComma.diagram f x hx).map g₀).app _ (z t)) (z t')),
        (edgeMk g₀ e).edge = s.app _ (nerve.edgeMk (𝟙 (FinPointed.mk 1) ×ₘ g)).edge :=
    ⟨_, _, (congrArg Edge.edge (edgeMk_edgeEquiv (.ofEq ((nerve.edgeMk
      (𝟙 (FinPointed.mk 1) ×ₘ g)).map s) (hz' t) (hz' t')))).trans
        ((Edge.ofEq_edge _ _ _).trans (Edge.map_edge _ _))⟩
  obtain rfl : g₀ = 𝟙 (FinPointed.mk 1) ×ₘ g := by
    have h₁ := ((π_app _).symm.trans (congrArg ((π _).app (op ⦋1⦌)) he)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋1⦌)) _)
    exact Arrow.mk_injective _ _ (ComposableArrows.mk₁_eq_mk₁_iff.1 h₁)
  have h₁ : (leftComma.diagram f x hx).map (𝟙 (FinPointed.mk 1) ×ₘ g) ≫
      leftComma.π (f.app (.mk 1, t')) (x (.mk 1, t')) = leftComma.π (f.app (.mk 1, t)) _ :=
    (leftComma.map_π _ _).trans ((congrArg (_ ≫ ·) (V.map_id _)).trans (Category.comp_id _))
  have h₂ : (nerveMap (CategoryTheory.Prod.sectR (FinPointed.mk.{u} 1) T)).app (op ⦋1⦌)
      (nerve.edgeMk g).edge = (nerve.edgeMk (𝟙 (FinPointed.mk 1) ×ₘ g)).edge :=
    (Edge.map_edge _ _).symm.trans ((congrArg Edge.edge (nerve.edgeMk_map_nerveMap
      (CategoryTheory.Prod.sectR (FinPointed.mk.{u} 1) T) g)).trans (Edge.ofEq_edge _ _ _))
  have h₃ := (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌))
    (nerve.edgeMk g).edge).trans (congrArg ((arrowsToBase f x hx).app (op ⦋1⦌))
      ((congrArg (s.app (op ⦋1⦌)) h₂).trans he.symm))
  refine homMk_comp_of_eq e ((hF₀ t).trans (ConcreteCategory.congr_hom
    (NatTrans.congr_app h₁ (op ⦋0⦌)) (z t)).symm) (hF₀ t') (hε'.trans ?_) (hε t') _ ?_
  · exact (congrArg ((X.map (𝟙 (FinPointed.mk 1) ×ₘ g)).app (op ⦋1⦌)) (hε t)).trans
      (leftComma.leg_map_edge _ _ _).symm
  · exact (Edge.map_edge _ _).trans (eq_of_ι_app_eq g e h₃)

end SSet

end
