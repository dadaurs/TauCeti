/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitAction
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.ColimitHomotopy
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.HomotopyComposition
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.UniversalArrowComma
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.FiberwiseRealizations

/-!
# Endofunctors of a category of modules under the base category

Let `A` be a commutative algebra in a symmetric monoidal quasicategory `C` with fibrewise
realizations, and let `G` be a symmetric monoidal endofunctor of `Mod_A(C)^⊗` which preserves the
unit module `A`, with its structure of a commutative algebra. Let `A ⊗ M ⟶ G M` be a natural
transformation of functors of `M` in `Mod_A(C)`, whose restriction along the unit `1 ⟶ A` is the
identity of `A` for `M = A`. We consider the natural transformation of underlying objects
`M ⟶ A ⊗ M ⟶ G M`. If the composites `A ⊗ x ⟶ A ⊗ (A ⊗ x) ⟶ G (A ⊗ x)` are equivalences, that is,
if `G` commutes with free modules, then `M ⟶ G M` is an equivalence for all `M`.

## Main definitions

* `SSet.modulesOver.freeUnit`: the unit `x ⟶ A ⊗ x` of the free modules.

## Main results

* `SSet.modulesOver.exists_underlyingTransformation`: the transformation `M ⟶ A ⊗ M ⟶ G M`.
* `SSet.modulesOver.isIso_edge_of_free`: it is an equivalence on free modules.
* `SSet.modulesOver.isIso_edge`: it is an equivalence.

## References

* J. Lurie, *Higher Algebra*, Section 4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory

/-- **Composition of natural transformations** between functors to a quasicategory. -/
theorem Homotopy.exists_homMk_component_comp_eq {K X : SSet.{u}} [X.Quasicategory] {f g h : K ⟶ X}
    (α : Homotopy f g) (β : Homotopy g h) : ∃ γ : Homotopy f h, ∀ x,
      homMk (α.component x) ≫ homMk (β.component x) = homMk (γ.component x) := by
  let t := stdSimplex.isTerminalObj₀.from X
  have := (quasicategory_iff_of_isTerminal t stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨γ, -, hγ⟩ := InnerFibration.exists_homotopy_comp (p := t)
    (Edge.id ((stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌))) α β
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨γ, fun x ↦ homMk_comp_homMk (hγ x).some⟩

namespace modulesOver

open moduleFamily

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {A : (commAlgebras q : SSet) _⦋0⦌}

section Unit

variable [CoCartesianFibration q] (c : UnitalCleavage q) {s : X ⟶ bare A}

/-- The unit `x ⟶ A ⊗ x` of the free modules, for a section `s` of the equivalence of the objects
without action with `C^⊗`. -/
noncomputable def freeUnit (hs : s ≫ bareEval A = 𝟙 X) :
    Homotopy (𝟙 X) ((s ≫ (freeTensorAdjunction A c).left) ≫ value A modShape) :=
  .mk' (s ▷ _ ≫ (freeTensorAdjunction A c).unit.h ≫ bareEval A)
    (by rw [ι₀_comp_assoc, Homotopy.h₀_assoc, Category.id_comp, hs])
    (by
      rw [ι₁_comp_assoc, Homotopy.h₁_assoc, freeTensorAdjunction_right, ← forgetTensor_eq_value,
        forgetTensor_def]
      simp only [Category.assoc])

lemma freeUnit_h (hs : s ≫ bareEval A = 𝟙 X) : (freeUnit c hs).h =
    s ▷ _ ≫ (freeTensorAdjunction A c).unit.h ≫ bareEval A := (rfl)

lemma freeUnit_component_edge (hs : s ≫ bareEval A = 𝟙 X) (x : X _⦋0⦌) :
    ((freeUnit c hs).component x).edge =
      (bareEval A).app _ ((freeTensorAdjunction A c).unit.component (s.app _ x)).edge := by
  rw [Homotopy.component_edge, freeUnit, Homotopy.mk'_h, lift_whiskerRight_assoc, const_comp,
    Homotopy.component_edge, ← yonedaEquiv_comp, Category.assoc]

lemma freeUnit_h_comp (hs : s ≫ bareEval A = 𝟙 X) : (freeUnit c hs).h ≫ q = fst _ _ ≫ q := by
  have h : s ≫ bareπ A = q := by rw [← bareEval_comp, reassoc_of% hs]
  rw [freeUnit, Homotopy.mk'_h, Category.assoc, Category.assoc, bareEval_comp,
    RelativeAdjunction.unit_comp, whiskerRight_fst_assoc, h]

omit [CoCartesianFibration q] in
/-- The underlying object of a module is a functor over the finite pointed sets. -/
lemma value_modShape_comp : value A modShape.{u} ≫ q = π A := by
  rw [← forgetTensor_eq_value, forgetTensor_comp]

variable {G : CoCartesianFunctor (π A) (π A)}

/-- The natural transformation of underlying objects `M ⟶ A ⊗ M ⟶ G M` given by a natural
transformation `A ⊗ M ⟶ G M` of modules. -/
theorem exists_homotopy_underlying [X.Quasicategory] (hs : s ≫ bareEval A = 𝟙 X)
    (h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom) :
    ∃ γ : Homotopy (value A modShape) (G.hom ≫ value A modShape), ∀ M, homMk (γ.component M) =
      homMk ((freeUnit c hs).component ((value A modShape).app _ M)) ≫
        homMk ((h.component M).map (value A modShape)) := by
  obtain ⟨γ, hγ⟩ := Homotopy.exists_homMk_component_comp_eq
    ((freeUnit c hs).precomp (value A modShape)) (h.postcomp (value A modShape))
  refine ⟨γ, fun M ↦ (hγ M).symm.trans ?_⟩
  rw [Homotopy.component_precomp, Homotopy.component_postcomp]

omit [CoCartesianFibration q] in
/-- Composites of edges over degenerate edges lie over degenerate edges. -/
private lemma map_edge_eq_of_comp {Y : SSet.{u}} {p : Y ⟶ nerve FinPointed.{u}} {x y z : Y _⦋0⦌}
    {n : FinPointed.{u}} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : homMk g = homMk e ≫ homMk f) (he : (e.map p).edge = (nerve.edgeMk (𝟙 n)).edge)
    (hf : (f.map p).edge = (nerve.edgeMk (𝟙 n)).edge) :
    (g.map p).edge = (nerve.edgeMk (𝟙 n)).edge := by
  have h₁ := isHomLift_homMk_iff.2 he
  have h₂ := isHomLift_homMk_iff.2 hf
  refine isHomLift_homMk_iff.1 ?_
  rw [h]
  exact (Category.comp_id (𝟙 n)) ▸ IsHomLift.comp _ _ _ _ _

/-- The components of a natural transformation over the identity lie over the identity. -/
lemma map_component_edge {Y Z : SSet.{u}} {p : Z ⟶ nerve FinPointed.{u}} {f g : Y ⟶ Z}
    (H : Homotopy f g) (hH : H.h ≫ p = fst _ _ ≫ f ≫ p) {y : Y _⦋0⦌} {n : FinPointed.{u}}
    (hy : p.app _ (f.app _ y) = n.vertex) :
    ((H.component y).map p).edge = (nerve.edgeMk (𝟙 n)).edge := by
  rw [H.map_component_edge hH, hy]
  exact nerve.σ_zero_nerveEquiv_symm n

private lemma comp_eq {M Y S : SSet.{u}} {p : M ⟶ S} {q : Y ⟶ S} {V : M ⟶ Y} {F : Y ⟶ M}
    (hV : V ≫ q = p) (hF : F ≫ p = q) : (V ≫ F) ≫ p = p := by
  rw [Category.assoc, hF, hV]

private lemma comp_comp_eq {M Y S : SSet.{u}} {p : M ⟶ S} {q : Y ⟶ S} {V : M ⟶ Y} {F : Y ⟶ M}
    (hV : V ≫ q = p) (hF : F ≫ p = q) : ((V ≫ F) ≫ V) ≫ q = V ≫ q := by
  rw [Category.assoc, hV, comp_eq hV hF]

private lemma postcomp_h_comp {M Y S : SSet.{u}} {p : M ⟶ S} {q : Y ⟶ S} {V : M ⟶ Y} {F : Y ⟶ M}
    {G : M ⟶ M} (hV : V ≫ q = p) (hF : F ≫ p = q) (h : Homotopy (V ≫ F) G)
    (hh : h.h ≫ p = fst _ _ ≫ p) : (h.postcomp V).h ≫ q = fst _ _ ≫ ((V ≫ F) ≫ V) ≫ q := by
  rw [Homotopy.postcomp_h, Category.assoc, hV, hh, Category.assoc, hV, comp_eq hV hF]

/-- The free module functor is a functor over the finite pointed sets. -/
lemma free_comp (hs : s ≫ bareEval A = 𝟙 X) :
    (s ≫ (freeTensorAdjunction A c).left) ≫ π A = q := by
  rw [Category.assoc, RelativeAdjunction.left_comp, ← bareEval_comp, reassoc_of% hs]

omit [CoCartesianFibration q] in
private lemma app_value_modShape {M : (modulesOver A) _⦋0⦌} {n : FinPointed.{u}}
    (hM : (π A).app _ M = n.vertex) :
    q.app _ ((value A modShape).app _ M) = (smashForget.obj (modShape, n)).vertex :=
  (Edge.map (mapShape A M (𝟙 modShape)) q).src_eq.symm.trans
    ((congrArg _ (map_mapShape_edge hM (𝟙 modShape))).trans (nerve.edgeMk _).src_eq)

/-- The natural transformation of underlying objects, with its properties. -/
theorem exists_underlyingTransformation [X.Quasicategory] (hs : s ≫ bareEval A = 𝟙 X)
    (h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom)
    (hh : h.h ≫ π A = fst _ _ ≫ π A)
    (hself : ∀ t : Edge
      ((value A modShape).app _ (G.hom.app _ ((self A).app _ (FinPointed.mk 1).vertex)))
      ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex)),
      t.edge = (Edge.id
        ((value A modShape).app _ ((self A).app _ (FinPointed.mk 1).vertex))).edge →
      (homMk ((freeUnit c hs).component _) ≫
        homMk ((h.component _).map (value A modShape))) ≫ homMk t = 𝟙 _) :
    ∃ (γ : Homotopy (value A modShape) (G.hom ≫ value A modShape)) (κ : UnderlyingTransformation G),
      (∀ M, κ.edge M = γ.component M) ∧ ∀ M, homMk (κ.edge M) =
        homMk ((freeUnit c hs).component ((value A modShape).app _ M)) ≫
          homMk ((h.component M).map (value A modShape)) := by
  obtain ⟨γ, hγ⟩ := exists_homotopy_underlying c hs h
  refine ⟨γ, ⟨γ.component, fun e ↦ γ.homMk_component_naturality e, fun {M n} hM ↦ ?_,
    fun t ht ↦ ?_⟩, fun _ ↦ rfl, hγ⟩
  · have hq := app_value_modShape hM
    refine map_edge_eq_of_comp (hγ M) (map_component_edge _ ?_ hq) ?_
    · rw [freeUnit_h_comp, Category.id_comp]
    · have hF := free_comp c hs
      refine (congrArg (fun e ↦ (Edge.map e q).edge)
        (h.component_postcomp (value A modShape) M).symm).trans (map_component_edge _
          (postcomp_h_comp value_modShape_comp hF h hh) ?_)
      exact (congrArg (fun f ↦ f.app (op ⦋0⦌) M) (comp_comp_eq value_modShape_comp hF)).trans hq
  · exact (congrArg (· ≫ homMk t) (hγ _)).trans (hself t ht)

private lemma homMk_comp_eq_of_edge_eq {Y : SSet.{u}} {x x' y z : Y _⦋0⦌}
    {e : Edge x y} {e' : Edge x' y} (he : e.edge = e'.edge)
    {f g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z} (h : homMk e ≫ f = homMk e ≫ g) :
    homMk e' ≫ f = homMk e' ≫ g := by
  obtain rfl : x = x' := by rw [← e.src_eq, he, e'.src_eq]
  obtain rfl := Edge.ext he
  exact h

end Unit

section Free

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal
    [SymmetricMonoidal q] : CoCartesianFibration q :=
  SymmetricMonoidal.toCoCartesianFibration

variable [SymmetricMonoidal q] (c : UnitalCleavage q) {s : X ⟶ bare A}
  {G : CoCartesianFunctor (π A) (π A)}

/-- **The comparison on free modules.** The map of underlying objects `A ⊗ x ⟶ G (A ⊗ x)` is given
by the map of modules `A ⊗ x ⟶ A ⊗ (A ⊗ x) ⟶ G (A ⊗ x)`. -/
theorem exists_edge_of_free (hq : HasFiberwiseRealizations q)
    (hs : s ≫ bareEval A = 𝟙 X)
    (hG : self A ≫ G.hom = self A)
    (h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom)
    (hh : h.h ≫ π A = fst _ _ ≫ π A) (κ : UnderlyingTransformation G)
    (hκ : ∀ M, homMk (κ.edge M) =
        homMk ((freeUnit c hs).component ((value A modShape).app _ M)) ≫
          homMk ((h.component M).map (value A modShape))) {x : X _⦋0⦌}
    (hx : q.app _ x = (FinPointed.mk 1).vertex) :
    ∃ e : Edge ((s ≫ (freeTensorAdjunction A c).left).app _ x)
        (G.hom.app _ ((s ≫ (freeTensorAdjunction A c).left).app _ x)),
      homMk e = homMk (((freeUnit c hs).component x).map (s ≫ (freeTensorAdjunction A c).left)) ≫
        homMk (h.component ((s ≫ (freeTensorAdjunction A c).left).app _ x)) ∧
      (e.map (π A)).edge = (nerve.edgeMk (𝟙 (FinPointed.mk.{u} 1))).edge ∧
      homMk (κ.edge ((s ≫ (freeTensorAdjunction A c).left).app _ x)) =
        homMk (e.map (value A modShape)) := by
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have hq' : s ≫ bareπ A = q := by rw [← bareEval_comp, reassoc_of% hs]
  let F := s ≫ (freeTensorAdjunction A c).left
  let V := value A modShape
  have hF : F ≫ π A = q := free_comp c hs
  have hx' : (bareπ A).app _ (s.app _ x) = (FinPointed.mk 1).vertex :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) x) hq').trans hx
  have hM : (π A).app _ (F.app _ x) = (FinPointed.mk 1).vertex :=
    (congrArg (fun f ↦ f.app (op ⦋0⦌) x) hF).trans hx
  obtain ⟨η, φ, hη, hφ, hφq, ⟨D⟩⟩ := exists_freePair_unit c hx' (M := F.app _ x) rfl
    (isIso_zigzag_freeTensorAdjunction A c _)
  let u := (freeUnit c hs).component x
  obtain ⟨e, he⟩ := homMk_surjective (homMk (u.map F) ≫ homMk (h.component (F.app _ x)))
  have hV := (congrArg (mapHomotopyCategory V).map he).trans (Functor.map_comp _ _ _)
  have huq : ((u.map F).map (π A)).edge = (nerve.edgeMk (𝟙 (.mk 1))).edge := by
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌) u.edge) hF).trans (map_component_edge _ ?_ hx)
    rw [freeUnit_h_comp, Category.id_comp]
  have heq : (e.map (π A)).edge = (nerve.edgeMk (𝟙 (.mk 1))).edge := by
    have hc := comp_eq value_modShape_comp hF
    exact map_edge_eq_of_comp he huq (map_component_edge _ (hh.trans (congrArg (_ ≫ ·) hc.symm))
      ((congrArg (fun f ↦ f.app (op ⦋0⦌) (F.app _ x)) hc).trans hM))
  refine ⟨e, he, heq, κ.homMk_edge_eq_of_freePair hq G hG hM c hφ hφq D e heq
    (homMk_comp_eq_of_edge_eq (e := u) ((freeUnit_component_edge c hs x).trans
      ((congrArg ((bareEval A).app _) hη.symm).trans D.val_edge.symm)) ?_)⟩
  rw [hκ, ← Category.assoc]
  refine (congrArg (· ≫ _) ((freeUnit c hs).homMk_component_naturality u)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (homMk u ≫ ·) hV.symm)

/-- **The comparison on free modules is an equivalence** if `A ⊗ x ⟶ A ⊗ (A ⊗ x) ⟶ G (A ⊗ x)` is. -/
theorem isIso_edge_of_free (hq : HasFiberwiseRealizations q)
    (hs : s ≫ bareEval A = 𝟙 X)
    (hG : self A ≫ G.hom = self A)
    (h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom)
    (hh : h.h ≫ π A = fst _ _ ≫ π A) (κ : UnderlyingTransformation G)
    (hκ : ∀ M, homMk (κ.edge M) =
        homMk ((freeUnit c hs).component ((value A modShape).app _ M)) ≫
          homMk ((h.component M).map (value A modShape))) {x : X _⦋0⦌}
    (hx : q.app _ x = (FinPointed.mk 1).vertex)
    (hi : IsIso (homMk (((freeUnit c hs).component x).map (s ≫ (freeTensorAdjunction A c).left)) ≫
      homMk (h.component ((s ≫ (freeTensorAdjunction A c).left).app _ x)))) :
    IsIso (homMk (κ.edge ((s ≫ (freeTensorAdjunction A c).left).app _ x))) := by
  obtain ⟨e, he, -, key⟩ := exists_edge_of_free c hq hs hG h hh κ hκ hx
  rw [key]
  have : IsIso (homMk e) := he ▸ hi
  exact inferInstanceAs (IsIso ((mapHomotopyCategory (value A modShape)).map (homMk e)))

private lemma isUniversalArrow_comp {Y Z W : SSet.{u}} [Y.Quasicategory] [Z.Quasicategory]
    [W.Quasicategory] {R : Y ⟶ Z} {i : Z ⟶ W} [IsFullyFaithful i] {V : Y ⟶ W} (hV : R ≫ i = V)
    {z : Z _⦋0⦌} {y : Y _⦋0⦌} {η : Edge z (R.app _ y)} (hη : IsUniversalArrow R η) {w : W _⦋0⦌}
    {η' : Edge w (V.app _ y)} (h : η'.edge = i.app _ η.edge) : IsUniversalArrow V η' := by
  subst hV
  obtain rfl : w = i.app _ z := by rw [← η'.src_eq, h, ← (η.map i).src_eq, Edge.map_edge]
  obtain rfl : η' = η.map i := Edge.ext h
  exact (isUniversalArrow_comp_iff i η).2 hη

/-- The unit of the free modules is a universal arrow for the functor to underlying objects. -/
theorem isUniversalArrow_freeUnit (hq : HasFiberwiseRealizations q) (hs : s ≫ bareEval A = 𝟙 X)
    (x : X _⦋0⦌) : IsUniversalArrow (value A modShape)
      (d := (s ≫ (freeTensorAdjunction A c).left).app _ x) ((freeUnit c hs).component x) := by
  have hi : InnerFibration q := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have := IsFullyFaithful.of_rlp_monomorphisms (rlp_bareEval A)
  refine isUniversalArrow_comp (R := (freeTensorAdjunction A c).right) (i := bareEval A)
    (by rw [freeTensorAdjunction_right, ← forgetTensor_def, forgetTensor_eq_value])
    ((freeTensorAdjunction A c).isUniversalArrow_of_isIso (isIso_zigzag_freeTensorAdjunction A c)
      (d := (freeTensorAdjunction A c).left.app _ (s.app _ x))
      ((freeTensorAdjunction A c).unit.component (s.app _ x))
      ((freeTensorAdjunction A c).zigzag_def _ ▸ isIso_zigzag_freeTensorAdjunction A c (s.app _ x)))
    (freeUnit_component_edge c hs x)

/-- Each module is the realization of a simplicial object of free modules. -/
private lemma exists_resolution (hq : HasFiberwiseRealizations q)
    (hs : s ≫ bareEval A = 𝟙 X) (M : (modulesOver A) _⦋0⦌) :
    ∃ φ : join simplicialShape.{u} Δ[0] ⟶ modulesOver A, IsColimitCocone φ ∧
      φ ≫ π A = const ((π A).app _ M) ∧
      (∃ a : Edge (yonedaEquiv (join.inr _ _ ≫ φ)) M, a.IsEquivalence) ∧
      ∀ k : simplicialShape.{u} _⦋0⦌, ∃ (x : X _⦋0⦌) (_ : q.app _ x = (π A).app _ M)
        (i : Edge ((s ≫ (freeTensorAdjunction A c).left).app _ x) ((join.inl _ _ ≫ φ).app _ k)),
          i.IsEquivalence := by
  have hi : InnerFibration q := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hb : CoCartesianFibration (bareπ A) := coCartesianFibration_bareπ A
  have : (bare A).Quasicategory := quasicategory_of_innerFibration (bareπ A)
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  have hE := QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
      (X := ⟨bare A, inferInstance⟩) (Y := ⟨X, inferInstance⟩)
      (p := ObjectProperty.homMk _) (rlp_bareEval A)
  have := IsFullyFaithful.of_rlp_monomorphisms (rlp_bareEval A)
  obtain ⟨φ, h₁, h₂, ⟨a, ha, -⟩, h₃⟩ := (freeTensorAdjunction A c).exists_isColimitCocone_resolution
    (isIso_zigzag_freeTensorAdjunction A c) (hasFiberwiseRealizations_π A hq) (by
      rw [freeTensorAdjunction_right]
      exact fun _ _ e he ↦ isEquivalence_of_map_forgetTensor A hq e
        ((he.map (bareEval A)).of_edge_eq
          (congrArg (fun f ↦ f.app (op ⦋1⦌) e.edge) (forgetTensor_def A)).symm)) (by
      rw [freeTensorAdjunction_right]
      intro n ψ hn hψ
      refine (hE.isColimitCocone_comp_iff _).1 ?_
      have h := isColimitCocone_comp_forgetTensor A hq hn hψ
      rw [forgetTensor_def] at h
      exact h) M
  refine ⟨φ, h₁, h₂, ⟨a, ha⟩, fun k ↦ ?_⟩
  obtain ⟨y, i, hi, hiq⟩ := h₃ k
  have hy : (bareEval A).app _ (s.app _ ((bareEval A).app _ y)) = (bareEval A).app _ y :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) ((bareEval A).app _ y)) hs
  have hy' : q.app _ ((bareEval A).app _ y) = (π A).app _ M := by
    have h := (i.map (π A)).src_eq
    refine (congrArg (fun f ↦ f.app (op ⦋0⦌) y) ((bareEval_comp A).trans
      (freeTensorAdjunction A c).left_comp.symm)).trans (h.symm.trans ?_)
    exact (congrArg ((nerve FinPointed.{u}).δ 1) (hiq.trans (Edge.id_edge _).symm)).trans
      (Edge.id _).src_eq
  let r : Edge ((bareEval A).app _ (s.app _ ((bareEval A).app _ y))) ((bareEval A).app _ y) :=
    (Edge.id ((bareEval A).app _ y)).ofEq hy.symm rfl
  have hr : r.IsEquivalence := (Edge.isEquivalence_id ((bareEval A).app _ y)).of_edge_eq
    (Edge.ofEq_edge _ hy.symm rfl).symm
  obtain ⟨t, ht⟩ : ∃ t : Edge (s.app _ ((bareEval A).app _ y)) y,
      homMk (t.map (bareEval A)) = homMk r := by
    have hf : Function.Surjective ((mapHomotopyCategory (bareEval A)).map :
      (HomotopyCategory.mk (s.app _ ((bareEval A).app _ y)) ⟶ HomotopyCategory.mk y) → _) :=
      Functor.map_surjective _
    obtain ⟨t', ht'⟩ := hf (homMk r)
    obtain ⟨t, rfl⟩ := homMk_surjective t'
    exact ⟨t, ht'⟩
  have ht' : t.IsEquivalence := by
    refine (Edge.isEquivalence_map_iff_of_isFullyFaithful (bareEval A) _).1
      ((Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ?_)
    rw [ht]
    exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hr
  have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
    (ht'.map (freeTensorAdjunction A c).left)
  have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hi
  obtain ⟨j, hj⟩ := homMk_surjective (homMk (t.map (freeTensorAdjunction A c).left) ≫ homMk i)
  refine ⟨_, hy', j, (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2 ?_⟩
  rw [hj]
  infer_instance

/-- **The comparison is an equivalence.** The natural transformation `M ⟶ A ⊗ M ⟶ G M` of underlying
objects is an equivalence if `G` commutes with free modules and with realizations. -/
theorem isIso_edge [X.Quasicategory] (hq : HasFiberwiseRealizations q)
    (hs : s ≫ bareEval A = 𝟙 X)
    (hG : self A ≫ G.hom = self A)
    (hGr : ∀ φ : join simplicialShape.{u} Δ[0] ⟶ modulesOver A,
      φ ≫ π A = const (FinPointed.mk 1).vertex → IsColimitCocone φ → IsColimitCocone (φ ≫ G.hom))
    (h : Homotopy (value A modShape ≫ s ≫ (freeTensorAdjunction A c).left) G.hom)
    (hh : h.h ≫ π A = fst _ _ ≫ π A) (κ : UnderlyingTransformation G)
    (γ : Homotopy (value A modShape) (G.hom ≫ value A modShape))
    (hγ : ∀ M, κ.edge M = γ.component M)
    (hκ : ∀ M, homMk (κ.edge M) =
        homMk ((freeUnit c hs).component ((value A modShape).app _ M)) ≫
          homMk ((h.component M).map (value A modShape)))
    (hi : ∀ x, IsIso (homMk (((freeUnit c hs).component x).map
      (s ≫ (freeTensorAdjunction A c).left)) ≫
        homMk (h.component ((s ≫ (freeTensorAdjunction A c).left).app _ x))))
    {M : (modulesOver A) _⦋0⦌} (hM : (π A).app _ M = (FinPointed.mk 1).vertex) :
    IsIso (homMk (κ.edge M)) := by
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have : (modulesOver A).Quasicategory := quasicategory_of_innerFibration (π A)
  let V := value A modShape
  obtain ⟨φ, h₁, h₂, ⟨a, ha⟩, h₃⟩ := exists_resolution c hq hs M
  rw [hM] at h₂
  -- The comparison is invariant under equivalences.
  have key {N N' : (modulesOver A) _⦋0⦌} (e : Edge N N') (he : e.IsEquivalence)
      (hN : IsIso (homMk (κ.edge N))) : IsIso (homMk (κ.edge N')) := by
    have h₁ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (he.map V)
    have h₂ := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 ((he.map G.hom).map V)
    have h := κ.naturality e
    rw [← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance
  refine key a ha ?_
  have hV {n} {ψ : join simplicialShape.{u} Δ[0] ⟶ modulesOver A} (hn : ψ ≫ π A = const n)
      (hψ : IsColimitCocone ψ) : IsColimitCocone (ψ ≫ V) := by
    have hV : forgetTensor A = V := forgetTensor_eq_value A
    exact hV ▸ isColimitCocone_comp_forgetTensor A hq hn hψ
  have h := isEquivalence_component_of_isColimitCocone (γ.precomp φ) (hV h₂ h₁)
    (hV (n := (FinPointed.mk 1).vertex) (ψ := φ ≫ G.hom) (by rw [Category.assoc, G.hom_comp, h₂])
      (hGr φ h₂ h₁)) (fun k ↦ ?_) (yonedaEquiv (𝟙 _))
  · have hv : yonedaEquiv (join.inr simplicialShape.{u} Δ[0] ≫ φ) =
        φ.app _ ((join.inr _ _).app _ (yonedaEquiv (𝟙 _))) := by
      rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.id_comp]
    rw [Homotopy.component_precomp, ← hγ, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at h
    rw [hv]
    exact h
  · obtain ⟨x, hx, i, hi'⟩ := h₃ k
    rw [Homotopy.component_precomp, ← hγ, Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk]
    refine key i hi' (isIso_edge_of_free c hq hs hG h hh κ hκ (hx.trans hM) (hi x))

end Free

end modulesOver

end SSet
