/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.Triangle
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Equivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.QCat
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
public import TauCeti.AlgebraicTopology.Quasicategory.WeakCategoricalEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Grids in a quasicategory

Let `C` be a simplicial set and let `R` be a set of squares `Δ[1] ⊗ Δ[1] ⟶ C`. The square grids
`Δ[n] ⊗ Δ[n] ⟶ C` all of whose squares belong to `R` form a simplicial set `squareNerve R`, the
diagonal of the bisimplicial set `squareBinerve R` of rectangular grids. The triangular grids
`N({i ≤ j}) ⟶ C` all of whose squares belong to `R` form a simplicial set `upperNerve R`.

If `C` is a quasicategory, restriction from square grids to triangular grids is a weak categorical
equivalence. Indeed the triangular grids map to the restricted diagonal of `squareBinerve R` by a
trivial fibration, since a triangular grid is a coherent composite of its rectangles, and the
restricted diagonal has the same diagrams as the diagonal.

## Main declarations

* `TauCeti.triangleNerve`: the cosimplicial simplicial set of nerves of triangles.
* `TauCeti.squareNerve`, `TauCeti.upperNerve`: square and triangular grids.
* `TauCeti.rlp_monomorphisms_upperNerveToRestrictedDiagonal`: triangular grids and the restricted
  diagonal of the rectangular grids.
* `TauCeti.weakCategoricalEquivalences_toUpperNerve`: square grids and triangular grids have the
  same diagrams.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 4.
-/

@[expose] public section

universe u

open CategoryTheory SSet CategoryTheory.Prod Simplicial Opposite CategoryTheory.nerve
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed

namespace TauCeti

namespace Triangle

variable {m n : ℕ}

/-- The map of triangles induced by a monotone map. -/
def map (f : Fin (m + 1) →o Fin (n + 1)) : Triangle.{u} m →o Triangle.{u} n where
  toFun t := ⟨⟨(f t.down.val.1, f t.down.val.2), f.monotone t.down.property⟩⟩
  monotone' _ _ h := ⟨f.monotone h.1, f.monotone h.2⟩

end Triangle

/-- The cosimplicial simplicial set of nerves of triangles. -/
def triangleNerve : SimplexCategory ⥤ SSet.{u} where
  obj n := nerve (Triangle.{u} n.len)
  map f := nerveMap (Triangle.map f.toOrderHom).monotone.functor
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A bisimplex of `Cpt_n` is a rectangle in the triangle. -/
def triangleRect {n : SimplexCategory} {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    (SSet.stdSimplex.obj pq.1.unop ⊗ SSet.stdSimplex.obj pq.2.unop : SSet.{u}) ⟶
      triangleNerve.obj n where
  app _ := TypeCat.ofHom fun z ↦ Monotone.functor (f := fun i ↦
    (⟨⟨(x.val.down.1.toOrderHom (z.1.down.toOrderHom i), x.val.down.2.toOrderHom
      (z.2.down.toOrderHom i)), x.property _ _⟩⟩ : Triangle.{u} n.len)) fun _ _ h ↦
    ⟨x.val.down.1.toOrderHom.monotone (z.1.down.toOrderHom.monotone h),
      x.val.down.2.toOrderHom.monotone (z.2.down.toOrderHom.monotone h)⟩
  naturality _ _ _ := rfl

lemma triangleRect_map {n : SimplexCategory} {pq pq' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (f : pq ⟶ pq') (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    triangleRect ((compactificationBisimplex.{u}.obj n).map f x) =
      (SSet.stdSimplex.map f.1.unop ⊗ₘ SSet.stdSimplex.map f.2.unop) ≫ triangleRect x := rfl

lemma triangleRect_map_app {n n' : SimplexCategory} (θ : n ⟶ n')
    {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    triangleRect ((compactificationBisimplex.{u}.map θ).app pq x) =
      triangleRect x ≫ triangleNerve.map θ := rfl

/-- The triangle as a subcomplex of the square. -/
def triangleInclusion (n : SimplexCategory) :
    triangleNerve.{u}.obj n ⟶ SSet.stdSimplex.obj n ⊗ SSet.stdSimplex.obj n where
  app _ := TypeCat.ofHom fun σ ↦
    (⟨SimplexCategory.mkHom ⟨fun i ↦ (σ.obj i).down.val.1, fun _ _ h ↦ (σ.monotone h).1⟩⟩,
      ⟨SimplexCategory.mkHom ⟨fun i ↦ (σ.obj i).down.val.2, fun _ _ h ↦ (σ.monotone h).2⟩⟩)
  naturality _ _ _ := rfl

lemma triangleRect_comp_inclusion {n : SimplexCategory}
    {pq : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (x : (compactificationBisimplex.{u}.obj n).obj pq) :
    triangleRect x ≫ triangleInclusion n =
      SSet.stdSimplex.map x.val.down.1 ⊗ₘ SSet.stdSimplex.map x.val.down.2 := rfl

lemma triangleNerve_map_comp_inclusion {n n' : SimplexCategory} (θ : n ⟶ n') :
    triangleNerve.{u}.map θ ≫ triangleInclusion n' =
      triangleInclusion n ≫ (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) := rfl

/-- The diagonal of the triangle. -/
def triangleDiagonal (n : SimplexCategory) :
    (SSet.stdSimplex.obj n : SSet.{u}) ⟶ triangleNerve.obj n where
  app _ := TypeCat.ofHom fun s ↦ Monotone.functor (f := fun i ↦
    (⟨⟨(s.down.toOrderHom i, s.down.toOrderHom i), le_rfl⟩⟩ : Triangle.{u} n.len)) fun _ _ h ↦
    ⟨s.down.toOrderHom.monotone h, s.down.toOrderHom.monotone h⟩
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma triangleDiagonal_comp_inclusion (n : SimplexCategory) :
    triangleDiagonal.{u} n ≫ triangleInclusion n = lift (𝟙 _) (𝟙 _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst]
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    apply SSet.stdSimplex.objEquiv.injective
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ ?_))
    rfl
  · rw [lift_snd]
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    apply SSet.stdSimplex.objEquiv.injective
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ ?_))
    rfl

@[reassoc]
lemma stdSimplex_map_comp_triangleDiagonal {n n' : SimplexCategory} (θ : n ⟶ n') :
    SSet.stdSimplex.map θ ≫ triangleDiagonal.{u} n' =
      triangleDiagonal n ≫ triangleNerve.map θ := rfl

/-- The triangle is the restricted diagonal of `Cpt_n`. -/
noncomputable def triangleNerveIso :
    compactificationBisimplex.{u} ⋙ restrictedDiagonalFunctor ≅ triangleNerve :=
  NatIso.ofComponents (fun n ↦ restrictedDiagonalCompactificationBisimplexIso n.len)
    fun {m n} θ ↦ by
      ext k φ : 4
      apply nerve.ext_of_isThin
      funext i
      change (compactificationBisimplex.{u}.obj k.unop ⟶ compactificationBisimplex.obj m) at φ
      let x : (compactificationBisimplex.{u}.obj k.unop).obj (op ⦋0⦌, op ⦋0⦌) :=
        ⟨⟨(SimplexCategory.const _ _ i, SimplexCategory.const _ _ i)⟩, fun _ _ ↦ le_rfl⟩
      let H {l : SimplexCategory} (χ : compactificationBisimplex.{u}.obj k.unop ⟶
          compactificationBisimplex.obj l) :=
        compactificationBisimplex.homEquiv k.unop.len l.len χ i
      have h₁ {l : SimplexCategory} (χ : compactificationBisimplex.{u}.obj k.unop ⟶
          compactificationBisimplex.obj l) :
          (H χ).val.1 = (χ.app _ x).val.down.1.toOrderHom 0 :=
        compactificationBisimplex.homEquiv_apply_fst (m := k.unop.len) (n := l.len) χ x 0
      have h₂ {l : SimplexCategory} (χ : compactificationBisimplex.{u}.obj k.unop ⟶
          compactificationBisimplex.obj l) :
          (H χ).val.2 = (χ.app _ x).val.down.2.toOrderHom 0 :=
        compactificationBisimplex.homEquiv_apply_snd (m := k.unop.len) (n := l.len) χ x 0
      refine (restrictedDiagonalCompactificationBisimplexIso_hom_app_obj n.len
        (φ ≫ compactificationBisimplex.map θ) i).trans (Eq.trans ?_ (congrArg
          (Triangle.map θ.toOrderHom)
          (restrictedDiagonalCompactificationBisimplexIso_hom_app_obj m.len φ i)).symm)
      refine ULift.ext (Subtype.ext (Prod.ext ?_ ?_))
      · exact (h₁ (φ ≫ compactificationBisimplex.map θ)).trans
          (congrArg θ.toOrderHom (h₁ φ)).symm
      · exact (h₂ (φ ≫ compactificationBisimplex.map θ)).trans
          (congrArg θ.toOrderHom (h₂ φ)).symm

variable {C : SSet.{u}} (R : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C))

/-- The bisimplicial set of grids in `C` all of whose squares belong to `R`. -/
noncomputable def squareBinerve : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u where
  obj pq := {φ : (SSet.stdSimplex.obj pq.1.unop ⊗ SSet.stdSimplex.obj pq.2.unop : SSet.{u}) ⟶ C //
    ∀ (a : ⦋1⦌ ⟶ pq.1.unop) (b : ⦋1⦌ ⟶ pq.2.unop),
      (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫ φ ∈ R}
  map f := TypeCat.ofHom fun φ ↦ ⟨
    (SSet.stdSimplex.map f.1.unop ⊗ₘ SSet.stdSimplex.map f.2.unop) ≫ φ.val,
    fun a b ↦ by
      have := φ.property (a ≫ f.1.unop) (b ≫ f.2.unop)
      rwa [Functor.map_comp, Functor.map_comp, ← tensorHom_comp_tensorHom_assoc] at this⟩
  map_id _ := by ext φ; simp
  map_comp _ _ := by ext φ; simp

/-- The simplicial set of square grids in `C` all of whose squares belong to `R`. -/
noncomputable def squareNerve : SSet.{u} := Functor.diag SimplexCategoryᵒᵖ ⋙ squareBinerve R

variable {R} in
/-- The inclusion of simplicial sets of square grids given by an inclusion of classes of squares. -/
noncomputable def squareNerveInclusion {R' : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)} (h : R ⊆ R') :
    squareNerve R ⟶ squareNerve R' where
  app _ := TypeCat.ofHom fun φ ↦ ⟨φ.val, fun a b ↦ h (φ.property a b)⟩
  naturality _ _ _ := rfl

instance mono_squareNerveInclusion {R' : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)} (h : R ⊆ R') :
    Mono (squareNerveInclusion h) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((squareNerveInclusion h).app n) :=
    (mono_iff_injective _).2 fun φ ψ e ↦ Subtype.ext
      (congrArg (fun χ : (squareNerve R').obj n ↦ χ.val) e : φ.val = ψ.val)
  exact NatTrans.mono_of_mono_app _

/-- The simplicial set of triangular grids in `C` all of whose squares belong to `R`. -/
noncomputable def upperNerve : SSet.{u} where
  obj n := {φ : triangleNerve.obj n.unop ⟶ C //
    ∀ x : (compactificationBisimplex.{u}.obj n.unop).obj (op ⦋1⦌, op ⦋1⦌), triangleRect x ≫ φ ∈ R}
  map θ := TypeCat.ofHom fun φ ↦ ⟨triangleNerve.map θ.unop ≫ φ.val,
    fun x ↦ φ.property ((compactificationBisimplex.{u}.map θ.unop).app _ x)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the condition on the squares, and regard the triangle as a restricted diagonal. -/
noncomputable def upperNerveToDiagrams :
    upperNerve R ⟶ (compactificationBisimplex ⋙ restrictedDiagonalFunctor).op ⋙ yoneda.obj C where
  app n := TypeCat.ofHom fun φ ↦ triangleNerveIso.hom.app n.unop ≫ φ.val
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    exact (triangleNerveIso.hom.naturality_assoc θ.unop φ.val).symm

/-- Restrict a triangular grid to the rectangles contained in the triangle. -/
noncomputable def upperNerveToRestrictedDiagonal :
    upperNerve R ⟶ restrictedDiagonal (squareBinerve R) where
  app n := TypeCat.ofHom fun φ ↦
    { app _ := TypeCat.ofHom fun x ↦ ⟨triangleRect x ≫ φ.val,
        fun a b ↦ φ.property ((compactificationBisimplex.{u}.obj n.unop).map (a.op ×ₘ b.op) x)⟩
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The simplex on the diagonal of a square grid. -/
noncomputable def diagonalSimplex {n : SimplexCategoryᵒᵖ}
    (φ : (SSet.stdSimplex.obj n.unop ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}) ⟶ C) : C.obj n :=
  SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ φ)

lemma diagonalSimplex_map {n n' : SimplexCategoryᵒᵖ} (θ : n ⟶ n')
    (φ : (SSet.stdSimplex.obj n.unop ⊗ SSet.stdSimplex.obj n.unop : SSet.{u}) ⟶ C) :
    diagonalSimplex ((SSet.stdSimplex.map θ.unop ⊗ₘ SSet.stdSimplex.map θ.unop) ≫ φ) =
      C.map θ (diagonalSimplex φ) := by
  rw [diagonalSimplex, diagonalSimplex, ← Quiver.Hom.op_unop θ, SSet.yonedaEquiv_naturality]
  congr 1

/-- Restrict every rectangle of a family to its diagonal. -/
noncomputable def restrictedDiagonalToDiagrams :
    restrictedDiagonal (squareBinerve R) ⟶
      compactificationBisimplex.diagonal.op ⋙ yoneda.obj C where
  app n := TypeCat.ofHom fun ψ ↦
    { app m := TypeCat.ofHom fun x ↦
        diagonalSimplex (ψ.app (m, m) (bisimplexHomEquiv _ m.unop x)).val
      naturality m m' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        change (bisimplex.{u}.obj m.unop ⟶ compactificationBisimplex.obj n.unop) at x
        change (compactificationBisimplex.{u}.obj n.unop ⟶ squareBinerve R) at ψ
        have h₁ : bisimplexHomEquiv _ m'.unop (bisimplex.map θ.unop ≫ x) =
            (compactificationBisimplex.{u}.obj n.unop).map (θ ×ₘ θ)
              (bisimplexHomEquiv _ m.unop x) := by
          rw [bisimplexHomEquiv_apply, bisimplexHomEquiv_apply, ← NatTrans.naturality_apply]
          exact congrArg (x.app (m', m')) (bisimplex.objEquiv.injective
            ((bisimplex.objEquiv_map_app θ.unop _).trans (Eq.trans (by simp)
              (bisimplex.objEquiv_map (θ ×ₘ θ) _).symm)))
        have h₂ := congrArg Subtype.val (ψ.naturality_apply (Y := (m', m')) (θ ×ₘ θ)
          (bisimplexHomEquiv _ m.unop x))
        refine (congrArg (fun z ↦ diagonalSimplex (ψ.app (m', m') z).val) h₁).trans
          ((congrArg diagonalSimplex h₂).trans ?_)
        exact diagonalSimplex_map θ _ }
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ψ ↦ NatTrans.ext (funext fun m ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    change (bisimplex.{u}.obj m.unop ⟶ compactificationBisimplex.obj n'.unop) at x
    change (compactificationBisimplex.{u}.obj n.unop ⟶ squareBinerve R) at ψ
    exact congrArg (fun z ↦ diagonalSimplex (ψ.app (m, m) z).val)
      (bisimplexHomEquiv_comp _ _ x (compactificationBisimplex.map θ.unop)).symm

/-- The comparison commutes with restriction to the diagonals. -/
private lemma comparison_comm :
    upperNerveToDiagrams R ≫ compactificationBisimplex.diagramRestriction C =
      upperNerveToRestrictedDiagonal R ≫ restrictedDiagonalToDiagrams R := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ NatTrans.ext
    (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
  change (bisimplex.{u}.obj m.unop ⟶ compactificationBisimplex.obj n.unop) at x
  let y := bisimplexHomEquiv _ m.unop x
  have h : (triangleNerveIso.hom.app n.unop).app m
      ((restrictedDiagonalMap (compactificationBisimplex.obj n.unop)).app m x) =
      SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ triangleRect y) := by
    apply nerve.ext_of_isThin
    funext i
    rw [restrictedDiagonalMap_app_apply]
    refine (restrictedDiagonalCompactificationBisimplexIso_hom_app_obj n.unop.len _ i).trans ?_
    let z : (compactificationBisimplex.{u}.obj m.unop).obj (op ⦋0⦌, op ⦋0⦌) :=
      ⟨⟨(SimplexCategory.const _ _ i, SimplexCategory.const _ _ i)⟩, fun _ _ ↦ le_rfl⟩
    have hz := x.naturality_apply (X := (m, m)) (Y := (op ⦋0⦌, op ⦋0⦌))
      ((SimplexCategory.const _ _ i).op ×ₘ (SimplexCategory.const _ _ i).op)
      (bisimplex.objEquiv.symm (𝟙 _, 𝟙 _))
    rw [← bisimplexHomEquiv_apply] at hz
    have hz' : (compactificationBisimplexToBisimplex.app m.unop ≫ x).app _ z =
        (compactificationBisimplex.{u}.obj n.unop).map ((SimplexCategory.const _ _ i).op ×ₘ
          (SimplexCategory.const _ _ i).op) y := by
      refine Eq.trans (congrArg (x.app _) (bisimplex.objEquiv.injective ?_)) hz
      rw [bisimplex.objEquiv_map, Equiv.apply_symm_apply, Category.comp_id]
      exact bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app z
    have h₁ := compactificationBisimplex.homEquiv_apply_fst (m := m.unop.len) (n := n.unop.len)
      (compactificationBisimplexToBisimplex.app m.unop ≫ x) z 0
    have h₂ := compactificationBisimplex.homEquiv_apply_snd (m := m.unop.len) (n := n.unop.len)
      (compactificationBisimplexToBisimplex.app m.unop ≫ x) z 0
    rw [hz'] at h₁ h₂
    exact ULift.ext (Subtype.ext (Prod.ext h₁ h₂))
  exact (congrArg (fun α ↦ α.app m x) (compactificationBisimplex.diagramRestriction_app_apply C
    ((upperNerveToDiagrams R).app n φ))).trans (congrArg (φ.val.app m) h)

private lemma restrictedDiagonalToDiagrams_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((restrictedDiagonalToDiagrams R).app n) := by
  intro ψ ψ' h
  change (compactificationBisimplex.{u}.obj n.unop ⟶ squareBinerve R) at ψ ψ'
  refine NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)))
  let f : pq ⟶ (k, k) := s.1.down.op ×ₘ s.2.down.op
  have key (χ : compactificationBisimplex.{u}.obj n.unop ⟶ squareBinerve R) :
      (χ.app pq z).val.app k s = ((restrictedDiagonalToDiagrams R).app n χ).app k
        ((bisimplexHomEquiv _ k.unop).symm ((compactificationBisimplex.obj n.unop).map f z)) := by
    have h₁ := congrArg Subtype.val (χ.naturality_apply f z)
    refine Eq.trans ?_ (congrArg (fun z ↦ diagonalSimplex (χ.app (k, k) z).val)
      ((bisimplexHomEquiv _ k.unop).apply_symm_apply _).symm)
    refine Eq.trans ?_ (congrArg diagonalSimplex h₁).symm
    exact congrArg ((χ.app pq z).val.app k) (Prod.ext (ULift.ext (Category.id_comp _).symm)
      (ULift.ext (Category.id_comp _).symm))
  rw [key, key, h]

/-- **Triangular grids are families of rectangles.** Restriction of the triangular grids in a
quasicategory to the rectangles contained in the triangle has the right lifting property with
respect to all monomorphisms. -/
theorem rlp_monomorphisms_upperNerveToRestrictedDiagonal [Quasicategory C] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (upperNerveToRestrictedDiagonal R) := by
  have sq : IsPullback (upperNerveToDiagrams R) (upperNerveToRestrictedDiagonal R)
      (compactificationBisimplex.diagramRestriction C) (restrictedDiagonalToDiagrams R) := by
    refine .of_forall_isPullback_app fun n ↦ (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
    · exact congrArg (fun α ↦ α.app n) (comparison_comm R)
    · intro φ φ' h
      have h' : triangleNerveIso.hom.app n.unop ≫ φ.val =
        triangleNerveIso.hom.app n.unop ≫ φ'.val := h.1
      exact Subtype.ext ((cancel_epi (triangleNerveIso.{u}.hom.app n.unop)).1 h')
    · intro φ ψ h
      change (restrictedDiagonal (compactificationBisimplex.obj n.unop) ⟶ C) at φ
      change (compactificationBisimplex.{u}.obj n.unop ⟶ squareBinerve R) at ψ
      -- Without conditions on the squares, a grid is determined by the diagonals of its rectangles.
      let φ' : (upperNerve (C := C) Set.univ).obj n := ⟨triangleNerveIso.inv.app n.unop ≫ φ,
        fun _ ↦ Set.mem_univ _⟩
      have hφ' : (upperNerveToDiagrams Set.univ).app n φ' = φ := by
        exact Iso.hom_inv_id_app_assoc triangleNerveIso n.unop φ
      let ψ' : (restrictedDiagonal (squareBinerve (C := C) Set.univ)).obj n :=
        ψ ≫ { app _ := TypeCat.ofHom fun χ ↦ ⟨χ.val, fun _ _ ↦ Set.mem_univ _⟩ }
      have h' : (upperNerveToRestrictedDiagonal Set.univ).app n φ' = ψ' := by
        apply restrictedDiagonalToDiagrams_app_injective
        refine (congrArg (fun α ↦ α.app n φ') (comparison_comm Set.univ)).symm.trans ?_
        refine Eq.trans ?_ h
        exact congrArg ((compactificationBisimplex.diagramRestriction C).app n) hφ'
      have hx (pq) (x : (compactificationBisimplex.{u}.obj n.unop).obj pq) :
          triangleRect x ≫ φ'.val = (ψ.app pq x).val :=
        congrArg (fun α : compactificationBisimplex.{u}.obj n.unop ⟶ squareBinerve Set.univ ↦
          (α.app pq x).val) h'
      refine ⟨⟨φ'.val, fun x ↦ ?_⟩, hφ', ?_⟩
      · rw [hx]
        simpa using (ψ.app _ x).property (𝟙 _) (𝟙 _)
      · exact NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          Subtype.ext (hx pq x))
  exact MorphismProperty.of_isPullback sq
    (compactificationBisimplex.rlp_monomorphisms_diagramRestriction C)

/-- Restriction of square grids to the triangle. -/
noncomputable def toUpperNerve : squareNerve R ⟶ upperNerve R where
  app n := TypeCat.ofHom fun φ ↦ ⟨triangleInclusion n.unop ≫ φ.val,
    fun x ↦ φ.property x.val.down.1 x.val.down.2⟩
  naturality _ _ _ := rfl

/-- The diagonal of a triangular grid. -/
noncomputable def upperNerveToBase : upperNerve R ⟶ C where
  app n := TypeCat.ofHom fun φ ↦ SSet.yonedaEquiv (triangleDiagonal n.unop ≫ φ.val)
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun φ ↦ ?_
    exact (SSet.yonedaEquiv_naturality θ.unop (triangleDiagonal n.unop ≫ φ.val)).symm

/-- The diagonal of a square grid. -/
noncomputable def squareNerveToBase : squareNerve R ⟶ C where
  app _ := TypeCat.ofHom fun φ ↦ diagonalSimplex φ.val
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun φ ↦ diagonalSimplex_map θ φ.val

@[reassoc (attr := simp)]
lemma toUpperNerve_upperNerveToBase :
    toUpperNerve R ≫ upperNerveToBase R = squareNerveToBase R := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
  exact congrArg SSet.yonedaEquiv (triangleDiagonal_comp_inclusion_assoc n.unop φ.val)

private lemma toUpperNerve_upperNerveToRestrictedDiagonal :
    toUpperNerve R ≫ upperNerveToRestrictedDiagonal R =
      (bisimplexOpCompYonedaObjIso (squareBinerve R)).inv ≫
        restrictedDiagonalMap (squareBinerve R) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun φ ↦ ?_)
  refine Eq.trans ?_ (restrictedDiagonalMap_app_apply _ _).symm
  refine NatTrans.ext (funext fun pq ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have h : bisimplex.objEquiv ((compactificationBisimplexToBisimplex.app n.unop).app pq x) =
    x.val.down := bisimplex.objEquiv_compactificationBisimplexToBisimplex_app_app x
  have e := bisimplexHomEquiv_symm_apply_app (squareBinerve R) n.unop φ pq
    ((compactificationBisimplexToBisimplex.app n.unop).app pq x)
  rw [h] at e
  exact ((congrArg (fun τ : bisimplex.{u}.obj n.unop ⟶ squareBinerve R ↦ τ.app pq
    ((compactificationBisimplexToBisimplex.app n.unop).app pq x))
      (bisimplexOpCompYonedaObjIso_inv_app_apply _ φ)).trans e).symm

/-- **Square grids and triangular grids have the same diagrams.** For every class `R` of squares in
a quasicategory `C`, restriction from the square grids to the triangular grids with squares in `R`
is a weak categorical equivalence. -/
theorem weakCategoricalEquivalences_toUpperNerve [Quasicategory C] :
    weakCategoricalEquivalences (toUpperNerve R) := by
  have h : weakCategoricalEquivalences (toUpperNerve R ≫ upperNerveToRestrictedDiagonal R) := by
    rw [toUpperNerve_upperNerveToRestrictedDiagonal]
    exact weakCategoricalEquivalences.comp_mem _ _ (weakCategoricalEquivalences.of_isIso
      ((bisimplexOpCompYonedaObjIso (squareBinerve R)).inv))
      ((weakCategoricalEquivalences_iff_isLocalization _).2
        (restrictedDiagonalMap_isLocalization_empty _))
  exact weakCategoricalEquivalences.of_postcomp _ _
    (weakCategoricalEquivalences.of_rlp_monomorphisms
      (rlp_monomorphisms_upperNerveToRestrictedDiagonal R)) h

end TauCeti
