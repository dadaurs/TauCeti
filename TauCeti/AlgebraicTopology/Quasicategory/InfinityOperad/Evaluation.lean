/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Algebras
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Prod

/-!
# Evaluation of commutative algebra objects

A commutative algebra object of `q : C^⊗ ⟶ N(Fin_*)` is a section of `q`. We define its evaluation
at a finite pointed set as a functor on the quasicategory of commutative algebra objects, and we
describe the functors from the nerve of a category `I` to this quasicategory: they are the functors
`N(Fin_* × I) ⟶ C^⊗` over `N(Fin_*)` whose restrictions to the objects of `I` are commutative
algebra objects.

## Main definitions

* `SSet.InfinityOperad.commAlgebras.eval q n`: evaluation at `⟨n⟩`.

## Main results

* `CategoryTheory.nerve.prodIso_inv_app`: the inverse of the isomorphism between the nerve of a
  product and the product of the nerves.
* `SSet.InfinityOperad.commAlgebras.exists_family`: families of commutative algebra objects.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TauCeti Opposite Simplicial

universe u

namespace CategoryTheory.nerve

/-- The inverse of the comparison isomorphism takes the components of a simplex of `nerve (C × D)`
to the simplex. -/
lemma prodIso_inv_app (C D : Type u) [Category.{u} C] [Category.{u} D] {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (C × D)).obj n) :
    (prodIso C D).inv.app n ((nerveMap (CategoryTheory.Prod.fst C D)).app n σ,
      (nerveMap (CategoryTheory.Prod.snd C D)).app n σ) = σ := by
  have h : ((nerveMap (CategoryTheory.Prod.fst C D)).app n σ,
      (nerveMap (CategoryTheory.Prod.snd C D)).app n σ) = (prodIso C D).hom.app n σ :=
    Prod.ext (ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_fst C D) n) σ).symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso_hom_snd C D) n) σ).symm
  rw [h]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (prodIso C D).hom_inv_id n) σ

end CategoryTheory.nerve

namespace SSet.InfinityOperad.commAlgebras

variable {Y : SSet.{u}} (q : Y ⟶ nerve FinPointed.{u})

private lemma const_app_vertex {W Y : SSet.{u}} (y : Y _⦋0⦌) (z : W _⦋0⦌) :
    (const y : W ⟶ Y).app (op ⦋0⦌) z = y := by
  simp [const, SimplexCategory.const_eq_id]

/-- Evaluation of commutative algebra objects at a finite pointed set. -/
noncomputable def eval (n : FinPointed.{u}) : (commAlgebras q : SSet) ⟶ Y :=
  lift (const (nerveEquiv.symm n)) (𝟙 _) ≫ (ihomOver.homEquiv (commAlgebras q).ι).val

variable {q}

/-- The value of the evaluation on a commutative algebra object. -/
lemma eval_app (n : FinPointed.{u}) (R : (commAlgebras q : SSet) _⦋0⦌) :
    (eval q n).app (op ⦋0⦌) R =
      (ihomOver.obj₀Equiv R.val).val.app (op ⦋0⦌) (nerveEquiv.symm n) := by
  refine Eq.trans ?_ (congrArg (fun k : nerve FinPointed.{u} ⟶ Y ↦
    k.app (op ⦋0⦌) (nerveEquiv.symm n)) (ihomOver.obj₀Equiv_app_coe (commAlgebras q).ι R)).symm
  exact congrArg ((ihomOver.homEquiv (commAlgebras q).ι).val.app (op ⦋0⦌))
    (Prod.ext (const_app_vertex (W := (commAlgebras q : SSet)) (Y := nerve FinPointed.{u})
      (nerveEquiv.symm n) R)
        (const_app_vertex (W := nerve FinPointed.{u}) R (nerveEquiv.symm n)).symm)

/-- The evaluation at `⟨1⟩` is the underlying object. -/
lemma eval_one : eval q (.mk 1) = forget q ≫ (fiber q _).ι :=
  (forget_ι q).symm

private lemma prodIso_inv_app_eq {C D : Type u} [Category.{u} C] [Category.{u} D] {n : ℕ}
    (x : (nerve C ⊗ nerve D) _⦋n⦌) (σ : (nerve (C × D)) _⦋n⦌)
    (h₁ : (nerveMap (CategoryTheory.Prod.fst C D)).app (op ⦋n⦌) σ = x.1)
    (h₂ : (nerveMap (CategoryTheory.Prod.snd C D)).app (op ⦋n⦌) σ = x.2) :
    (nerve.prodIso C D).inv.app (op ⦋n⦌) x = σ := by
  obtain ⟨a, b⟩ := x
  obtain rfl := h₁
  obtain rfl := h₂
  exact nerve.prodIso_inv_app C D σ

private lemma const_app_one {C D : Type u} [Category.{u} C] [Category.{u} D] (c : C)
    {z : (nerve D) _⦋1⦌} :
    (const (nerveEquiv.symm c) : nerve D ⟶ nerve C).app (op ⦋1⦌) z =
      ComposableArrows.mk₁ (𝟙 c) := by
  have h := congrArg Edge.edge (nerve.edgeMk_id c)
  exact h.symm

private lemma const_app_zero {C D : Type u} [Category.{u} C] [Category.{u} D] (c : C)
    {z : (nerve D) _⦋0⦌} :
    (const (nerveEquiv.symm c) : nerve D ⟶ nerve C).app (op ⦋0⦌) z = nerveEquiv.symm c :=
  const_app_vertex _ _

private lemma map_edge_congr {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) {φ ψ : X ⟶ Y}
    (h : φ = ψ) : (e.map φ).edge = ψ.app (op ⦋1⦌) e.edge := by
  subst h
  rfl

private lemma app_congr {X : SSet.{u}} (x : X _⦋0⦌) {φ ψ : X ⟶ Y} (h : φ = ψ) :
    φ.app (op ⦋0⦌) x = ψ.app (op ⦋0⦌) x := by
  rw [h]

private lemma isCoCartesian_of_edge_eq {x y x' y' : Y _⦋0⦌} {e : Edge x y} {e' : Edge x' y'}
    (h : e.edge = e'.edge) (he : e.IsCoCartesian q) : e'.IsCoCartesian q := by
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  exact he

section

variable {I : Type u} [SmallCategory I] (s : nerve (FinPointed.{u} × I) ⟶ Y)

private lemma restrict_app_one (i : I) {m n : FinPointed.{u}} (β : m ⟶ n) :
    (lift (𝟙 (nerve FinPointed.{u})) (const (nerveEquiv.symm i)) ≫ (nerve.prodIso _ _).inv ≫
      s).app (op ⦋1⦌) (nerve.edgeMk β).edge =
        ((nerve.edgeMk (x := (m, i)) (y := (n, i)) (β, 𝟙 i)).map s).edge :=
  congrArg (s.app (op ⦋1⦌)) (prodIso_inv_app_eq _ _
    (nerveMap_app_mk₁ (CategoryTheory.Prod.fst FinPointed.{u} I) (x := (m, i)) (y := (n, i))
      (β, 𝟙 i))
    ((nerveMap_app_mk₁ (CategoryTheory.Prod.snd FinPointed.{u} I) (x := (m, i)) (y := (n, i))
      (β, 𝟙 i)).trans (const_app_one i).symm))

private lemma restrict_app_zero (i : I) (n : FinPointed.{u}) :
    (lift (𝟙 (nerve FinPointed.{u})) (const (nerveEquiv.symm i)) ≫ (nerve.prodIso _ _).inv ≫
      s).app (op ⦋0⦌) (nerveEquiv.symm n) = s.app (op ⦋0⦌) (nerveEquiv.symm (n, i)) :=
  congrArg (s.app (op ⦋0⦌)) (prodIso_inv_app_eq _ (nerveEquiv.symm (n, i))
    (nerveMap_app_nerveEquiv_symm (CategoryTheory.Prod.fst FinPointed.{u} I) (n, i))
    ((nerveMap_app_nerveEquiv_symm (CategoryTheory.Prod.snd FinPointed.{u} I) (n, i)).trans
      (const_app_zero i).symm))

private lemma eval_app_one (n : FinPointed.{u}) {i j : I} (f : i ⟶ j) :
    (lift (const (nerveEquiv.symm n)) (𝟙 (nerve I)) ≫ (nerve.prodIso _ _).inv ≫
      s).app (op ⦋1⦌) (nerve.edgeMk f).edge =
        ((nerve.edgeMk (x := (n, i)) (y := (n, j)) (𝟙 n, f)).map s).edge :=
  congrArg (s.app (op ⦋1⦌)) (prodIso_inv_app_eq _ _
    ((nerveMap_app_mk₁ (CategoryTheory.Prod.fst FinPointed.{u} I) (x := (n, i)) (y := (n, j))
      (𝟙 n, f)).trans (const_app_one n).symm)
    (nerveMap_app_mk₁ (CategoryTheory.Prod.snd FinPointed.{u} I) (x := (n, i)) (y := (n, j))
      (𝟙 n, f)))

variable {s}

private lemma section_edge {F : nerve I ⟶ ihomOver q (𝟙 (nerve FinPointed.{u}))}
    (hF : (ihomOver.homEquiv F).val = (nerve.prodIso _ _).inv ≫ s) (i : I)
    {m n : FinPointed.{u}} (β : m ⟶ n) :
    ((nerve.edgeMk β).map (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i))).val).edge =
      ((nerve.edgeMk (x := (m, i)) (y := (n, i)) (β, 𝟙 i)).map s).edge := by
  have h : (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i))).val =
      lift (𝟙 _) (const (nerveEquiv.symm i)) ≫ (nerve.prodIso _ _).inv ≫ s :=
    (ihomOver.obj₀Equiv_app_coe F _).trans
      (congrArg (lift (𝟙 _) (const (Y := nerve I) (nerveEquiv.symm i)) ≫ ·) hF)
  exact (map_edge_congr (nerve.edgeMk β) h).trans (restrict_app_one s i β)

private lemma exists_lift (hs : s ≫ q = nerveMap (CategoryTheory.Prod.fst _ _))
    (hs' : ∀ (i : I) ⦃m n : FinPointed.{u}⦄ (β : m ⟶ n), β.IsInert →
      ((nerve.edgeMk (x := (m, i)) (y := (n, i)) (β, 𝟙 i)).map s).IsCoCartesian q) :
    ∃ F : nerve I ⟶ commAlgebras q,
      (ihomOver.homEquiv (F ≫ (commAlgebras q).ι)).val = (nerve.prodIso _ _).inv ≫ s := by
  let g : {g : nerve FinPointed.{u} ⊗ nerve I ⟶ Y // g ≫ q = fst _ _ ≫ 𝟙 _} :=
    ⟨(nerve.prodIso _ _).inv ≫ s, by
      rw [Category.assoc, hs, Category.comp_id, Iso.inv_comp_eq, nerve.prodIso_hom_fst]⟩
  obtain ⟨F, hF⟩ := (ihomOver.homEquiv (p := q) (f := 𝟙 _)).surjective g
  have hF' : (ihomOver.homEquiv F).val = (nerve.prodIso _ _).inv ≫ s := congrArg Subtype.val hF
  have h : Subcomplex.range F ≤ commAlgebras q := by
    rw [commAlgebras_eq_fullEnhancedSubcategory]
    refine (range_le_fullEnhancedSubcategory_iff _ F).2 fun i x y ε hε ↦ ?_
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective i
    obtain ⟨m, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨β, rfl⟩ := nerve.edgeMk_surjective ε
    exact isCoCartesian_of_edge_eq (section_edge hF' i β).symm
      (hs' i β ((FinPointed.inert_iff β).1 hε))
  exact ⟨Subcomplex.lift F h, by rw [Subcomplex.lift_ι, hF']⟩

end

/-- Evaluation of a family of commutative algebra objects. -/
lemma comp_eval {Z : SSet.{u}} (F : Z ⟶ commAlgebras q) (n : FinPointed.{u}) :
    F ≫ eval q n = lift (const (nerveEquiv.symm n)) (𝟙 Z) ≫
      (ihomOver.homEquiv (F ≫ (commAlgebras q).ι)).val := by
  rw [ihomOver.homEquiv_comp_coe, lift_whiskerLeft_assoc, eval, comp_lift_assoc]
  rfl

/-- **Families of commutative algebra objects.** Let `s : N(Fin_* × I) ⟶ C^⊗` be a functor over
`N(Fin_*)` such that `s (β, 𝟙 i)` is coCartesian if `β` is inert. Then `s` defines a functor `F`
from the nerve of `I` to the commutative algebra objects. The algebra `F i` is given by the
restriction of `s` to `i`, and `F f` is given at `⟨n⟩` by `s (𝟙, f)`. -/
theorem exists_family {I : Type u} [SmallCategory I] (s : nerve (FinPointed.{u} × I) ⟶ Y)
    (hs : s ≫ q = nerveMap (CategoryTheory.Prod.fst _ _))
    (hs' : ∀ (i : I) ⦃m n : FinPointed.{u}⦄ (β : m ⟶ n), β.IsInert →
      ((nerve.edgeMk (x := (m, i)) (y := (n, i)) (β, 𝟙 i)).map s).IsCoCartesian q) :
    ∃ F : nerve I ⟶ commAlgebras q,
      (∀ (i : I) (n : FinPointed.{u}),
        (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i)).val).val.app (op ⦋0⦌)
          (nerveEquiv.symm n) = s.app (op ⦋0⦌) (nerveEquiv.symm (n, i))) ∧
      (∀ (i : I) ⦃m n : FinPointed.{u}⦄ (β : m ⟶ n), ((nerve.edgeMk β).map
        (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i)).val).val).edge =
          ((nerve.edgeMk (x := (m, i)) (y := (n, i)) (β, 𝟙 i)).map s).edge) ∧
      ∀ ⦃i j : I⦄ (f : i ⟶ j) (n : FinPointed.{u}),
        (((nerve.edgeMk f).map F).map (eval q n)).edge =
          ((nerve.edgeMk (x := (n, i)) (y := (n, j)) (𝟙 n, f)).map s).edge := by
  obtain ⟨F, hF⟩ := exists_lift hs hs'
  have h₀ (i : I) : (ihomOver.obj₀Equiv (F.app (op ⦋0⦌) (nerveEquiv.symm i)).val).val =
      lift (𝟙 _) (const (nerveEquiv.symm i)) ≫ (nerve.prodIso _ _).inv ≫ s :=
    (ihomOver.obj₀Equiv_app_coe (F ≫ (commAlgebras q).ι) _).trans
      (congrArg (lift (𝟙 _) (const (Y := nerve I) (nerveEquiv.symm i)) ≫ ·) hF)
  refine ⟨F, fun i n ↦ ?_, fun i m n β ↦ ?_, fun i j f n ↦ ?_⟩
  · exact (app_congr _ (h₀ i)).trans (restrict_app_zero s i n)
  · exact (map_edge_congr (nerve.edgeMk β) (h₀ i)).trans (restrict_app_one s i β)
  · refine Eq.trans ?_ (eval_app_one s n f)
    refine map_edge_congr (nerve.edgeMk f) (φ := F ≫ eval q n) ?_
    rw [comp_eval, hF]

end SSet.InfinityOperad.commAlgebras

end
