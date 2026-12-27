/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramVertices
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Endpoints
import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare

/-!
# Families of spans

The twisted arrows of a prism `Δ[1] ⊗ X` are the product of the shape of a span with the
twisted arrows of `X`. A family of spans parametrized by the twisted arrows of `X`, with
admissible right legs and with every parameter edge acting by equivalences, therefore gives a map
`Δ[1] ⊗ X ⟶ corr C E`. Indeed for a chain `a ≤ b ≤ c ≤ d` in `Δ[1]` either `a = b` or `c = d`, so
two opposite sides of each coordinate rectangle are equivalences and the rectangle is Cartesian.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, §2.2.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {X Y C : SSet.{u}} {E : Set (C _⦋1⦌)}

/-- The object of a span over the source. -/
def source : (shape.{u}.obj ⦋1⦌) _⦋0⦌ := ComposableArrows.mk₀ (interval 0 0 le_rfl)

/-- The object of a span over the target. -/
def target : (shape.{u}.obj ⦋1⦌) _⦋0⦌ := ComposableArrows.mk₀ (interval 1 1 le_rfl)

/-- The inclusion of the two feet of a span. -/
noncomputable def feet : (∂Δ[1] : SSet.{u}) ⟶ shape.obj ⦋1⦌ := boundary.descOne source target

instance : Mono feet.{u} := by
  have h : feet.{u} ≫ lower ⦋1⦌ = ∂Δ[1].ι := by
    refine boundary.hom_ext fun i ↦ ?_
    rw [feet, boundary.ι_descOne_assoc, boundary.ι_ι]
    fin_cases i
    · exact (const_comp _ _).trans stdSimplex.δ_zero_eq_const.symm
    · exact (const_comp _ _).trans stdSimplex.δ_one_eq_const.symm
  exact mono_of_mono_fac h

/-- The anima of spans from `x` to `y` with admissible right leg: diagrams `x ⟵ w ⟶ y`, with
equivalences of spans which are the identity on `x` and `y` as edges. -/
noncomputable abbrev spanAnima (E : Set (C _⦋1⦌)) (x y : C _⦋0⦌) : SSet.{u} :=
  diagramAnima feet (boundary.descOne x y) (fun s ↦ yonedaEquiv (right ≫ s) ∈ E)

/-- The twisted arrows of a prism are a product of a span with the twisted arrows of the base. -/
def prism (X : SSet.{u}) : twistedArrow.obj (Δ[1] ⊗ X) ≅ shape.obj ⦋1⦌ ⊗ twistedArrow.obj X :=
  whiskerRightIso (twistedArrowIso.app ⦋1⦌) (twistedArrow.obj X)

lemma prism_naturality (f : Y ⟶ X) :
    twistedArrow.map (Δ[1] ◁ f) ≫ (prism X).hom =
      (prism Y).hom ≫ shape.obj ⦋1⦌ ◁ twistedArrow.map f := rfl

lemma prism_hom_app {m : SimplexCategory} (t : Double.ord m ⟶ ⦋1⦌)
    (x : X.obj (op (Double.ord m))) :
    (prism X).hom.app (op m) (stdSimplex.objEquiv.symm t, x) = (Double.chain t, x) := rfl

/-- Two edges of the interval poset agree if their endpoints do. -/
private lemma edge_ext_shape {n : SimplexCategory} {a b : (shape.{u}.obj n) _⦋1⦌}
    (h₀ : a.obj (0 : Fin 2) = b.obj (0 : Fin 2)) (h₁ : a.obj (1 : Fin 2) = b.obj (1 : Fin 2)) :
    a = b := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  fin_cases i
  · exact h₀
  · exact h₁

/-- A pair of nested intervals, given by its four endpoints. -/
private def nested {n : SimplexCategory} (a b c d : Fin (n.len + 1)) (h : a ≤ b) (h' : b ≤ c)
    (h'' : c ≤ d) : Double.ord ⦋1⦌ ⟶ n :=
  SimplexCategory.mkHom (n := 3)
    { toFun := ![a, b, c, d]
      monotone' := by
        rw [Fin.monotone_iff_le_succ]
        intro i
        fin_cases i
        · exact h
        · exact h'
        · exact h'' }

private lemma diagram_edge (g : twistedArrow.obj X ⟶ C) {n : SimplexCategory}
    (x : X.obj (op n)) (e : Δ[1] ⟶ shape.obj n) (f : Double.ord ⦋1⦌ ⟶ n)
    (h : yonedaEquiv e = Double.chain f) :
    yonedaEquiv (e ≫ diagram g x) = g.app (op ⦋1⦌) (X.map f.op x) := by
  rw [← diagram_chain, ← h]
  rfl

variable {s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj X ⟶ C}

/-- The value of a family on a pair of nested intervals. -/
private lemma family_app (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj X ⟶ C) {n : SimplexCategory}
    (t : n ⟶ ⦋1⦌) (x : X.obj (op n)) (f : Double.ord ⦋1⦌ ⟶ n) :
    ((prism X).hom ≫ s).app (op ⦋1⦌) ((Δ[1] ⊗ X).map f.op (stdSimplex.objEquiv.symm t, x)) =
      s.app (op ⦋1⦌) (Double.chain (f ≫ t), X.map f.op x) := rfl

/-- The parameter edges act by equivalences. -/
def IsInvertible (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj X ⟶ C) : Prop :=
  ∀ (p : (shape.obj ⦋1⦌) _⦋0⦌) (k : (twistedArrow.obj X) _⦋1⦌),
    (Edge.mk' (s.app _ ((const p).app _ k, k))).IsEquivalence

private lemma chain_eq_const (f : Double.ord ⦋1⦌ ⟶ ⦋1⦌) {K : SSet.{u}} (k : K _⦋1⦌)
    (h : f.toOrderHom (0 : Fin 4) = f.toOrderHom (1 : Fin 4))
    (h' : f.toOrderHom (2 : Fin 4) = f.toOrderHom (3 : Fin 4)) :
    ∃ p : (shape.{u}.obj ⦋1⦌) _⦋0⦌, Double.chain f = (const p).app _ k := by
  refine ⟨ComposableArrows.mk₀ ((Double.chain f).obj (0 : Fin 2)), edge_ext_shape rfl ?_⟩
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext h.symm h'

private lemma isEquivalence_of_const (hs : IsInvertible s) (f : Double.ord ⦋1⦌ ⟶ ⦋1⦌)
    (k : (twistedArrow.obj X) _⦋1⦌)
    (h : f.toOrderHom (0 : Fin 4) = f.toOrderHom (1 : Fin 4))
    (h' : f.toOrderHom (2 : Fin 4) = f.toOrderHom (3 : Fin 4)) :
    (Edge.mk' (s.app (op ⦋1⦌) (Double.chain f, k))).IsEquivalence := by
  obtain ⟨p, hp⟩ := chain_eq_const f k h h'
  rw [hp]
  exact hs p k

private lemma right_app (s : shape.obj ⦋1⦌ ⊗ twistedArrow.obj X ⟶ C)
    (k : (twistedArrow.obj X) _⦋0⦌) :
    yonedaEquiv (right ≫ lift (𝟙 _) (const k) ≫ s) =
      s.app (op ⦋1⦌) (yonedaEquiv right, (twistedArrow.obj X).σ 0 k) := by
  refine congrArg (fun z ↦ s.app (op ⦋1⦌) (yonedaEquiv right, z)) ?_
  change (twistedArrow.obj X).map _ k = (twistedArrow.obj X).map _ k
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ (twistedArrow.obj X).map f.op k) (Subsingleton.elim _ _)

/-- An invertible family sends the right leg over any parameter edge to an admissible edge. -/
private lemma right_mem [Quasicategory C] (hE : IsGeometricSetup C E) (hs : IsInvertible s)
    (h : ∀ k : (twistedArrow.obj X) _⦋0⦌,
      yonedaEquiv (right ≫ lift (𝟙 _) (const k) ≫ s) ∈ E)
    (k : (twistedArrow.obj X) _⦋1⦌) : s.app (op ⦋1⦌) (yonedaEquiv right, k) ∈ E := by
  let K := shape.obj ⦋1⦌ ⊗ twistedArrow.obj X
  let w : K _⦋2⦌ := ((shape.obj ⦋1⦌).σ 1 (yonedaEquiv right), (twistedArrow.obj X).σ 0 k)
  have h₁ : K.δ 1 w = (yonedaEquiv right, k) := by
    refine Prod.ext ?_ ?_
    · exact δ_comp_σ_self_apply (S := shape.obj ⦋1⦌) (1 : Fin 2) _
    · exact δ_comp_σ_succ_apply (S := twistedArrow.obj X) (0 : Fin 2) _
  have h₂ : K.δ 2 w = (yonedaEquiv right,
      (twistedArrow.obj X).σ 0 ((twistedArrow.obj X).δ 1 k)) := by
    refine Prod.ext ?_ ?_
    · exact δ_comp_σ_succ_apply (S := shape.obj ⦋1⦌) (1 : Fin 2) _
    · exact δ_comp_σ_of_gt_apply (S := twistedArrow.obj X) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _
  have h₀ : K.δ 0 w = ((const target).app _ k, k) := by
    refine Prod.ext (edge_ext_shape rfl rfl) ?_
    exact δ_comp_σ_self_apply (S := twistedArrow.obj X) (0 : Fin 2) _
  have hn (i : Fin 3) : C.δ i (s.app (op ⦋2⦌) w) = s.app (op ⦋1⦌) (K.δ i w) :=
    (SSet.δ_naturality_apply s i w).symm
  rw [← h₁, ← hn]
  apply hE.mem_of_δ_two_of_δ_zero
  · rw [hn, h₂, ← right_app]
    exact h _
  · rw [hn, h₀]
    exact hE.mem_of_isEquivalence _ (hs target k)

/-- **Families of spans give maps to correspondences.** Only the right legs of the individual
spans need to be admissible. -/
theorem isAdmissible_of_isInvertible [Quasicategory C] (hE : IsGeometricSetup C E)
    (hs : IsInvertible s)
    (h : ∀ k : (twistedArrow.obj X) _⦋0⦌,
      yonedaEquiv (right ≫ lift (𝟙 _) (const k) ≫ s) ∈ E) :
    IsAdmissible E ((prism X).hom ≫ s) := by
  rw [isAdmissible_iff]
  constructor
  · rintro ⟨t, x⟩
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    rw [diagram_edge _ _ _ (nested (n := ⦋2⦌) 0 1 2 2 (by decide) (by decide) le_rfl)
      (edge_ext_shape rfl rfl), family_app]
    by_cases e : t.toOrderHom 0 = t.toOrderHom 1
    · exact hE.mem_of_isEquivalence _ (isEquivalence_of_const hs _ _ e rfl)
    · have h₀₁ : t.toOrderHom 0 ≤ t.toOrderHom 1 := t.toOrderHom.monotone (by decide)
      have h₁₂ : t.toOrderHom 1 ≤ t.toOrderHom 2 := t.toOrderHom.monotone (by decide)
      obtain ⟨t₀, t₁, t₂⟩ := (by decide : ∀ a b c : Fin 2, a ≤ b → b ≤ c → a ≠ b →
        a = 0 ∧ b = 1 ∧ c = 1) _ _ _ h₀₁ h₁₂ e
      have ht : Double.chain.{u} (nested (n := ⦋2⦌) 0 1 2 2 (by decide) (by decide) le_rfl ≫ t) =
          yonedaEquiv right := by
        apply edge_ext_shape <;> apply ULift.ext <;> apply OrderDual.ofDual.injective <;>
          apply NonemptyInterval.toProd_injective
        · exact Prod.ext t₀ t₂
        · exact Prod.ext t₁ t₂
      rw [ht]
      exact right_mem hE hs h _
  · rintro ⟨t, x⟩
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    have ht : t.toOrderHom 0 = t.toOrderHom 1 ∨ t.toOrderHom 2 = t.toOrderHom 3 := by
      have h₀ : t.toOrderHom 0 ≤ t.toOrderHom 1 := t.toOrderHom.monotone (by decide)
      have h₁ : t.toOrderHom 1 ≤ t.toOrderHom 2 := t.toOrderHom.monotone (by decide)
      have h₂ : t.toOrderHom 2 ≤ t.toOrderHom 3 := t.toOrderHom.monotone (by decide)
      exact (by decide : ∀ a b c d : Fin 2, a ≤ b → b ≤ c → c ≤ d → a = b ∨ c = d) _ _ _ _ h₀ h₁ h₂
    rcases ht with e | e
    · have H (b : Fin 2) : (square.edgeFst (rect
          (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.mkOfLe 2 3 (by decide))
          (by decide) ≫ diagram ((prism X).hom ≫ s) (stdSimplex.objEquiv.symm t, x))
            b).IsEquivalence := by
        have hb : (2 : Fin 4) ≤ ![3, 2] b := by revert b; decide
        have h := isEquivalence_of_const hs
          (nested (n := ⦋3⦌) 0 1 (![3, 2] b) (![3, 2] b) (by decide)
            ((by decide : (1 : Fin 4) ≤ 2).trans hb) le_rfl ≫ t)
          (X.map (nested (n := ⦋3⦌) 0 1 (![3, 2] b) (![3, 2] b) (by decide)
            ((by decide : (1 : Fin 4) ≤ 2).trans hb) le_rfl).op x) e rfl
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr h
        rw [square.edgeFst_edge, ← Category.assoc]
        refine (diagram_edge _ _ _ (nested (n := ⦋3⦌) 0 1 (![3, 2] b) (![3, 2] b) (by decide)
          ((by decide : (1 : Fin 4) ≤ 2).trans hb) le_rfl) ?_).trans (family_app s t x _)
        fin_cases b <;> exact edge_ext_shape rfl rfl
      exact (square.isPullbackSquare_iff_isEquivalence_edgeFst (H 1)).mpr (H 0)
    · have H (a : Fin 2) : (square.edgeSnd (rect
          (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.mkOfLe 2 3 (by decide))
          (by decide) ≫ diagram ((prism X).hom ≫ s) (stdSimplex.objEquiv.symm t, x))
            a).IsEquivalence := by
        have ha : ![0, 1] a ≤ (2 : Fin 4) := by revert a; decide
        have h := isEquivalence_of_const hs
          (nested (n := ⦋3⦌) (![0, 1] a) (![0, 1] a) 2 3 le_rfl ha (by decide) ≫ t)
          (X.map (nested (n := ⦋3⦌) (![0, 1] a) (![0, 1] a) 2 3 le_rfl ha (by decide)).op x) rfl e
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr h
        rw [square.edgeSnd_edge, ← Category.assoc]
        refine (diagram_edge _ _ _ (nested (n := ⦋3⦌) (![0, 1] a) (![0, 1] a) 2 3 le_rfl ha
          (by decide)) ?_).trans (family_app s t x _)
        fin_cases a <;> exact edge_ext_shape rfl rfl
      have F (a : Fin 2) := (Edge.isEquivalence_iff_of_edge_eq
        (square.edgeFst_flip_edge (rect
          (SimplexCategory.mkOfLe 0 1 (by decide)) (SimplexCategory.mkOfLe 2 3 (by decide))
          (by decide) ≫ diagram ((prism X).hom ≫ s) (stdSimplex.objEquiv.symm t, x)) a)).mpr (H a)
      exact (square.isPullbackSquare_flip_iff _).mp
        ((square.isPullbackSquare_iff_isEquivalence_edgeFst (F 1)).mpr (F 0))

/-- The right legs of the spans in the family of a map to correspondences are admissible. -/
lemma right_mem_of_isAdmissible (h : IsAdmissible E ((prism X).hom ≫ s))
    (k : (twistedArrow.obj X) _⦋0⦌) : yonedaEquiv (right ≫ lift (𝟙 _) (const k) ≫ s) ∈ E := by
  let k' : X _⦋1⦌ := k
  have H := ((isAdmissible_iff _).mp h).1
    (stdSimplex.objEquiv.symm (SimplexCategory.σ 1), X.σ 0 k')
  rw [diagram_edge _ _ _ (nested (n := ⦋2⦌) 0 1 2 2 (by decide) (by decide) le_rfl)
    (edge_ext_shape rfl rfl), family_app] at H
  rw [right_app]
  convert H using 2
  refine Prod.ext (edge_ext_shape rfl rfl) ?_
  let f := nested (n := ⦋2⦌) 0 1 2 2 (by decide) (by decide) le_rfl
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (X.map_comp (SimplexCategory.σ (0 : Fin 2)).op f.op) k')
  refine congrArg (fun f : Double.ord ⦋1⦌ ⟶ ⦋1⦌ ↦ X.map f.op k')
    (a₁ := Double.map (SimplexCategory.σ (0 : Fin 1))) ?_
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change Fin 4 at i
  fin_cases i <;> rfl

end SSet.corr
