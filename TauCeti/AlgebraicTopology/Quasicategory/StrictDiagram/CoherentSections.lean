/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.StrictDiagram.CoherentValue
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex

/-!
# Sections of coherent points over undercategories

Let `E : I ⥤ L` be a functor of ordinary categories, let `s : N(I) ⟶ N(C)` be a homotopy coherent
diagram, and let `M` be a simplicial copresheaf on `C` with values in quasicategories. For an
object `l` of `L` and a simplicial set `K`, we consider the sections over `s` of the coherent points
of `X ↦ Fun(K, M X)^≃` on the undercategory of `l`. These are the maps from `K` to a simplicial set
which depends strictly functorially on `l`.

If `E` is fully faithful, then sections over the undercategory of `E i` are determined by their
values at `i`, up to a contractible choice, since the identity of `E i` is an initial object.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.CoherentSections M E s K l`, with the maps `.restrict` and
  `.map`.
* `CategoryTheory.SimplicialCopresheaf.CoherentSections.eval`: the value at a morphism `l ⟶ E i`.
* `CategoryTheory.SimplicialCopresheaf.CoherentSections.glue`: the section given by a compatible
  family of sections for the simplices of `K`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.CoherentSections.exists_extension`: the extension property of
  sections over the undercategory of `E i`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.2.4.4.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Simplicial Opposite SSet SimplicialNerve HomotopicalAlgebra modelCategoryQuillen

universe v u

namespace CategoryTheory

section

variable {I : Type*} [Category* I] {L : Type*} [Category* L] {E : I ⥤ L} {l l' l'' : L}

private lemma StructuredArrow.map_id_eq (l : L) : StructuredArrow.map (T := E) (𝟙 l) = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun f ↦ by simp) fun f g h ↦ by ext; simp

private lemma StructuredArrow.map_comp_eq (f : l ⟶ l') (g : l' ⟶ l'') :
    StructuredArrow.map (T := E) (f ≫ g) = StructuredArrow.map g ⋙ StructuredArrow.map f :=
  CategoryTheory.Functor.ext (fun f ↦ by simp) fun f g h ↦ by ext; simp

end

namespace SimplicialCopresheaf

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (M : SimplicialCopresheaf C)
  [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] {I : Type (max u v)} [SmallCategory I]
  {L : Type u} [Category.{v} L] (E : I ⥤ L) (s : nerve I ⟶ SimplicialNerve C)

/-- The object of the diagram `s` at `i`. -/
@[expose]
def diagramObj (i : I) : C :=
  EnrichedFunctor.obj (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C
    from s.app (op ⦋0⦌) (nerveEquiv.symm i)) ⟨⟨0⟩⟩

/-- The sections over `s` of the coherent points of `X ↦ Fun(K, M X)^≃` on the undercategory of
`l`. -/
@[ext]
structure CoherentSections (K : SSet.{v}) (l : L) where
  /-- The underlying map. -/
  hom : nerve (StructuredArrow l E) ⟶ points (M.cotensor K)
  hom_π : hom ≫ pointsπ _ = nerveMap (StructuredArrow.proj l E) ≫ s

namespace CoherentSections

variable {M E s} {K K' K'' : SSet.{v}} {l l' l'' : L}

/-- The restriction of sections along `K ⟶ K'`. -/
@[expose, simps]
def restrict (k : K ⟶ K') (a : CoherentSections M E s K' l) : CoherentSections M E s K l where
  hom := a.hom ≫ (M.cotensorMap k).pointsMap
  hom_π := by rw [Category.assoc, pointsMap_π, a.hom_π]

lemma restrict_restrict (k : K ⟶ K') (k' : K' ⟶ K'') (a : CoherentSections M E s K'' l) :
    (a.restrict k').restrict k = a.restrict (k ≫ k') := by
  ext1
  rw [restrict_hom, restrict_hom, restrict_hom, Category.assoc, cotensorMap_comp_pointsMap]

lemma restrict_id (a : CoherentSections M E s K l) : a.restrict (𝟙 K) = a := by
  ext1
  rw [restrict_hom, cotensorMap_id_pointsMap, Category.comp_id]

/-- The restriction of sections along `StructuredArrow l' E ⥤ StructuredArrow l E`. -/
@[expose, simps]
def map (f : l ⟶ l') (a : CoherentSections M E s K l) : CoherentSections M E s K l' where
  hom := nerveMap (StructuredArrow.map f) ≫ a.hom
  hom_π := by rw [Category.assoc, a.hom_π]; rfl

lemma map_restrict (f : l ⟶ l') (k : K ⟶ K') (a : CoherentSections M E s K' l) :
    (a.map f).restrict k = (a.restrict k).map f := by
  ext1
  exact Category.assoc _ _ _

lemma map_id (a : CoherentSections M E s K l) : a.map (𝟙 l) = a := by
  ext1
  rw [map_hom, StructuredArrow.map_id_eq]
  rfl

lemma map_comp (f : l ⟶ l') (g : l' ⟶ l'') (a : CoherentSections M E s K l) :
    a.map (f ≫ g) = (a.map f).map g := by
  ext1
  rw [map_hom, StructuredArrow.map_comp_eq]
  rfl

lemma hom_app_π (a : CoherentSections M E s K l) {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) : (pointsπ _).app n (a.hom.app n σ) =
      s.app n ((nerveMap (StructuredArrow.proj l E)).app n σ) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app a.hom_π n) σ

/-- The value of a section at a morphism `f : l ⟶ E i`. -/
def eval (a : CoherentSections M E s K l) {i : I} (f : l ⟶ E.obj i) :
    K ⟶ M.obj (diagramObj s i) :=
  (pointOf (a.hom.app (op ⦋0⦌) (nerveEquiv.symm (StructuredArrow.mk f))) _ (a.hom_app_π _)).value

lemma eval_eq (a : CoherentSections M E s K l) {i : I} (f : l ⟶ E.obj i) :
    a.eval f = (pointOf (a.hom.app (op ⦋0⦌) (nerveEquiv.symm (StructuredArrow.mk f))) _
      (a.hom_app_π _)).value := (rfl)

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
private lemma pointOf_congr {N : SimplicialCopresheaf C} {n : SimplexCategoryᵒᵖ}
    {p p' : (points N).obj n} (e : p = p') (F) (h : (pointsπ N).app n p = F)
    (h' : (pointsπ N).app n p' = F) : pointOf p F h = pointOf p' F h' := by
  subst e
  rfl

omit [∀ X Y : C, KanComplex (X ⟶[SSet] Y)] in
private lemma pointOf_pointsMap {N N' : SimplicialCopresheaf C} (φ : Hom N N')
    {n : SimplexCategoryᵒᵖ} (p : (points N).obj n) (F) (h : (pointsπ N).app n p = F) :
    pointOf (φ.pointsMap.app n p) F h = (pointOf p F h).postcomp φ := by
  subst h
  rfl

lemma eval_restrict (k : K ⟶ K') (a : CoherentSections M E s K' l) {i : I} (f : l ⟶ E.obj i) :
    (a.restrict k).eval f = k ≫ a.eval f :=
  (congrArg CoherentPoint.value (pointOf_pointsMap (M.cotensorMap k) _ _ (a.hom_app_π _))).trans
    (CoherentPoint.value_postcomp k _)

lemma eval_map (g : l ⟶ l') (a : CoherentSections M E s K l) {i : I} (f : l' ⟶ E.obj i) :
    (a.map g).eval f = a.eval (g ≫ f) :=
  congrArg CoherentPoint.value (pointOf_congr
    (congrArg (a.hom.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)) _ _ _)

section glue

variable (hM : ∀ X, (M.obj X).Quasicategory) {A : SSet.{v}}
  (φ : ∀ k (_ : A.obj k), CoherentSections M E s (SSet.stdSimplex.obj k.unop) l)
  (hφ : ∀ {k k'} (θ : k ⟶ k') (x : A.obj k),
    (φ k x).restrict (SSet.stdSimplex.map θ.unop) = φ k' (A.map θ x))

/-- The diagram under a simplex of the undercategory. -/
private def under (s : nerve I ⟶ SimplicialNerve C) {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) C :=
  s.app n ((nerveMap (StructuredArrow.proj l E)).app n σ)

include hφ in
private lemma pointOf_postcomp {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) {k k'} (θ : k ⟶ k') (x : A.obj k) :
    (pointOf ((φ k x).hom.app n σ) (under s σ) ((φ k x).hom_app_π σ)).postcomp
      (M.cotensorMap (SSet.stdSimplex.map θ.unop)) =
        pointOf ((φ k' (A.map θ x)).hom.app n σ) (under s σ) ((φ k' (A.map θ x)).hom_app_π σ) :=
  (pointOf_pointsMap _ _ _ _).symm.trans
    (pointOf_congr (congrArg (fun a ↦ a.hom.app n σ) (hφ θ x)) _ _ _)

/-- The point of a glued section. -/
private def gluePoint {n : SimplexCategoryᵒᵖ} (σ : (nerve (StructuredArrow l E)).obj n) :
    CoherentPoint (M.cotensor A) (under s σ) :=
  .glue hM (fun k x ↦ pointOf ((φ k x).hom.app n σ) _ ((φ k x).hom_app_π σ))
    (pointOf_postcomp φ hφ σ)

include hM hφ in
private lemma pointsMap_gluePoint {n : SimplexCategoryᵒᵖ}
    (σ : (nerve (StructuredArrow l E)).obj n) {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    (M.cotensorMap (ofSimplex x)).pointsMap.app n ⟨_, gluePoint hM φ hφ σ⟩ =
      (φ k x).hom.app n σ :=
  (congrArg (Sigma.mk _) (CoherentPoint.glue_postcomp hM _ (pointOf_postcomp φ hφ σ) x)).trans
    (mk_pointOf _ _ ((φ k x).hom_app_π σ))

/-- The section for `A` given by a compatible family of sections for the simplices of `A`. -/
def glue : CoherentSections M E s A l where
  hom :=
    { app _ := ↾fun σ ↦ ⟨_, gluePoint hM φ hφ σ⟩
      naturality _ _ f := ConcreteCategory.hom_ext _ _ fun σ ↦ points_ext
        (NatTrans.naturality_apply (nerveMap (StructuredArrow.proj l E) ≫ s) f σ)
        fun k x ↦ (pointsMap_gluePoint hM φ hφ _ x).trans
          ((NatTrans.naturality_apply (φ k x).hom f σ).trans
            ((congrArg ((points _).map f) (pointsMap_gluePoint hM φ hφ σ x)).symm.trans
              (NatTrans.naturality_apply (M.cotensorMap (ofSimplex x)).pointsMap f _).symm)) }
  hom_π := rfl

lemma glue_restrict {k : SimplexCategoryᵒᵖ} (x : A.obj k) :
    (glue hM φ hφ).restrict (ofSimplex x) = φ k x :=
  CoherentSections.ext (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    pointsMap_gluePoint hM φ hφ σ x))

end glue

/-- Sections are determined by their restrictions to the simplices of `A`. -/
lemma ext_of_restrict {A : SSet.{v}} {a a' : CoherentSections M E s A l}
    (h : ∀ k (x : A.obj k), a.restrict (ofSimplex x) = a'.restrict (ofSimplex x)) : a = a' :=
  CoherentSections.ext (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    points_ext ((a.hom_app_π σ).trans (a'.hom_app_π σ).symm) fun k x ↦
      congrArg (fun b ↦ b.hom.app n σ) (h k x)))

/-- **The extension property of sections over the undercategory of `E i`.** Let `E` be fully
faithful. Given a monomorphism `j : A ⟶ B`, a section for `A` over the undercategory of `E i`, and
an extension to `B` of its value at `i`, there is a section for `B` with this restriction and this
value. -/
theorem exists_extension (hM : ∀ X, (M.obj X).Quasicategory) [E.Full] [E.Faithful] {A B : SSet.{v}}
    (j : A ⟶ B) [Mono j] {i : I} (a : CoherentSections M E s A (E.obj i))
    (ψ : B ⟶ M.obj (diagramObj s i)) (h : j ≫ ψ = a.eval (𝟙 _)) :
    ∃ b : CoherentSections M E s B (E.obj i), b.restrict j = a ∧ b.eval (𝟙 _) = ψ := by
  let v₀ : (nerve (StructuredArrow (E.obj i) E)) _⦋0⦌ :=
    nerveEquiv.symm (StructuredArrow.mk (𝟙 (E.obj i)))
  have hv : leftAnodyneExtensions (const v₀ : Δ[0] ⟶ nerve (StructuredArrow (E.obj i) E)) :=
    ((nerve.isInitialVertex_iff _).2
      ⟨StructuredArrow.mkIdInitial⟩).leftAnodyneExtensions_const
  have := Hom.leftFibration_pointsMap (M.cotensorMap j) (M.fibration_cotensorMap_app hM j)
  let w : (points (M.cotensor B)) _⦋0⦌ := ⟨under s v₀, .ofValue ψ⟩
  have hw : (M.cotensorMap j).pointsMap.app _ w = a.hom.app _ v₀ := by
    refine (congrArg (Sigma.mk (under s v₀)) (CoherentPoint.value_injective ?_)).trans
      (mk_pointOf _ (under s v₀) (a.hom_app_π v₀))
    exact (CoherentPoint.value_postcomp j _).trans
      ((congrArg (j ≫ ·) (CoherentPoint.value_ofValue ψ)).trans h)
  have sq : CommSq (const w : Δ[0] ⟶ _) (const v₀) (M.cotensorMap j).pointsMap a.hom :=
    ⟨by rw [const_comp, const_comp, hw]⟩
  have := hv.hasLiftingProperty (M.cotensorMap j).pointsMap
  let b : CoherentSections M E s B (E.obj i) :=
    { hom := sq.lift
      hom_π := by
        rw [← pointsMap_π (M.cotensorMap j), ← Category.assoc, sq.fac_right, a.hom_π] }
  refine ⟨b, CoherentSections.ext sq.fac_right, ?_⟩
  have hb : b.hom.app (op ⦋0⦌) v₀ = w := by
    have h₀ : const (b.hom.app (op ⦋0⦌) v₀) = (const w : Δ[0] ⟶ points (M.cotensor B)) :=
      (const_comp v₀ b.hom).symm.trans sq.fac_left
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌))
      (stdSimplex.const 0 0 (op ⦋0⦌))
    simpa using h₁
  exact (congrArg CoherentPoint.value (pointOf_congr hb (under s v₀) _ rfl)).trans
    (CoherentPoint.value_ofValue ψ)

end CoherentSections

end SimplicialCopresheaf

end CategoryTheory
