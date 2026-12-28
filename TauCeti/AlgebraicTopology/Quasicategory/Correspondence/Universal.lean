/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.TwistedArrow

/-!
# Maps into the simplicial set of correspondences

A map `X ⟶ corr C E` is equivalently a map from the right twisted arrows of `X`
to `C` satisfying admissibility and the pullback condition on each simplex of `X`.
We assemble maps out of the twisted arrow object by evaluating at the universal
nested chain. This gives the comparison on strict simplicial maps, naturally in
both the source and the geometric setup.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {X Y C D : SSet.{u}} {E : Set (C _⦋1⦌)} {F : Set (D _⦋1⦌)}
  {m n : SimplexCategory}

/-- The interval diagram over a simplex of the source. -/
def diagram (g : twistedArrow.obj X ⟶ C) (x : X.obj (op n)) : shape.obj n ⟶ C :=
  twistedArrowIso.inv.app n ≫ twistedArrow.map (yonedaEquiv.symm x) ≫ g

lemma diagram_map (g : twistedArrow.obj X ⟶ C) (f : m ⟶ n) (x : X.obj (op n)) :
    diagram g (X.map f.op x) = shape.map f ≫ diagram g x := by
  unfold diagram
  rw [yonedaEquiv_symm_map, Functor.map_comp, Category.assoc,
    ← Category.assoc, ← Functor.comp_map, ← twistedArrowIso.inv.naturality, Category.assoc]

lemma diagram_chain (g : twistedArrow.obj X ⟶ C) (x : X.obj (op n))
    (f : Double.ord m ⟶ n) :
    (diagram g x).app _ (Double.chain f) = g.app _ (X.map f.op x) := by
  change g.app _ ((yonedaEquiv.symm x).app _
    (stdSimplex.objEquiv.symm (Double.chainEquiv.{u}.symm (Double.chainEquiv f)))) = _
  rw [Equiv.symm_apply_apply, yonedaEquiv_symm_app]
  rfl

/-- A map on twisted arrows is admissible if every simplex gives a correspondence
diagram. -/
def IsAdmissible (E : Set (C _⦋1⦌)) (g : twistedArrow.obj X ⟶ C) : Prop :=
  ∀ (n : SimplexCategory) (x : X.obj (op n)), IsSimplex E (diagram g x)

/-- Restrict an admissible map on twisted arrows to the simplices of the source. -/
def ofTwistedArrow (g : twistedArrow.obj X ⟶ C) (h : IsAdmissible E g) : X ⟶ corr C E where
  app _ := ↾fun x ↦ ⟨_, h _ x⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (diagram_map g f.unop x)

section OfDiagrams

variable (D : ∀ n : SimplexCategory, X.obj (op n) → (shape.obj n ⟶ C))
  (hD : ∀ (m n : SimplexCategory) (f : m ⟶ n) (x : X.obj (op n)),
    D m (X.map f.op x) = shape.map f ≫ D n x)

include hD in
lemma eval_chain (x : X.obj (op n)) (f : Double.ord m ⟶ n) :
    (D _ (X.map f.op x)).app (op m) (Double.chain (𝟙 (Double.ord m))) =
      (D _ x).app _ (Double.chain f) :=
  congrArg (fun s : shape.obj (Double.ord m) ⟶ C ↦
    s.app (op m) (Double.chain (𝟙 (Double.ord m)))) (hD _ _ f x)

/-- Assemble a natural family of interval diagrams into a map on twisted arrows, using the chain of
intervals in `[m] ⋆ [m]ᵒᵖ` with endpoints the two copies of each vertex of `[m]`. -/
def ofDiagrams : twistedArrow.obj X ⟶ C where
  app n := ↾fun x ↦ (D _ x).app n (Double.chain (𝟙 (Double.ord n.unop)))
  naturality n m f := by
    ext x
    refine (eval_chain D hD x (Double.map f.unop)).trans ?_
    refine Eq.trans ?_ ((D _ x).naturality_apply f (Double.chain (𝟙 (Double.ord n.unop))))
    exact congrArg ((D _ x).app m) (Double.chain_pre f.unop (𝟙 (Double.ord n.unop)))

/-- Recover each of the original interval diagrams. -/
lemma diagram_ofDiagrams (x : X.obj (op n)) : diagram (ofDiagrams D hD) x = D n x := by
  ext m s
  obtain ⟨f, rfl⟩ := Double.chainEquiv.surjective s
  exact (diagram_chain (ofDiagrams D hD) x f).trans (eval_chain D hD x f)

end OfDiagrams

/-- The map on twisted arrows given by the interval diagrams of a map to correspondences. -/
def toTwistedArrow (p : X ⟶ corr C E) : twistedArrow.obj X ⟶ C :=
  ofDiagrams (fun _ x ↦ (p.app _ x).val)
    fun _ _ f x ↦ congrArg Subtype.val (p.naturality_apply f.op x)

/-- Recover each of the original interval diagrams. -/
lemma diagram_toTwistedArrow (p : X ⟶ corr C E) (x : X.obj (op n)) :
    diagram (toTwistedArrow p) x = (p.app _ x).val :=
  diagram_ofDiagrams _ _ x

lemma isAdmissible_toTwistedArrow (p : X ⟶ corr C E) : IsAdmissible E (toTwistedArrow p) := by
  intro n x
  rw [diagram_toTwistedArrow]
  exact (p.app _ x).property

@[simp]
lemma ofTwistedArrow_toTwistedArrow (p : X ⟶ corr C E) :
    ofTwistedArrow (toTwistedArrow p) (isAdmissible_toTwistedArrow p) = p :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (diagram_toTwistedArrow p x))

@[simp]
lemma toTwistedArrow_ofTwistedArrow (g : twistedArrow.obj X ⟶ C) (h : IsAdmissible E g) :
    toTwistedArrow (ofTwistedArrow g h) = g := by
  ext m x
  refine (diagram_chain g x (𝟙 (Double.ord m.unop))).trans ?_
  exact congrArg (g.app m) (ConcreteCategory.congr_hom (X.map_id _) x)

/-- The strict universal property of the correspondence simplicial set. -/
def homEquiv (X C : SSet.{u}) (E : Set (C _⦋1⦌)) :
    (X ⟶ corr C E) ≃ { g : twistedArrow.obj X ⟶ C // IsAdmissible E g } where
  toFun p := ⟨toTwistedArrow p, isAdmissible_toTwistedArrow p⟩
  invFun g := ofTwistedArrow _ g.property
  left_inv := ofTwistedArrow_toTwistedArrow
  right_inv g := Subtype.ext (toTwistedArrow_ofTwistedArrow _ g.property)

lemma toTwistedArrow_precomp (f : Y ⟶ X) (p : X ⟶ corr C E) :
    toTwistedArrow (f ≫ p) = twistedArrow.map f ≫ toTwistedArrow p := rfl

lemma toTwistedArrow_postcomp (p : X ⟶ corr C E) {f : C ⟶ D}
    (hf : IsGeometricSetupHom E F f) :
    toTwistedArrow (p ≫ map hf) = toTwistedArrow p ≫ f := rfl

end SSet.corr
