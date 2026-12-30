/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module



public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexTensorDescent
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Functoriality of the category of simplices, and gluing of strict families

A map of simplicial sets `f : X ⟶ Y` induces a functor from the category of simplices of `X` to that
of `Y`. We consider a commutative square of simplicial sets with maps `g : A ⟶ V`, `i : A ⟶ B`,
`ι : V ⟶ Z` and `κ : B ⟶ Z`, strict families `F` over the simplices of `V` and `H` over the
simplices of `B`, and a natural transformation `γ` from the restriction of `F` to `A` to the
restriction of `H`. We construct a strict family over the simplices of `Z`. If `Z` is the pushout
and `i` is a monomorphism, then its value at a simplex of `V` is the value of `F`, and its value at
the other simplices is the value of `H`.

## Main definitions

* `SSet.SimplexIndex.map f`: the functor between the categories of simplices.
* `SSet.gluedFamily ι κ γ`: the glued family.
* `SSet.gluedFamily.toLeft`, `SSet.gluedFamily.toRight`: the comparison maps.

## References

* J. Lurie, *Higher Topos Theory*, §3.3.
-/

public section

universe u

open CategoryTheory Opposite Simplicial

open scoped Prod

namespace SSet

namespace SimplexIndex

variable {X Y Z : SSet.{u}}

/-- The object of the category of simplices given by a simplex. -/
@[expose]
def ofSimplex {n : SimplexCategoryᵒᵖ} (x : X.obj n) : SimplexIndex X :=
  ULiftHom.up.obj (op (X.elementsMk n x))

/-- The dimension of an object of the category of simplices. -/
abbrev dim (t : SimplexIndex X) : SimplexCategoryᵒᵖ := t.objDown.unop.obj

/-- The simplex given by an object of the category of simplices. -/
abbrev val (t : SimplexIndex X) : X.obj t.dim := t.objDown.unop.val

/-- The map of dimensions of a morphism of simplices. -/
abbrev Hom.op {t t' : SimplexIndex X} (f : t ⟶ t') : t'.dim ⟶ t.dim := f.down.unop.hom

lemma Hom.map_val {t t' : SimplexIndex X} (f : t ⟶ t') : X.map (Hom.op f) t'.val = t.val :=
  f.down.unop.map_val

/-- A morphism of simplices given by a map of dimensions. -/
@[expose]
def homMk {n n' : SimplexCategoryᵒᵖ} {x : X.obj n} {x' : X.obj n'} (φ : n' ⟶ n)
    (h : X.map φ x' = x) : (ofSimplex x : SimplexIndex X) ⟶ ofSimplex x' :=
  ULift.up (Quiver.Hom.op ⟨φ, h⟩)

lemma hom_ext {t t' : SimplexIndex X} {f g : t ⟶ t'} (h : Hom.op f = Hom.op g) : f = g :=
  ULift.ext (Quiver.Hom.unop_inj (Functor.Elements.Hom.ext h))

/-- The functor between the categories of simplices induced by a map of simplicial sets. -/
@[expose]
def map (f : X ⟶ Y) : SimplexIndex X ⥤ SimplexIndex Y where
  obj t := ofSimplex (f.app _ t.val)
  map φ := homMk (Hom.op φ)
    ((NatTrans.naturality_apply f (Hom.op φ) _).symm.trans (congrArg _ (Hom.map_val φ)))
  map_id _ := rfl
  map_comp _ _ := rfl

lemma map_id : map (𝟙 X) = 𝟭 (SimplexIndex X) := rfl

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ⋙ map g := rfl

lemma preservesTop_map (f : X ⟶ Y) {t t' : SimplexIndex X} (φ : t ⟶ t')
    (h : TauCeti.SimplexCategory.preservesTop φ.down.unop.hom.unop) :
    TauCeti.SimplexCategory.preservesTop ((map f).map φ).down.unop.hom.unop := h

end SimplexIndex

open SimplexIndex

variable {P : Type u} [SmallCategory P] {A B V Z : SSet.{u}} {g : A ⟶ V} {i : A ⟶ B} (ι : V ⟶ Z)
  (κ : B ⟶ Z) {F : P × SimplexIndex V ⥤ SSet.{u}} {H : P × SimplexIndex B ⥤ SSet.{u}}
  (γ : (𝟭 P).prod (SimplexIndex.map g) ⋙ F ⟶ (𝟭 P).prod (SimplexIndex.map i) ⋙ H)

namespace gluedFamily

/-- The simplices of the glued family. -/
@[ext]
structure Point (x : P × SimplexIndex Z) (k : SimplexCategoryᵒᵖ) : Type u where
  /-- The simplices for the preimages in `V`. -/
  left (y : V.obj x.2.dim) (h : ι.app _ y = x.2.val) : (F.obj (x.1, ofSimplex y)).obj k
  /-- The simplices for the preimages in `B`. -/
  right (y : B.obj x.2.dim) (h : κ.app _ y = x.2.val) : (H.obj (x.1, ofSimplex y)).obj k
  /-- They are compatible. -/
  compatible (a : A.obj x.2.dim) (h : ι.app _ (g.app _ a) = x.2.val)
    (h' : κ.app _ (i.app _ a) = x.2.val) :
      (γ.app (x.1, ofSimplex a)).app k (left (g.app _ a) h) = right (i.app _ a) h'

variable {ι κ γ}

/-- The preimages of a simplex restrict to preimages of its faces. -/
lemma app_map_eq {X : SSet.{u}} {ι : X ⟶ Z} {t t' : SimplexIndex Z} (φ : t ⟶ t')
    {y : X.obj t'.dim} (h : ι.app _ y = t'.val) : ι.app _ (X.map (Hom.op φ) y) = t.val :=
  (NatTrans.naturality_apply ι (Hom.op φ) y).trans ((congrArg _ h).trans (Hom.map_val φ))

/-- Values of a family of simplices of a diagram at equal preimages. -/
private lemma map_congr {X : SSet.{u}} {G : P × SimplexIndex X ⥤ SSet.{u}} {p q : P}
    {n n' : SimplexCategoryᵒᵖ} {S : X.obj n → Prop} {k : SimplexCategoryᵒᵖ}
    (s : ∀ y, S y → (G.obj (p, ofSimplex y)).obj k) {z : X.obj n'} {y y' : X.obj n} (e : y = y')
    (h : S y) (h' : S y') (φ : (p, (ofSimplex y : SimplexIndex X)) ⟶ (q, ofSimplex z))
    (φ' : (p, (ofSimplex y' : SimplexIndex X)) ⟶ (q, ofSimplex z)) (hφ : φ.1 = φ'.1)
    (hφ' : Hom.op φ.2 = Hom.op φ'.2) :
    (G.map φ).app k (s y h) = (G.map φ').app k (s y' h') := by
  subst e
  obtain rfl : φ = φ' := Prod.ext hφ (SimplexIndex.hom_ext hφ')
  rfl

/-- The action of a morphism on the glued family. -/
@[expose, simps]
def Point.map {x x' : P × SimplexIndex Z} {k : SimplexCategoryᵒᵖ} (s : Point ι κ γ x k)
    (φ : x ⟶ x') : Point ι κ γ x' k where
  left y h := (F.map (φ.1 ×ₘ homMk (Hom.op φ.2) rfl)).app k (s.left (V.map (Hom.op φ.2) y)
    (app_map_eq φ.2 h))
  right y h := (H.map (φ.1 ×ₘ homMk (Hom.op φ.2) rfl)).app k (s.right (B.map (Hom.op φ.2) y)
    (app_map_eq φ.2 h))
  compatible a h h' := by
    let ψ : (x.1, (ofSimplex (A.map (Hom.op φ.2) a) : SimplexIndex A)) ⟶ (x'.1, ofSimplex a) :=
      φ.1 ×ₘ homMk (Hom.op φ.2) rfl
    have ha := NatTrans.naturality_apply g (Hom.op φ.2) a
    have hb := NatTrans.naturality_apply i (Hom.op φ.2) a
    have h₁ : ι.app _ (g.app _ (A.map (Hom.op φ.2) a)) = x.2.val := by
      rw [ha]
      exact app_map_eq φ.2 h
    have h₂ : κ.app _ (i.app _ (A.map (Hom.op φ.2) a)) = x.2.val := by
      rw [hb]
      exact app_map_eq φ.2 h'
    have hγ := ConcreteCategory.congr_hom (NatTrans.congr_app (γ.naturality ψ) k)
      (s.left _ h₁)
    refine (congrArg ((γ.app (x'.1, ofSimplex a)).app k) (map_congr s.left ha.symm _ h₁ _
      (((𝟭 P).prod (SimplexIndex.map g)).map ψ) rfl rfl)).trans (hγ.trans ?_)
    refine (congrArg ((H.map (((𝟭 P).prod (SimplexIndex.map i)).map ψ)).app k)
      (s.compatible _ h₁ h₂)).trans ?_
    exact map_congr s.right hb _ _ _ _ rfl rfl

end gluedFamily

open gluedFamily

/-- **The glued family.** -/
@[expose]
def gluedFamily : P × SimplexIndex Z ⥤ SSet.{u} where
  obj x :=
    { obj k := Point ι κ γ x k
      map θ := ↾fun s ↦
        { left y h := (F.obj _).map θ (s.left y h)
          right y h := (H.obj _).map θ (s.right y h)
          compatible a h h' := (NatTrans.naturality_apply (γ.app (x.1, ofSimplex a)) θ _).trans
            (congrArg _ (s.compatible a h h')) }
      map_id k := by
        ext s
        · exact Functor.map_id_apply _ _ _
        · exact Functor.map_id_apply _ _ _
      map_comp θ θ' := by
        ext s
        · exact Functor.map_comp_apply _ _ _ _
        · exact Functor.map_comp_apply _ _ _ _ }
  map φ :=
    { app k := ↾fun s ↦ s.map φ
      naturality k k' θ := by
        ext s
        · exact NatTrans.naturality_apply (F.map _) θ _
        · exact NatTrans.naturality_apply (H.map _) θ _ }
  map_id x := by
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine Point.ext (funext fun y ↦ funext fun h ↦ ?_) (funext fun y ↦ funext fun h ↦ ?_)
    · refine (map_congr s.left (V.map_id_apply _ y) _ h
        ((𝟙 x : x ⟶ x).1 ×ₘ homMk (Hom.op (𝟙 x : x ⟶ x).2) rfl) (𝟙 _) rfl rfl).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) k) _
    · refine (map_congr s.right (B.map_id_apply _ y) _ h
        ((𝟙 x : x ⟶ x).1 ×ₘ homMk (Hom.op (𝟙 x : x ⟶ x).2) rfl) (𝟙 _) rfl rfl).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id _) k) _
  map_comp {x x' x''} (φ : x ⟶ x') (ψ : x' ⟶ x'') := by
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    refine Point.ext (funext fun y ↦ funext fun h ↦ ?_) (funext fun y ↦ funext fun h ↦ ?_)
    · refine (map_congr s.left (V.map_comp_apply (Hom.op ψ.2) (Hom.op φ.2) y) _
        (app_map_eq φ.2 (app_map_eq ψ.2 h)) ((φ ≫ ψ).1 ×ₘ homMk (Hom.op (φ ≫ ψ).2) rfl)
          ((φ.1 ×ₘ homMk (Hom.op φ.2) rfl) ≫ (ψ.1 ×ₘ homMk (Hom.op ψ.2) rfl)) rfl rfl).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) k) _
    · refine (map_congr s.right (B.map_comp_apply (Hom.op ψ.2) (Hom.op φ.2) y) _
        (app_map_eq φ.2 (app_map_eq ψ.2 h)) ((φ ≫ ψ).1 ×ₘ homMk (Hom.op (φ ≫ ψ).2) rfl)
          ((φ.1 ×ₘ homMk (Hom.op φ.2) rfl) ≫ (ψ.1 ×ₘ homMk (Hom.op ψ.2) rfl)) rfl rfl).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_comp _ _) k) _

namespace gluedFamily

variable {A' : SSet.{u}} {j : A' ⟶ Z}

/-- The restriction of the glued family along a map `j` which factors through `V`. -/
@[expose]
def leftMap (y : A' ⟶ V) (hy : y ≫ ι = j) :
    (𝟭 P).prod (SimplexIndex.map j) ⋙ gluedFamily ι κ γ ⟶ (𝟭 P).prod (SimplexIndex.map y) ⋙ F where
  app x :=
    { app k := ↾fun s : Point ι κ γ _ k ↦ s.left (y.app _ x.2.val)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hy _) _)
      naturality _ _ _ := rfl }
  naturality x x' φ := by
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    let θ : x'.2.dim ⟶ x.2.dim := Hom.op φ.2
    let β : x.1 ⟶ x'.1 := φ.1
    have e := (NatTrans.naturality_apply y θ x'.2.val).symm.trans
      (congrArg (y.app _) (Hom.map_val φ.2))
    exact map_congr (z := y.app _ x'.2.val) (Point.left s) e _ _
      (β ×ₘ homMk θ rfl) (β ×ₘ homMk θ e) rfl rfl

/-- The restriction of the glued family along a map `j` which factors through `B`. -/
@[expose]
def rightMap (y : A' ⟶ B) (hy : y ≫ κ = j) :
    (𝟭 P).prod (SimplexIndex.map j) ⋙ gluedFamily ι κ γ ⟶ (𝟭 P).prod (SimplexIndex.map y) ⋙ H where
  app x :=
    { app k := ↾fun s : Point ι κ γ _ k ↦ s.right (y.app _ x.2.val)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hy _) _)
      naturality _ _ _ := rfl }
  naturality x x' φ := by
    refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
    let θ : x'.2.dim ⟶ x.2.dim := Hom.op φ.2
    let β : x.1 ⟶ x'.1 := φ.1
    have e := (NatTrans.naturality_apply y θ x'.2.val).symm.trans
      (congrArg (y.app _) (Hom.map_val φ.2))
    exact map_congr (z := y.app _ x'.2.val) (Point.right s) e _ _
      (β ×ₘ homMk θ rfl) (β ×ₘ homMk θ e) rfl rfl

/-- The comparison maps are compatible on `A`. -/
lemma leftMap_comp {j : A ⟶ Z} (hg : g ≫ ι = j) (hi : i ≫ κ = j) :
    leftMap ι κ γ g hg ≫ γ = rightMap ι κ γ i hi := by
  refine NatTrans.ext (funext fun x ↦ NatTrans.ext (funext fun k ↦
    ConcreteCategory.hom_ext _ _ fun s ↦ ?_))
  exact Point.compatible s x.2.val _ _

/-- The conditions under which the values of the glued family are those of the given families. They
hold if the square is a pushout and `i` is a monomorphism. -/
structure IsGluingSquare (g : A ⟶ V) (i : A ⟶ B) (ι : V ⟶ Z) (κ : B ⟶ Z) : Prop where
  /-- The square commutes. -/
  w : g ≫ ι = i ≫ κ
  /-- The map `i` is a monomorphism. -/
  injective {n} : Function.Injective (i.app n)
  /-- The map `ι` is a monomorphism. -/
  injective_left {n} : Function.Injective (ι.app n)
  /-- The square is a pullback. -/
  exists_of_eq {n} {v : V.obj n} {b : B.obj n} (h : ι.app n v = κ.app n b) :
    ∃ a, g.app n a = v ∧ i.app n a = b
  /-- Simplices not in the image of `i` are determined by their images. -/
  eq_of_eq {n} {b b' : B.obj n} (h : κ.app n b = κ.app n b') : b = b' ∨ b ∈ Set.range (i.app n)

variable {ι κ}

/-- The values at the simplices of `V`. -/
theorem IsGluingSquare.isIso_leftMap (hs : IsGluingSquare g i ι κ) (y : A' ⟶ V)
    (hy : y ≫ ι = j) : IsIso (leftMap ι κ γ y hy) := by
  subst hy
  have (x : P × SimplexIndex A') : IsIso ((leftMap ι κ γ y rfl).app x) := by
    have (k : SimplexCategoryᵒᵖ) : IsIso (((leftMap ι κ γ y rfl).app x).app k) := by
      rw [isIso_iff_bijective]
      refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
      · have h₁ : Point.left s = Point.left t := funext fun v ↦ funext fun hv ↦ by
          obtain rfl := hs.injective_left hv
          exact h
        refine Point.ext h₁ (funext fun b ↦ funext fun hb ↦ ?_)
        obtain ⟨a, ha, rfl⟩ := hs.exists_of_eq hb.symm
        have ha' := congrArg (ι.app _) ha
        refine (Point.compatible s a ha' hb).symm.trans (.trans ?_ (Point.compatible t a ha' hb))
        rw [h₁]
      · let l (v : V.obj x.2.dim) (hv : ι.app _ v = ι.app _ (y.app _ x.2.val)) :
          (F.obj (x.1, ofSimplex v)).obj k := hs.injective_left hv ▸ s
        choose a ha ha' using fun (b : B.obj x.2.dim) (hb : κ.app _ b = ι.app _ (y.app _ x.2.val)) ↦
          hs.exists_of_eq hb.symm
        let r (b : B.obj x.2.dim) (hb : κ.app _ b = ι.app _ (y.app _ x.2.val)) :
          (H.obj (x.1, ofSimplex b)).obj k := ha' b hb ▸ (γ.app (x.1, ofSimplex (a b hb))).app k
            (l _ (congrArg _ (ha b hb)))
        refine ⟨⟨l, r, fun a₀ h h' ↦ ?_⟩, rfl⟩
        have key (a₁ : A.obj x.2.dim) (e : i.app _ a₁ = i.app _ a₀) (h₁) :
            (γ.app (x.1, ofSimplex a₀)).app k (l _ h) =
              (e ▸ (γ.app (x.1, ofSimplex a₁)).app k (l _ h₁) :
                (H.obj (x.1, ofSimplex (i.app _ a₀))).obj k) := by
          obtain rfl := hs.injective e
          rfl
        exact key _ (ha' _ h') (congrArg _ (ha _ h'))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The values at the simplices of `B` which do not come from `A`. -/
theorem IsGluingSquare.isIso_rightMap_app (hs : IsGluingSquare g i ι κ) (y : A' ⟶ B)
    (hy : y ≫ κ = j) (x : P × SimplexIndex A') (hx : y.app _ x.2.val ∉ Set.range (i.app _)) :
    IsIso ((rightMap ι κ γ y hy).app x) := by
  subst hy
  have (k : SimplexCategoryᵒᵖ) : IsIso (((rightMap ι κ γ y rfl).app x).app k) := by
    rw [isIso_iff_bijective]
    refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
    · refine Point.ext (funext fun v ↦ funext fun hv ↦ ?_) (funext fun b ↦ funext fun hb ↦ ?_)
      · obtain ⟨a, -, ha⟩ := hs.exists_of_eq hv
        exact (hx ⟨a, ha⟩).elim
      · obtain rfl := (hs.eq_of_eq hb.symm).resolve_right hx
        exact h
    · refine ⟨⟨fun v hv ↦ False.elim ?_, fun b hb ↦
        (hs.eq_of_eq hb.symm).resolve_right hx ▸ s, fun a h ↦ False.elim ?_⟩, rfl⟩
      · obtain ⟨a, -, ha⟩ := hs.exists_of_eq hv
        exact hx ⟨a, ha⟩
      · obtain ⟨a, -, ha⟩ := hs.exists_of_eq h
        exact hx ⟨a, ha⟩
  exact NatIso.isIso_of_isIso_app _

end gluedFamily

end SSet

end
