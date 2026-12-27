/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Monad.Free

/-!
# Gluing the top element of an ordinal to the bottom element of another ordinal

Let `SSet.AlgebraShape` be the category of finite ordinals with a top element. This file extends
the ordinal sum, in which the first summand has no top element, to an ordinal sum `F ∨ G` in which
the top element of the first summand is identified with the least element of the second one. It is
functorial in all morphisms of the first variable and in those morphisms of the second variable
which preserve the least element, which we call *pointed*. When `G` has no top element itself, but
is nonempty, then `F ∨ G` is a finite ordinal without top element, that is, an object of
`SSet.MonadShape`.

These operations give the free algebras over a homotopy coherent monad and the canonical resolution
of an algebra by free algebras: the free algebra on `x` is `F ↦ (F ∨ 1) • x`, and an algebra `φ`
gives rise to the algebras `F ↦ φ (F ∨ G)`. They are the restrictions to hom categories of the
horizontal composition in the free adjunction of Schanuel and Street, on which Riehl and Verity's
theory of homotopy coherent adjunctions is based.

## Main definitions

* `SSet.AlgebraShape.IsPointed`, `SSet.MonadShape.IsPointed`: diagrams of maps which preserve the
  least element; in the second case the ordinals are also nonempty.
* `SSet.AlgebraShape.glue`, `SSet.MonadShape.glue`: the ordinal sum `F ∨ G`.
* `SSet.AlgebraShape.pointed`, `SSet.MonadShape.pointed`: the subcomplexes of pointed simplices.

## References

* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
  Adv. Math. **286** (2016), 802–888.
* S. Schanuel and R. Street, *The free adjunction*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **27** (1986), 81–83.
-/

@[expose] public section

universe v u' u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SSet

namespace MonadShape

lemma sumFn_comp_of_le {a b c : ℕ} {f f' g g' : ℕ → ℕ} (h : ∀ i < a, f i ≤ b) (hf' : f' b = c)
    (hg' : g' 0 = 0) (i : ℕ) :
    sumFn a c (f' ∘ f) (g' ∘ g) i = sumFn b c f' g' (sumFn a b f g i) := by
  by_cases hi : i < a
  · rw [sumFn_of_lt hi, sumFn_of_lt hi]
    obtain hb | hb := (h i hi).lt_or_eq
    · rw [sumFn_of_lt hb, Function.comp_apply]
    · rw [sumFn_of_le hb.ge, Function.comp_apply, hb, hf', Nat.sub_self, hg', add_zero]
  · rw [sumFn_of_le (not_lt.1 hi), sumFn_of_le (not_lt.1 hi), sumFn_of_le (by lia),
      Nat.add_sub_cancel_left, Function.comp_apply]

end MonadShape

section

variable {J : Type u'} [Category.{v} J]

namespace AlgebraShape

/-- A diagram in `SSet.AlgebraShape` is pointed if all its maps preserve the least element. -/
def IsPointed (G : J ⥤ AlgebraShape.{u}) : Prop :=
  ∀ ⦃i j : J⦄ (f : i ⟶ j), (G.map f).fn 0 = 0

/-- The ordinal sum of two diagrams in `SSet.AlgebraShape` in which the top elements of the first
one are identified with the least elements of the second one. -/
@[simps]
def glue (F G : J ⥤ AlgebraShape.{u}) (hG : IsPointed G) : J ⥤ AlgebraShape.{u} where
  obj j := ⟨(F.obj j).card + (G.obj j).card⟩
  map {i j} f := ⟨MonadShape.sumFn (F.obj i).card (F.obj j).card (F.map f).fn (G.map f).fn,
    MonadShape.monotone_sumFn (F.map f).monotone (G.map f).monotone
      fun x hx ↦ fn_le _ hx.le, fun x ↦ by
      rw [MonadShape.sumFn_of_le (by lia), add_assoc, Nat.add_sub_cancel_left, (G.map f).fn_add,
        add_assoc]⟩
  map_id j := by
    ext x
    by_cases hx : x < (F.obj j).card
    · simp [MonadShape.sumFn_of_lt hx]
    · simp only [CategoryTheory.Functor.map_id, id_fn, MonadShape.sumFn_of_le (not_lt.1 hx)]
      lia
  map_comp {i j k} f g := by
    ext x
    simp only [CategoryTheory.Functor.map_comp]
    exact MonadShape.sumFn_comp_of_le (f' := (F.map g).fn) (g := (G.map f).fn) (g' := (G.map g).fn)
      (fun x hx ↦ fn_le _ hx.le) (fn_card _) (hG g) x

lemma glue_congr {F G G' : J ⥤ AlgebraShape.{u}} (h : G = G') (hG : IsPointed G)
    (hG' : IsPointed G') : glue F G hG = glue F G' hG' := by
  subst h
  rfl

lemma isPointed_zero : IsPointed (zero J : J ⥤ AlgebraShape.{u}) := fun _ _ _ ↦ rfl

@[simp]
lemma zero_glue (G : J ⥤ AlgebraShape.{u}) (hG : IsPointed G) : glue (zero J) G hG = G :=
  functor_ext (fun _ ↦ zero_add _) fun i j f x ↦ by simp [MonadShape.sumFn]

@[simp]
lemma glue_zero (F : J ⥤ AlgebraShape.{u}) : glue F (zero J) isPointed_zero = F :=
  functor_ext (fun _ ↦ add_zero _) fun i j f x ↦ by
    by_cases hx : x < (F.obj i).card
    · simp [MonadShape.sumFn_of_lt hx]
    · simp [MonadShape.sumFn_of_le (not_lt.1 hx), fn_of_le _ (not_lt.1 hx)]

lemma act_glue (F : J ⥤ MonadShape.{u}) (G H : J ⥤ AlgebraShape.{u}) (hH : IsPointed H) :
    glue (act F G) H hH = act F (glue G H hH) :=
  functor_ext (fun _ ↦ add_assoc _ _ _) fun _ _ _ x ↦ MonadShape.sumFn_assoc x

end AlgebraShape

namespace MonadShape

/-- A diagram in `SSet.MonadShape` is pointed if all its values are nonempty and all its maps
preserve the least element. -/
def IsPointed (G : J ⥤ MonadShape.{u}) : Prop :=
  (∀ j, 0 < (G.obj j).card) ∧ ∀ ⦃i j : J⦄ (f : i ⟶ j), (G.map f).fn 0 = 0

instance : toAlgebraShape.{u}.Faithful where
  map_injective h := hom_ext fun x ↦ congrArg (fun f ↦ AlgebraShape.Hom.fn f x) h

lemma IsPointed.comp_toAlgebraShape {G : J ⥤ MonadShape.{u}} (hG : IsPointed G) :
    AlgebraShape.IsPointed (G ⋙ toAlgebraShape) := hG.2

lemma isPointed_one : IsPointed (one J : J ⥤ MonadShape.{u}) :=
  ⟨fun _ ↦ Nat.one_pos, fun _ _ _ ↦ rfl⟩

lemma IsPointed.sum {G : J ⥤ MonadShape.{u}} (hG : IsPointed G) (H : J ⥤ MonadShape.{u}) :
    IsPointed (sum G H) :=
  ⟨fun j ↦ Nat.add_pos_left (hG.1 j) _, fun i _ f ↦ (sumFn_of_lt (hG.1 i)).trans (hG.2 f)⟩

/-- The ordinal sum of a diagram in `SSet.AlgebraShape` and a diagram of nonempty finite ordinals in
which the top elements of the first one are identified with the least elements of the second
one. -/
@[simps]
def glue (F : J ⥤ AlgebraShape.{u}) (G : J ⥤ MonadShape.{u}) (hG : IsPointed G) :
    J ⥤ MonadShape.{u} where
  obj j := ⟨(F.obj j).card + (G.obj j).card⟩
  map {i j} f := ⟨sumFn (F.obj i).card (F.obj j).card (F.map f).fn (G.map f).fn,
    ((AlgebraShape.glue F _ hG.comp_toAlgebraShape).map f).monotone,
    ((AlgebraShape.glue F _ hG.comp_toAlgebraShape).map f).fn_add, fun x hx ↦ by
      by_cases hx' : x < (F.obj i).card
      · rw [sumFn_of_lt hx']
        have := AlgebraShape.fn_le (F.map f) hx'.le
        have := hG.1 j
        lia
      · rw [sumFn_of_le (not_lt.1 hx')]
        have := (G.map f).fn_lt (x - (F.obj i).card) (by dsimp at hx; lia)
        lia⟩
  map_id j := toAlgebraShape.map_injective
    ((AlgebraShape.glue F _ hG.comp_toAlgebraShape).map_id j)
  map_comp f g := toAlgebraShape.map_injective
    ((AlgebraShape.glue F _ hG.comp_toAlgebraShape).map_comp f g)

lemma glue_comp_toAlgebraShape (F : J ⥤ AlgebraShape.{u}) (G : J ⥤ MonadShape.{u})
    (hG : IsPointed G) :
    glue F G hG ⋙ toAlgebraShape = AlgebraShape.glue F _ hG.comp_toAlgebraShape := rfl

lemma sum_glue (F : J ⥤ MonadShape.{u}) (G : J ⥤ AlgebraShape.{u}) (H : J ⥤ MonadShape.{u})
    (hH : IsPointed H) : glue (AlgebraShape.act F G) H hH = sum F (glue G H hH) :=
  functor_ext (fun _ ↦ add_assoc _ _ _) fun _ _ _ x ↦ sumFn_assoc x

lemma glue_sum (F : J ⥤ AlgebraShape.{u}) (G : J ⥤ MonadShape.{u}) (H : J ⥤ MonadShape.{u})
    (hG : IsPointed G) : glue F (sum G H) (hG.sum H) = sum (glue F G hG) H :=
  functor_ext (fun _ ↦ (add_assoc _ _ _).symm) fun _ _ _ x ↦ (sumFn_assoc x).symm

@[simp]
lemma zero_glue (G : J ⥤ MonadShape.{u}) (hG : IsPointed G) :
    glue (AlgebraShape.zero J) G hG = G :=
  functor_ext (fun _ ↦ zero_add _) fun i j f x ↦ by simp [sumFn]

lemma isPointed_glue {F : J ⥤ AlgebraShape.{u}} (hF : AlgebraShape.IsPointed F)
    {G : J ⥤ MonadShape.{u}} (hG : IsPointed G) : IsPointed (glue F G hG) := by
  refine ⟨fun j ↦ Nat.add_pos_right _ (hG.1 j), fun i j f ↦ ?_⟩
  change sumFn _ _ _ _ 0 = 0
  by_cases h : 0 < (F.obj i).card
  · rw [sumFn_of_lt h, hF f]
  · have h₀ : (F.obj i).card = 0 := by lia
    have := AlgebraShape.fn_card (F.map f)
    rw [h₀, hF f] at this
    rw [sumFn_of_le (by lia), h₀, hG.2 f, ← this]

lemma glue_glue (F G : J ⥤ AlgebraShape.{u}) (hG : AlgebraShape.IsPointed G)
    (H : J ⥤ MonadShape.{u}) (hH : IsPointed H) :
    glue (AlgebraShape.glue F G hG) H hH = glue F (glue G H hH) (isPointed_glue hG hH) :=
  functor_ext (fun _ ↦ add_assoc _ _ _) fun _ _ _ x ↦ sumFn_assoc x

lemma glue_act (F : J ⥤ AlgebraShape.{u}) (G : J ⥤ MonadShape.{u}) (hG : IsPointed G)
    (H : J ⥤ AlgebraShape.{u}) (hH : AlgebraShape.IsPointed (AlgebraShape.act G H)) :
    AlgebraShape.glue F (AlgebraShape.act G H) hH = AlgebraShape.act (glue F G hG) H :=
  AlgebraShape.functor_ext (fun _ ↦ (add_assoc _ _ _).symm)
    fun _ _ _ x ↦ (sumFn_assoc x).symm

end MonadShape

end

/-- The simplices of the nerve of `SSet.AlgebraShape` whose maps preserve the least element. -/
@[simps]
def AlgebraShape.pointed : (nerve AlgebraShape.{u}).Subcomplex where
  obj _ := {F | AlgebraShape.IsPointed F}
  map _ _ hF _ _ f := hF (SimplexCategory.toCat.map _ |>.toFunctor.map f)

/-- The simplices of the nerve of `SSet.MonadShape` whose values are nonempty and whose maps
preserve the least element. -/
@[simps]
def MonadShape.pointed : (nerve MonadShape.{u}).Subcomplex where
  obj _ := {F | MonadShape.IsPointed F}
  map _ _ hF := ⟨fun _ ↦ hF.1 _, fun _ _ f ↦ hF.2 (SimplexCategory.toCat.map _ |>.toFunctor.map f)⟩

/-! ### The operations on simplices -/

variable {Δ Δ' : SimplexCategoryᵒᵖ}

namespace AlgebraShape

/-- The constant simplex at the ordinal which consists of a top element only. -/
def nerveZero (Δ : SimplexCategoryᵒᵖ) : (nerve AlgebraShape.{u}).obj Δ := zero _

/-- The constant simplex at the ordinal which consists of a top element only, as a pointed
simplex. -/
def pointedZero (Δ : SimplexCategoryᵒᵖ) : (pointed.{u} : SSet).obj Δ :=
  ⟨nerveZero Δ, isPointed_zero.{0, 0, u}⟩

/-- The ordinal sum `SSet.AlgebraShape.glue` of simplices. -/
def nerveGlue (w : (nerve AlgebraShape.{u}).obj Δ) (s : (pointed.{u} : SSet).obj Δ) :
    (nerve AlgebraShape.{u}).obj Δ :=
  glue w s.val s.property

lemma map_nerveZero (α : Δ ⟶ Δ') : (nerve AlgebraShape.{u}).map α (nerveZero Δ) = nerveZero Δ' :=
  rfl

lemma map_vertex_zero (α : op ⦋0⦌ ⟶ Δ) :
    (nerve AlgebraShape.{u}).map α (vertex 0) = nerveZero Δ :=
  functor_ext (fun _ ↦ rfl) fun _ _ _ _ ↦ rfl

lemma map_nerveGlue (α : Δ ⟶ Δ') (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (pointed.{u} : SSet).obj Δ) :
    (nerve AlgebraShape.{u}).map α (nerveGlue w s) =
      nerveGlue ((nerve AlgebraShape.{u}).map α w) ((pointed.{u} : SSet).map α s) := rfl

@[simp]
lemma nerveZero_nerveGlue (s : (pointed.{u} : SSet).obj Δ) : nerveGlue (nerveZero Δ) s = s.val :=
  zero_glue _ _

@[simp]
lemma nerveGlue_pointedZero (w : (nerve AlgebraShape.{u}).obj Δ) :
    nerveGlue w (pointedZero Δ) = w := glue_zero _

lemma smul_nerveGlue (a : (nerve MonadShape.{u}).obj Δ) (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (pointed.{u} : SSet).obj Δ) : nerveGlue (a • w) s = a • nerveGlue w s :=
  act_glue _ _ _ _

/-- The ordinal sum `SSet.AlgebraShape.glue` as a map of simplicial sets. -/
def glueHom : nerve AlgebraShape.{u} ⊗ (pointed.{u} : SSet) ⟶ nerve AlgebraShape.{u} where
  app _ := ↾fun x ↦ nerveGlue x.1 x.2

lemma glueHom_app (w : (nerve AlgebraShape.{u}).obj Δ) (s : (pointed.{u} : SSet).obj Δ) :
    glueHom.app Δ (w, s) = nerveGlue w s := rfl

end AlgebraShape

namespace MonadShape

/-- The constant simplex at the ordinal with one element, as a pointed simplex. -/
def pointedOne (Δ : SimplexCategoryᵒᵖ) : (pointed.{u} : SSet).obj Δ := ⟨one _, isPointed_one⟩

/-- The ordinal sum `SSet.MonadShape.glue` of simplices. -/
def nerveGlue (w : (nerve AlgebraShape.{u}).obj Δ) (s : (pointed.{u} : SSet).obj Δ) :
    (nerve MonadShape.{u}).obj Δ :=
  glue w s.val s.property

/-- The ordinal sum of a pointed simplex and a simplex. -/
def pointedMul (s : (pointed.{u} : SSet).obj Δ) (a : (nerve MonadShape.{u}).obj Δ) :
    (pointed.{u} : SSet).obj Δ :=
  ⟨s.val * a, s.property.sum a⟩

/-- The ordinal sum `SSet.MonadShape.glue` of two pointed simplices. -/
def pointedGlue (s : (AlgebraShape.pointed.{u} : SSet).obj Δ) (t : (pointed.{u} : SSet).obj Δ) :
    (pointed.{u} : SSet).obj Δ :=
  ⟨nerveGlue s.val t, isPointed_glue s.property t.property⟩

/-- The pointed simplex obtained by adding a top element. -/
def pointedToAlgebraShape (s : (pointed.{u} : SSet).obj Δ) :
    (AlgebraShape.pointed.{u} : SSet).obj Δ :=
  ⟨s.val • AlgebraShape.nerveZero Δ, by
    rw [show s.val • AlgebraShape.nerveZero Δ = _ from AlgebraShape.act_zero s.val]
    exact s.property.comp_toAlgebraShape⟩

lemma map_pointedOne (α : Δ ⟶ Δ') : (pointed.{u} : SSet).map α (pointedOne Δ) = pointedOne Δ' :=
  rfl

lemma map_nerveGlue (α : Δ ⟶ Δ') (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (pointed.{u} : SSet).obj Δ) :
    (nerve MonadShape.{u}).map α (nerveGlue w s) =
      nerveGlue ((nerve AlgebraShape.{u}).map α w) ((pointed.{u} : SSet).map α s) := rfl

lemma map_pointedMul (α : Δ ⟶ Δ') (s : (pointed.{u} : SSet).obj Δ)
    (a : (nerve MonadShape.{u}).obj Δ) :
    (pointed.{u} : SSet).map α (pointedMul s a) =
      pointedMul ((pointed.{u} : SSet).map α s) ((nerve MonadShape.{u}).map α a) := rfl

lemma map_pointedGlue (α : Δ ⟶ Δ') (s : (AlgebraShape.pointed.{u} : SSet).obj Δ)
    (t : (pointed.{u} : SSet).obj Δ) :
    (pointed.{u} : SSet).map α (pointedGlue s t) =
      pointedGlue ((AlgebraShape.pointed.{u} : SSet).map α s)
        ((pointed.{u} : SSet).map α t) := rfl

lemma map_pointedToAlgebraShape (α : Δ ⟶ Δ') (s : (pointed.{u} : SSet).obj Δ) :
    (AlgebraShape.pointed.{u} : SSet).map α (pointedToAlgebraShape s) =
      pointedToAlgebraShape ((pointed.{u} : SSet).map α s) := rfl

@[simp]
lemma nerveZero_nerveGlue (s : (pointed.{u} : SSet).obj Δ) :
    nerveGlue (AlgebraShape.nerveZero Δ) s = s.val := zero_glue _ _

lemma smul_nerveGlue (a : (nerve MonadShape.{u}).obj Δ) (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (pointed.{u} : SSet).obj Δ) : nerveGlue (a • w) s = a * nerveGlue w s :=
  sum_glue _ _ _ _

lemma nerveGlue_pointedMul (w : (nerve AlgebraShape.{u}).obj Δ) (s : (pointed.{u} : SSet).obj Δ)
    (a : (nerve MonadShape.{u}).obj Δ) :
    nerveGlue w (pointedMul s a) = nerveGlue w s * a := glue_sum _ _ _ _

lemma nerveGlue_pointedGlue (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (AlgebraShape.pointed.{u} : SSet).obj Δ) (t : (pointed.{u} : SSet).obj Δ) :
    nerveGlue w (pointedGlue s t) = nerveGlue (AlgebraShape.nerveGlue w s) t :=
  (glue_glue _ _ _ _ _).symm

lemma nerveGlue_smul_nerveZero (w : (nerve AlgebraShape.{u}).obj Δ)
    (s : (pointed.{u} : SSet).obj Δ) :
    nerveGlue w s • AlgebraShape.nerveZero Δ =
      AlgebraShape.nerveGlue w (pointedToAlgebraShape s) := by
  have h (a : (nerve MonadShape.{u}).obj Δ) :
      (a • AlgebraShape.nerveZero Δ : Fin _ ⥤ AlgebraShape.{u}) = a ⋙ toAlgebraShape :=
    AlgebraShape.act_zero a
  refine (h _).trans ((glue_comp_toAlgebraShape w s.val s.property).trans ?_)
  have hs : s.val ⋙ toAlgebraShape = (pointedToAlgebraShape s).val := (h _).symm
  exact AlgebraShape.glue_congr hs _ _

lemma nerveGlue_smul (w : (nerve AlgebraShape.{u}).obj Δ) (s : (pointed.{u} : SSet).obj Δ)
    (v : (nerve AlgebraShape.{u}).obj Δ) (t : (AlgebraShape.pointed.{u} : SSet).obj Δ)
    (h : t.val = s.val • v) : AlgebraShape.nerveGlue w t = nerveGlue w s • v := by
  obtain ⟨_, ht⟩ := t
  subst h
  exact glue_act _ _ _ _ _

/-- The ordinal sum `SSet.MonadShape.glue` as a map of simplicial sets. -/
def glueHom : nerve AlgebraShape.{u} ⊗ (pointed.{u} : SSet) ⟶ nerve MonadShape.{u} where
  app _ := ↾fun x ↦ nerveGlue x.1 x.2

lemma glueHom_app (w : (nerve AlgebraShape.{u}).obj Δ) (s : (pointed.{u} : SSet).obj Δ) :
    glueHom.app Δ (w, s) = nerveGlue w s := rfl

/-! ### The simplices which give the unit, the counit and the triangle identities -/

/-- The unique map from the empty ordinal to the ordinal with one element. -/
def unitHom : (⟨0⟩ : MonadShape.{u}) ⟶ ⟨1⟩ :=
  ⟨fun i ↦ 1 + i, fun _ _ h ↦ Nat.add_le_add_left h 1, fun i ↦ by simp, fun i hi ↦ by simp at hi⟩

/-- The inclusion of the least element of the ordinal with two elements. -/
def inclHom : (⟨1⟩ : MonadShape.{u}) ⟶ ⟨2⟩ :=
  ⟨fun i ↦ if i = 0 then 0 else i + 1, fun i j h ↦ by dsimp only; split_ifs <;> lia,
    fun i ↦ by dsimp only; split_ifs <;> lia, fun i hi ↦ by dsimp only at hi ⊢; split_ifs <;> lia⟩

/-- The map from the ordinal with two elements to the ordinal with one element. -/
def mulHom : (⟨2⟩ : MonadShape.{u}) ⟶ ⟨1⟩ :=
  ⟨fun i ↦ i - 1, fun _ _ h ↦ Nat.sub_le_sub_right h 1, fun i ↦ by dsimp only; lia,
    fun i hi ↦ by dsimp only at hi ⊢; lia⟩

/-- The unit of the monad, as an edge of the nerve. -/
def unitEdge : (nerve MonadShape.{u}) _⦋1⦌ := ComposableArrows.mk₁ unitHom

/-- The composite of `inclHom` and `mulHom`, which is the identity, as a pointed simplex. -/
def triangle : (pointed.{u} : SSet) _⦋2⦌ :=
  ⟨ComposableArrows.mk₂ inclHom mulHom,
    fun i ↦ by fin_cases i <;> exact Nat.succ_pos _,
    fun i j f ↦ by
      have := leOfHom f
      fin_cases i <;> fin_cases j <;> first | rfl | simp at this⟩

end MonadShape

namespace AlgebraShape

/-- The map to the ordinal which consists of a top element from the ordinal with one more
element. -/
def delHom : (⟨1⟩ : AlgebraShape.{u}) ⟶ ⟨0⟩ :=
  ⟨fun i ↦ i - 1, fun _ _ h ↦ Nat.sub_le_sub_right h 1, fun i ↦ by dsimp only; lia⟩

/-- The structure map of an algebra, as a pointed edge of the nerve. -/
def counitEdge : (pointed.{u} : SSet) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ delHom, fun i j f ↦ by
    have := leOfHom f
    fin_cases i <;> fin_cases j <;> first | rfl | simp at this⟩

/-- The unit axiom for algebras: the composite of the unit and the structure map is the
identity. -/
def triangle : (nerve AlgebraShape.{u}) _⦋2⦌ :=
  ComposableArrows.mk₂ (MonadShape.toAlgebraShape.map MonadShape.unitHom) delHom

/-- Diagrams `[0] ⥤ AlgebraShape` are determined by their value. -/
lemma functor_ext_zero {F G : Fin 1 ⥤ AlgebraShape.{u}} (h : (F.obj 0).card = (G.obj 0).card) :
    F = G := by
  refine functor_ext (fun j ↦ by obtain rfl := Subsingleton.elim j 0; exact h) fun i j f x ↦ ?_
  obtain rfl := Subsingleton.elim i j
  obtain rfl := Subsingleton.elim f (𝟙 i)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_fn, id_fn]

/-- Diagrams `[1] ⥤ AlgebraShape` are determined by their values and by one map. -/
lemma functor_ext_one {F G : Fin 2 ⥤ AlgebraShape.{u}} (h₀ : (F.obj 0).card = (G.obj 0).card)
    (h₁ : (F.obj 1).card = (G.obj 1).card)
    (h : ∀ x, (F.map (homOfLE (Fin.zero_le 1))).fn x =
      (G.map (homOfLE (Fin.zero_le 1))).fn x) : F = G := by
  refine functor_ext (fun j ↦ by fin_cases j; exacts [h₀, h₁]) fun i j f x ↦ ?_
  have := leOfHom f
  have hid (F : Fin 2 ⥤ AlgebraShape.{u}) (i) : (F.map (𝟙 i)).fn x = x := by
    rw [CategoryTheory.Functor.map_id, id_fn]
  fin_cases i <;> fin_cases j
  · exact (hid F _).trans (hid G _).symm
  · exact h x
  · simp at this
  · exact (hid F _).trans (hid G _).symm

lemma δ_one_counitEdge : (pointed.{u} : SSet).δ 1 counitEdge =
    MonadShape.pointedToAlgebraShape (MonadShape.pointedOne _) :=
  Subtype.ext (functor_ext (fun j ↦ by fin_cases j; rfl) fun i j f x ↦ by
    fin_cases i; fin_cases j
    change x = MonadShape.sumFn 1 1 (fun y ↦ y) (fun y ↦ y) x
    rw [MonadShape.sumFn]
    split_ifs <;> lia)

lemma δ_zero_counitEdge : (pointed.{u} : SSet).δ 0 counitEdge = pointedZero _ :=
  Subtype.ext (functor_ext (fun j ↦ by fin_cases j; rfl) fun i j f x ↦ by
    fin_cases i; fin_cases j; rfl)

lemma δ_two_triangle :
    (nerve AlgebraShape.{u}).δ 2 triangle = MonadShape.unitEdge • nerveZero _ :=
  (nerve.δ₂_mk₂_eq _ _).trans (functor_ext_one rfl rfl fun x ↦ by
    change 1 + x = MonadShape.sumFn 0 1 (fun y ↦ 1 + y) (fun y ↦ y) x
    rw [MonadShape.sumFn]
    split_ifs <;> lia)

lemma δ_zero_triangle : (nerve AlgebraShape.{u}).δ 0 triangle = counitEdge.val :=
  nerve.δ₀_mk₂_eq _ _

lemma δ_one_triangle : (nerve AlgebraShape.{u}).δ 1 triangle = nerveZero _ :=
  (nerve.δ₁_mk₂_eq _ _).trans (functor_ext_one rfl rfl fun x ↦ by
    change 1 + x - 1 = x
    lia)

end AlgebraShape

namespace MonadShape

/-- Diagrams `[1] ⥤ MonadShape` are determined by their values and by one map. -/
lemma functor_ext_one {F G : Fin 2 ⥤ MonadShape.{u}} (h₀ : (F.obj 0).card = (G.obj 0).card)
    (h₁ : (F.obj 1).card = (G.obj 1).card)
    (h : ∀ x, (F.map (homOfLE (Fin.zero_le 1))).fn x =
      (G.map (homOfLE (Fin.zero_le 1))).fn x) : F = G :=
  toAlgebraShape_injective (AlgebraShape.functor_ext_one h₀ h₁ h)

lemma δ_one_unitEdge : (nerve MonadShape.{u}).δ 1 unitEdge = vertex 0 :=
  functor_ext (fun j ↦ by fin_cases j; rfl) fun i j f x ↦ by fin_cases i; fin_cases j; rfl

lemma δ_zero_unitEdge : (nerve MonadShape.{u}).δ 0 unitEdge = vertex 1 :=
  functor_ext (fun j ↦ by fin_cases j; rfl) fun i j f x ↦ by fin_cases i; fin_cases j; rfl

lemma δ_two_triangle :
    (pointed.{u} : SSet).δ 2 triangle = pointedMul (pointedOne _) unitEdge :=
  Subtype.ext ((nerve.δ₂_mk₂_eq _ _).trans (functor_ext_one rfl rfl fun x ↦ by
    change (if x = 0 then 0 else x + 1) = sumFn 1 1 (fun y ↦ y) (fun y ↦ 1 + y) x
    rw [sumFn]
    split_ifs <;> lia))

lemma δ_zero_triangle :
    (pointed.{u} : SSet).δ 0 triangle = pointedGlue AlgebraShape.counitEdge (pointedOne _) :=
  Subtype.ext ((nerve.δ₀_mk₂_eq _ _).trans (functor_ext_one rfl rfl fun x ↦ by
    change x - 1 = sumFn 1 0 (fun y ↦ y - 1) (fun y ↦ y) x
    rw [sumFn]
    split_ifs <;> lia))

lemma δ_one_triangle : (pointed.{u} : SSet).δ 1 triangle = pointedOne _ :=
  Subtype.ext ((nerve.δ₁_mk₂_eq _ _).trans (functor_ext_one rfl rfl fun x ↦ by
    change (if x = 0 then 0 else x + 1) - 1 = x
    split_ifs <;> lia))

end MonadShape

end SSet
