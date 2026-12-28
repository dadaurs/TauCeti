/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import Mathlib.CategoryTheory.Comma.Over.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit

/-!
# Left fibrations over the nerve of a filtered category

Let `D` be a small filtered category. The nerve of `D` is the filtered colimit of the nerves of the
categories `D_{/x}`. So a simplicial set `E` over the nerve of `D` is the filtered colimit of the
parts `E_x = E ×_{N(D)} N(D_{/x})`. If `E` is a left fibration, then the fibre over `x` is weakly
equivalent to `E_x`, because the identity of `x` is a terminal object of `D_{/x}`.

Let `S` be a diagram of simplicial sets on `D` with colimit `S_∞`, and let `E_x ⟶ S x` be natural
maps whose restrictions to the fibres are weak homotopy equivalences. We conclude that the induced
map `E ⟶ S_∞` is a weak homotopy equivalence. This applies in particular when the maps `E_x ⟶ S x`
come from a strict transport of the part of `E` over `D_{/x}` to the fibre over `x`.

## Main definitions

* `SSet.overPart p`: the diagram of the `E_x`.
* `SSet.fiberToOverPart p x`: a map to the fibre over `x`, given by simplices constant at `x`.

## Main results

* `SSet.nonempty_isColimit_overPartCocone`: `E` is the colimit of the `E_x`.
* `SSet.isWeakHomotopyEquivalence_of_overPart`: the statement above.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 3.3.4.6, for the description of colimits of spaces by
  left fibrations.
-/

public section

open CategoryTheory Limits Simplicial Opposite

universe t

namespace SSet

variable {D : Type t} [SmallCategory D] {E : SSet.{t}} (p : E ⟶ nerve D)

private lemma composableArrows_over_ext {k : D} {n : ℕ} (F F' : ComposableArrows (Over k) n)
    (h : F ⋙ Over.forget k = F' ⋙ Over.forget k)
    (h' : (F.obj (Fin.last n)).hom =
      eqToHom (congrArg (fun G : ComposableArrows D n ↦ G.obj (Fin.last n)) h) ≫
        (F'.obj (Fin.last n)).hom) : F = F' := by
  have key (F : ComposableArrows (Over k) n) : ∃ (B : Fin (n + 1) ⥤ D)
      (s : B ⟶ (Functor.const _).obj k), F = Over.lift B s :=
    ⟨F ⋙ Over.forget k, { app i := (F.obj i).hom }, rfl⟩
  obtain ⟨B, s, rfl⟩ := key F
  obtain ⟨B', s', rfl⟩ := key F'
  obtain rfl : B = B' := h
  congr 1
  ext i
  have h₁ := s.naturality (homOfLE (Fin.le_last i))
  have h₂ := s'.naturality (homOfLE (Fin.le_last i))
  have h₃ : s.app (Fin.last n) = s'.app (Fin.last n) := h'.trans (Category.id_comp _)
  simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at h₁ h₂
  rw [← h₁, ← h₂, h₃]

/-- The part `E ×_{N(D)} N(D_{/x})` of a simplicial set `E` over the nerve of `D`, as a functor of
`x`. -/
noncomputable def overPart : D ⥤ SSet.{t} where
  obj x := pullback p (nerveMap (Over.forget x))
  map f := pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (Over.map f)) (by
    rw [pullback.condition, Category.assoc]
    rfl)
  map_id x := by
    refine pullback.hom_ext (by simp) ?_
    rw [pullback.lift_snd, Category.id_comp, Over.mapId_eq]
    exact Category.comp_id _
  map_comp f g := by
    refine pullback.hom_ext (by simp) ?_
    rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.assoc, Over.mapComp_eq]
    rfl

/-- The projection of `E ×_{N(D)} N(D_{/x})` to `E`. -/
noncomputable def overPartFst (x : D) : (overPart p).obj x ⟶ E := pullback.fst _ _

/-- The projection of `E ×_{N(D)} N(D_{/x})` to `N(D_{/x})`. -/
noncomputable def overPartSnd (x : D) : (overPart p).obj x ⟶ nerve (Over x) := pullback.snd _ _

lemma isPullback_overPart (x : D) :
    IsPullback (overPartFst p x) (overPartSnd p x) p (nerveMap (Over.forget x)) :=
  .of_hasPullback _ _

@[reassoc (attr := simp)]
lemma overPart_map_fst {x y : D} (f : x ⟶ y) :
    (overPart p).map f ≫ overPartFst p y = overPartFst p x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma overPart_map_snd {x y : D} (f : x ⟶ y) :
    (overPart p).map f ≫ overPartSnd p y = overPartSnd p x ≫ nerveMap (Over.map f) :=
  pullback.lift_snd _ _ _

/-- The cocone on the parts `E ×_{N(D)} N(D_{/x})` with cone point `E`. -/
@[expose, simps]
noncomputable def overPartCocone : Cocone (overPart p) where
  pt := E
  ι := { app := overPartFst p }

private lemma overPart_ext {x : D} {n : SimplexCategoryᵒᵖ} {a b : ((overPart p).obj x).obj n}
    (h₁ : (overPartFst p x).app n a = (overPartFst p x).app n b)
    (h₂ : (overPartSnd p x).app n a = (overPartSnd p x).app n b) : a = b :=
  Types.ext_of_isPullback ((isPullback_overPart p x).map ((evaluation _ _).obj n)) h₁ h₂

/-- **A simplicial set over the nerve of a filtered category is a filtered colimit** of its parts
over the nerves of the categories `D_{/x}`. -/
theorem nonempty_isColimit_overPartCocone [IsFiltered D] :
    Nonempty (IsColimit (overPartCocone p)) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun n ↦
    Types.FilteredColimit.isColimitOf _ _ (fun e ↦ ?_) fun x y a b hab ↦ ?_⟩
  · let B : Fin (n.unop.len + 1) ⥤ D := p.app n e
    let F : (nerve (Over (B.obj (Fin.last _)))).obj n := Over.lift B
      { app i := B.map (homOfLE (Fin.le_last i))
        naturality i j f := by
          rw [← B.map_comp]
          exact (Category.comp_id _).symm }
    obtain ⟨a, ha, -⟩ := Types.exists_of_isPullback
      ((isPullback_overPart p (B.obj (Fin.last _))).map ((evaluation _ _).obj n)) e F rfl
    exact ⟨_, a, ha.symm⟩
  · let F : ComposableArrows (Over x) n.unop.len := (overPartSnd p x).app n a
    let F' : ComposableArrows (Over y) n.unop.len := (overPartSnd p y).app n b
    have hF : F ⋙ Over.forget x = F' ⋙ Over.forget y := by
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_overPart p x).w n) a
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_overPart p y).w n) b
      exact h₁.symm.trans ((congrArg (p.app n) hab).trans h₂)
    let e := eqToHom (congrArg (fun G : ComposableArrows D n.unop.len ↦ G.obj (Fin.last _)) hF)
    let f := IsFiltered.leftToMax x y
    let g := IsFiltered.rightToMax x y
    let c := IsFiltered.coeqHom ((F.obj (Fin.last _)).hom ≫ f) (e ≫ (F'.obj (Fin.last _)).hom ≫ g)
    refine ⟨_, f ≫ c, g ≫ c, overPart_ext p ?_ ?_⟩
    · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (overPart_map_fst p (f ≫ c)) n) a
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (overPart_map_fst p (g ≫ c)) n) b
      exact h₁.trans (hab.trans h₂.symm)
    · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (overPart_map_snd p (f ≫ c)) n) a
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (overPart_map_snd p (g ≫ c)) n) b
      refine h₁.trans (.trans (composableArrows_over_ext (F ⋙ Over.map (f ≫ c))
        (F' ⋙ Over.map (g ≫ c)) hF ?_) h₂.symm)
      have := IsFiltered.coeq_condition ((F.obj (Fin.last _)).hom ≫ f)
        (e ≫ (F'.obj (Fin.last _)).hom ≫ g)
      refine (Category.assoc _ _ _).symm.trans (this.trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (e ≫ ·) (Category.assoc _ _ _))

private lemma const_mk_id_comp (x : D) :
    (const (nerveEquiv.symm (Over.mk (𝟙 x))) : E ⟶ nerve (Over x)) ≫ nerveMap (Over.forget x) =
      const (nerveEquiv.symm x) := by
  refine (const_comp _ _).trans (congrArg _ ?_)
  exact ComposableArrows.ext₀ rfl

/-- The map from the fibre of `E` over `x` to the part of `E` over `N(D_{/x})`, given by the
identity of `x`. -/
noncomputable def fiberToOverPart (x : D) :
    (fiber p (nerveEquiv.symm x) : SSet.{t}) ⟶ (overPart p).obj x :=
  (isPullback_overPart p x).lift (fiber p _).ι (const (nerveEquiv.symm (Over.mk (𝟙 x))))
    ((fiber.ι_comp p _).trans (const_mk_id_comp x).symm)

@[reassoc (attr := simp)]
lemma fiberToOverPart_fst (x : D) :
    fiberToOverPart p x ≫ overPartFst p x = (fiber p (nerveEquiv.symm x)).ι :=
  (isPullback_overPart p x).lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fiberToOverPart_snd (x : D) :
    fiberToOverPart p x ≫ overPartSnd p x = const (nerveEquiv.symm (Over.mk (𝟙 x))) :=
  (isPullback_overPart p x).lift_snd _ _ _

/-- The inclusion of the fibre over `x` of a left fibration into its part over `N(D_{/x})` is right
anodyne. -/
theorem rightAnodyneExtensions_fiberToOverPart [LeftFibration p] (x : D) :
    rightAnodyneExtensions (fiberToOverPart p x) := by
  let y : (nerve (Over x)) _⦋0⦌ := nerveEquiv.symm (Over.mk (𝟙 x))
  have hy : (nerve (Over x)).IsTerminalVertex y :=
    (nerve.isTerminalVertex_iff _).2 ⟨Over.mkIdTerminal⟩
  have : LeftFibration (overPartSnd p x) := .of_isPullback (isPullback_overPart p x)
  have sq : IsPullback (stdSimplex.isTerminalObj₀.from _) (fiberToOverPart p x)
      (const y : Δ[0] ⟶ _) (overPartSnd p x) := by
    refine .flip (.of_right ?_ ?_ (isPullback_overPart p x))
    · rw [fiberToOverPart_fst, const_mk_id_comp]
      exact fiber.isPullback p _
    · rw [fiberToOverPart_snd, comp_const]
  exact hy.rightAnodyneExtensions_const.of_isPullback sq

/-- **Filtered colimits of the fibres of a left fibration.** Let `E` be a left fibration over the
nerve of a filtered category `D`, let `S` be a diagram on `D` with colimit `c`, and let
`r x : E ×_{N(D)} N(D_{/x}) ⟶ S x` be natural maps whose restrictions to the fibres are weak
homotopy equivalences. Then the induced map from `E` to the colimit of `S` is a weak homotopy
equivalence. -/
theorem isWeakHomotopyEquivalence_of_overPart [IsFiltered D] [LeftFibration p] {S : D ⥤ SSet.{t}}
    {c : Cocone S} (hc : IsColimit c) (r : overPart p ⟶ S)
    (hr : ∀ x, IsWeakHomotopyEquivalence (fiberToOverPart p x ≫ r.app x)) (g : E ⟶ c.pt)
    (hg : ∀ x, overPartFst p x ≫ g = r.app x ≫ c.ι.app x) : IsWeakHomotopyEquivalence g := by
  have (x : D) : IsWeakHomotopyEquivalence (r.app x) := by
    have := anodyneExtensions.isWeakHomotopyEquivalence
      (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_fiberToOverPart p x))
    have := hr x
    exact .of_precomp (fiberToOverPart p x) _
  exact isWeakHomotopyEquivalence_of_isColimit (nonempty_isColimit_overPartCocone p).some hc r hg

end SSet
