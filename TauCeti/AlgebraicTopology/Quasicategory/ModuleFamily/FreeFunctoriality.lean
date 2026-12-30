/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.Functoriality
public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.UnitAlgebra
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.LiftComparison
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeAdjunct
import TauCeti.AlgebraicTopology.Quasicategory.Adjunction.RelativeBarrBeck
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Equivalence
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyRestriction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FreeExtensionDetection
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
import TauCeti.AlgebraicTopology.Quasicategory.LocallySmall.FunctorFamily

/-!
# Images of free modules

Let `T : C ⟶ D` be a symmetric monoidal functor and let `F` denote the free module functors. We
show that the canonical map `F T G ⟶ T F G` is an equivalence. We also compute the base change
of a free module along a map `B ⟶ B'` of commutative algebras if the unit map of `B'` is an
equivalence: the map from the generators to the underlying object of the base change is an
equivalence.

## Main results

* `SSet.CoCartesianFunctor.isEquivalence_adjunct_mapModuleFamily`: the first statement.
* `SSet.moduleFamily.isEquivalence_map_evalMod_of_free`: the second statement.

## References

* J. Lurie, *Higher Algebra*, Section 4.5.3.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed

namespace SSet

open HomotopyCategory moduleFamily

variable {X X' : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}} {q' : X' ⟶ nerve FinPointed.{u}}

private lemma toAlgebra_π (q : X ⟶ nerve FinPointed.{u}) :
    toAlgebra q ≫ π q (nullShape ⋙ linear.{u}) = π q (𝟭 _) :=
  (markedFamily.restr_ι_assoc _ _ (fun _ h ↦ h) _).trans (congrArg _ (ihomFamily.restr_π _ _))

private lemma restr_nullShape_π (q : X ⟶ nerve FinPointed.{u}) :
    restr q nullShape linear.{u} ≫ π q (nullShape ⋙ linear.{u}) = π q linear :=
  (markedFamily.restr_ι_assoc _ _ (fun _ h ↦ h) _).trans (congrArg _ (ihomFamily.restr_π _ _))

/-- **Symmetric monoidal functors preserve free modules.** The adjunct `F T G ⟶ T F G` of the image
of the unit `G ⟶ F G` is an equivalence. -/
theorem CoCartesianFunctor.isEquivalence_adjunct_mapModuleFamily [CoCartesianFibration q]
    [CoCartesianFibration q'] (T : CoCartesianFunctor q q') (c : UnitalCleavage q)
    (c' : UnitalCleavage q') (G : (moduleFamily q linear.{u}) _⦋0⦌)
    (η : Edge ((T.mapModuleFamily linear).app _ G) ((freeAdjunction c').right.app _
      ((T.mapModuleFamily (𝟭 _)).app _ ((freeAdjunction c).left.app _ G))))
    (hη : η.edge = (T.mapModuleFamily linear).app _ ((freeAdjunction c).unit.component G).edge)
    (φ : Edge ((freeAdjunction c').left.app _ ((T.mapModuleFamily linear).app _ G))
      ((T.mapModuleFamily (𝟭 _)).app _ ((freeAdjunction c).left.app _ G)))
    (hφ : homMk φ = homMk (η.map (freeAdjunction c').left) ≫
      homMk ((freeAdjunction c').counit.component _)) : φ.IsEquivalence := by
  have hi : InnerFibration q := inferInstance
  have hi' : InnerFibration q' := inferInstance
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have : X'.Quasicategory := quasicategory_of_innerFibration q'
  let R := linearAdjunction.{u}.nerveCoreflection
  let β := moduleShape (𝟭 MarkedFinPointed.{u})
  let L := freeAdjunction c
  let L' := freeAdjunction c'
  let N := L.left.app _ G
  let G₁ := (T.mapModuleFamily linear).app _ G
  let N₁ := (T.mapModuleFamily (𝟭 _)).app _ N
  have hL : L.left ≫ markedFamily.ι q _ _ = markedFamily.ι q _ _ ≫ R.freeFunctor c β :=
    freeAdjunction_left_ι c
  have hL' : L'.left ≫ markedFamily.ι q' _ _ = markedFamily.ι q' _ _ ≫ R.freeFunctor c' β :=
    freeAdjunction_left_ι c'
  have hR : L.right ≫ markedFamily.ι q _ _ =
      markedFamily.ι q _ _ ≫ ihomFamily.restr q (nerveMap linear.{u}) rfl :=
    (congrArg (· ≫ markedFamily.ι q _ _) (freeAdjunction_right c)).trans
      (markedFamily.restr_ι _ _ fun _ h ↦ h)
  have hR' : L'.right ≫ markedFamily.ι q' _ _ =
      markedFamily.ι q' _ _ ≫ ihomFamily.restr q' (nerveMap linear.{u}) rfl :=
    (congrArg (· ≫ markedFamily.ι q' _ _) (freeAdjunction_right c')).trans
      (markedFamily.restr_ι _ _ fun _ h ↦ h)
  -- The unit for `C`.
  let η₀ : Edge G.val ((ihomFamily.restr q (nerveMap linear.{u}) rfl).app _ N.val) :=
    .mk ((markedFamily.ι q _ _).app _ (L.unit.component G).edge)
      ((L.unit.component G).map (markedFamily.ι q _ _)).src_eq
      (((L.unit.component G).map (markedFamily.ι q _ _)).tgt_eq.trans
        (congrArg (fun f ↦ f.app (op ⦋0⦌) N) hR))
  obtain ⟨φ₀, hφ₀⟩ := homMk_surjective (homMk (η₀.map (R.freeFunctor c β)) ≫
    homMk ((R.freeCounit c β).component N.val))
  have hε (M) : (markedFamily.ι q _ _).app _ (L.counit.component M).edge =
      ((R.freeCounit c β).component M.val).edge := freeAdjunction_counit_component_edge c M
  have hε' (M) : (markedFamily.ι q' _ _).app _ (L'.counit.component M).edge =
      ((R.freeCounit c' β).component M.val).edge := freeAdjunction_counit_component_edge c' M
  have hφ₀' : φ₀.IsEquivalence := by
    have hz : IsIso (homMk ((L.unit.component G).map L.left) ≫ homMk (L.counit.component N)) :=
      L.zigzag_def G ▸ isIso_zigzag_freeAdjunction c G
    have hz' : IsIso (homMk (((L.unit.component G).map L.left).map (markedFamily.ι q _ _)) ≫
        homMk ((L.counit.component N).map (markedFamily.ι q _ _))) := by
      have h := Functor.map_isIso (mapHomotopyCategory (markedFamily.ι q _ _))
        (homMk ((L.unit.component G).map L.left) ≫ homMk (L.counit.component N))
      rw [Functor.map_comp] at h
      exact h
    refine (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).2
      (hφ₀ ▸ isIso_homMk_comp_homMk_of_edge_eq ?_ ?_ hz')
    · exact congrArg (fun f ↦ f.app (op ⦋1⦌) (L.unit.component G).edge) hL
    · exact hε N
  -- The unit for `D`.
  have hG₁ : G₁.val = (ihomFamily.postcomp _ T.hom T.hom_comp).app _ G.val :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) G) T.mapMarkedFamily_ι
  have hN₁ : N₁.val = (ihomFamily.postcomp β T.hom T.hom_comp).app _ N.val :=
    congrArg (fun f ↦ f.app (op ⦋0⦌) N) T.mapMarkedFamily_ι
  let η' : Edge ((ihomFamily.postcomp _ T.hom T.hom_comp).app _ G.val)
      ((ihomFamily.restr q' (nerveMap linear.{u}) rfl).app _
        ((ihomFamily.postcomp β T.hom T.hom_comp).app _ N.val)) :=
    .mk ((markedFamily.ι q' _ _).app _ η.edge)
      ((η.map (markedFamily.ι q' _ _)).src_eq.trans hG₁)
      ((η.map (markedFamily.ι q' _ _)).tgt_eq.trans
        ((congrArg (fun f ↦ f.app (op ⦋0⦌) N₁) hR').trans
          (congrArg ((ihomFamily.restr q' (nerveMap linear.{u}) rfl).app _) hN₁)))
  let φ' : Edge ((R.freeFunctor c' β).app _ ((ihomFamily.postcomp _ T.hom T.hom_comp).app _ G.val))
      ((ihomFamily.postcomp β T.hom T.hom_comp).app _ N.val) :=
    .mk ((markedFamily.ι q' _ _).app _ φ.edge)
      ((φ.map (markedFamily.ι q' _ _)).src_eq.trans
        ((congrArg (fun f ↦ f.app (op ⦋0⦌) G₁) hL').trans
          (congrArg ((R.freeFunctor c' β).app _) hG₁)))
      ((φ.map (markedFamily.ι q' _ _)).tgt_eq.trans hN₁)
  obtain ⟨τ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hφ.symm
  have hπ : (φ.map (π q' (𝟭 MarkedFinPointed.{u}))).IsEquivalence := by
    have hl : L'.left ≫ π q' (𝟭 MarkedFinPointed.{u}) = π q' linear := by
      rw [← toAlgebra_π, ← Category.assoc, L'.left_comp, restr_nullShape_π]
    have h₁ : (((L.unit.component G).map (π q linear.{u}))).IsEquivalence :=
      L.unit.isEquivalence_map_component (g := π q linear.{u}) (g' := π q linear.{u}) (by
        rw [← restr_nullShape_π, reassoc_of% L.unit_comp]) G
    have h₂ : (((L'.counit.component N₁).map (π q' (𝟭 _)))).IsEquivalence :=
      L'.counit.isEquivalence_map_component (g := π q' (𝟭 _)) (g' := π q' (𝟭 _)) (by
        rw [← toAlgebra_π, reassoc_of% L'.counit_comp]) N₁
    have h₃ : ((η.map L'.left).map (π q' (𝟭 _))).IsEquivalence := by
      refine h₁.of_edge_eq (.trans ?_ (congrArg (fun f ↦ f.app (op ⦋1⦌) η.edge) hl).symm)
      exact (congrArg (fun f ↦ f.app (op ⦋1⦌) (L.unit.component G).edge)
        T.mapMarkedFamily_π).symm.trans (congrArg ((π q' linear).app _) hη.symm)
    rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at h₂ h₃ ⊢
    rw [← homMk_comp_homMk (τ.map (π q' (𝟭 _)))]
    infer_instance
  have hφ' : homMk φ' = homMk (η'.map (R.freeFunctor c' β)) ≫ homMk ((R.freeCounit c' β).component
      ((ihomFamily.postcomp β T.hom T.hom_comp).app _ N.val)) := by
    refine (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := η'.map (R.freeFunctor c' β))
      (e₁₂ := (R.freeCounit c' β).component _) (e₀₂ := φ') (τ.map (markedFamily.ι q' _ _)).simplex
      ((Edge.CompStruct.d₂ _).trans ?_) ((Edge.CompStruct.d₀ _).trans ((hε' N₁).trans ?_))
        (Edge.CompStruct.d₁ _))).symm
    · exact congrArg (fun f ↦ f.app (op ⦋1⦌) η.edge) hL'
    · exact congrArg (fun M ↦ ((R.freeCounit c' β).component M).edge) hN₁
  have h₀ (x) := R.isEquivalence_adjunct_postcomp T η₀ φ₀ hφ₀ hφ₀' η'
    ((congrArg ((markedFamily.ι q' _ _).app _) hη).trans (congrArg (fun f ↦ f.app (op ⦋1⦌)
      (L.unit.component G).edge) T.mapMarkedFamily_ι)) φ' hφ' (hπ.of_edge_eq rfl) x
  refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ (π q' (𝟭 _))).2 ⟨?_, hπ⟩
  exact markedFamily.isCoCartesian_of_forall_evalAt φ fun k ↦
    ((h₀ k).isCoCartesian q').of_edge_eq rfl

namespace moduleFamily

/-- A shortcut: the general search first tries to derive this from other structures on `q`. -/
local instance (priority := high) coCartesianFibration_of_symmetricMonoidal
    [SymmetricMonoidal q] : CoCartesianFibration q :=
  SymmetricMonoidal.toCoCartesianFibration

/-- **Base change of free modules to a unit algebra.** Let `b : F G ⟶ M` be an equivalence and let
`h : M ⟶ N` be a coCartesian edge over a map of algebras which is given by an equivalence of finite
pointed sets. If the unit map of the algebra of `N` is an equivalence, then so is the composite of
the maps of underlying objects `G ⟶ M ⟶ N`. -/
theorem isEquivalence_map_evalMod_of_free [SymmetricMonoidal q] (c : UnitalCleavage q)
    [CoCartesianFibration (toAlgebra q)] {G : (moduleFamily q linear.{u}) _⦋0⦌}
    {M N : (moduleFamily q (𝟭 MarkedFinPointed.{u})) _⦋0⦌}
    (η : Edge G ((freeAdjunction c).right.app _ M)) (b : Edge ((freeAdjunction c).left.app _ G) M)
    (hb : homMk b = homMk (η.map (freeAdjunction c).left) ≫
      homMk ((freeAdjunction c).counit.component M)) (hb' : b.IsEquivalence)
    (h : Edge M N) (hh : h.IsCoCartesian (toAlgebra q))
    (hπ : (h.map (π q (𝟭 MarkedFinPointed.{u}))).IsEquivalence)
    (hu : ∀ G' : (moduleFamily q linear.{u}) _⦋0⦌, (restr q nullShape linear).app _ G' =
      (toAlgebra q).app _ N → (evalHom G' insertUnit).IsCoCartesian q)
    (r : Edge G ((freeAdjunction c).right.app _ N))
    (hr : homMk r = homMk η ≫ homMk (h.map (freeAdjunction c).right)) :
    (r.map (evalMod q)).IsEquivalence := by
  have hc : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have hi : InnerFibration q := hc.toInnerFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have hi₁ : InnerFibration (π q (𝟭 MarkedFinPointed.{u})) := markedFamily.innerFibration_ι_π q _ _
  have hi₂ : InnerFibration (π q linear.{u}) := markedFamily.innerFibration_ι_π q _ _
  have := quasicategory_of_innerFibration (π q (𝟭 MarkedFinPointed.{u}))
  have := quasicategory_of_innerFibration (π q linear.{u})
  let L := freeAdjunction c
  have hz := isIso_zigzag_freeAdjunction c
  have hL (G) := ConcreteCategory.congr_hom (NatTrans.congr_app L.left_comp (op ⦋0⦌)) G
  obtain ⟨k, hk⟩ := homMk_surjective (homMk b ≫ homMk h)
  obtain ⟨σ⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hk.symm
  have hkc : k.IsCoCartesian (toAlgebra q) := (hb'.isCoCartesian _).of_compStruct hh σ
  obtain ⟨G', ψ, hψ, hψe⟩ := exists_edge_restr_nullShape_eq q (G := G)
    (Edge.mk (k.map (toAlgebra q)).edge ((k.map (toAlgebra q)).src_eq.trans (hL G))
      (k.map (toAlgebra q)).tgt_eq)
  have hF := L.isCoCartesian_map hz (isCoCartesian_restr_nullShape q ψ hψ)
  obtain ⟨a, τ, hτ⟩ := hF.exists_compStruct k
    (hψe.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app L.left_comp _) ψ.edge).symm)
  have ha : a.IsEquivalence := hF.isEquivalence_of_map_compStruct hkc τ hτ
  have hG' : (restr q nullShape linear).app _ G' = (toAlgebra q).app _ N :=
    (ψ.map (restr q nullShape linear)).tgt_eq.symm.trans
      ((congrArg _ hψe).trans (k.map (toAlgebra q)).tgt_eq)
  obtain ⟨a', ha'⟩ := homMk_surjective (homMk (L.unit.component G') ≫ homMk (a.map L.right))
  have ha'' := (L.homMk_map_left_comp_counit_eq_iff hz a' a).2 ha'.symm
  -- The adjunct of `a` is an equivalence on the underlying objects.
  have h₀ := congrArg (fun f ↦ L.left.app (op ⦋0⦌) (f.app _ N)) (freeAdjunction_right c)
  have h₀' := congrArg (fun f ↦ f.app (op ⦋0⦌) N) (freeAdjunction_right c)
  let ε : Edge (L.left.app _ ((forgetAction q).app _ N)) N := (L.counit.component N).ofEq h₀ rfl
  have hε : ε.edge = (L.counit.component N).edge := Edge.ofEq_edge _ h₀ rfl
  let a'' : Edge G' ((forgetAction q).app _ N) := a'.ofEq rfl h₀'
  have hae : a''.edge = a'.edge := Edge.ofEq_edge _ rfl h₀'
  obtain ⟨τ'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 ha''
  have h₁ : (a'.map (evalMod q)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((isEquivalence_map_evalMod_iff c a'' a hε
      (.mk τ'.simplex (τ'.d₂.trans ?_) (τ'.d₀.trans hε.symm) τ'.d₁) (hu G' hG')).2 (ha.map _))
    · exact congrArg ((evalMod q).app _) hae
    · exact congrArg (L.left.app _) hae.symm
  have h₂ : (ψ.map (evalMod q)).IsEquivalence := by
    refine (Edge.isEquivalence_iff_isCoCartesian_and_isEquivalence_map _ q).2 ⟨hψ, ?_⟩
    have hk' : (k.map (π q (𝟭 MarkedFinPointed.{u}))).IsEquivalence := by
      rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at hπ ⊢
      have h' := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1
        (hb'.map (π q (𝟭 MarkedFinPointed.{u})))
      have h'' : homMk (k.map (π q (𝟭 MarkedFinPointed.{u}))) = homMk (b.map (π q (𝟭 _))) ≫
        homMk (h.map (π q (𝟭 _))) := (homMk_comp_homMk (σ.map _)).symm
      rw [h'']
      infer_instance
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 hk'
    refine .trans ?_ (congrArg (fun f ↦ f.app (op ⦋1⦌) ψ.edge) (evalMod_comp q)).symm
    refine (congrArg (fun f ↦ f.app (op ⦋1⦌) k.edge) (toAlgebra_π q)).symm.trans (.trans ?_
      (congrArg (fun f ↦ f.app (op ⦋1⦌) ψ.edge) (restr_nullShape_π q)))
    exact congrArg ((π q (nullShape ⋙ linear.{u})).app _) hψe.symm
  have h₃ : homMk r = homMk ψ ≫ homMk a' := by
    refine L.hom_ext_of_map_left_comp_counit hz ?_
    have e₁ : homMk (r.map L.left) = homMk (η.map L.left) ≫ homMk (h.map (L.right ≫ L.left)) :=
      (congrArg (mapHomotopyCategory L.left).map hr).trans (Functor.map_comp _ _ _)
    have e₂ : (mapHomotopyCategory L.left).map (homMk ψ ≫ homMk a') =
      homMk (ψ.map L.left) ≫ homMk (a'.map L.left) := Functor.map_comp _ _ _
    refine (congrArg (· ≫ homMk (L.counit.component N)) e₁).trans (.trans ?_
      (congrArg (· ≫ homMk (L.counit.component N)) e₂).symm)
    refine (Category.assoc _ _ _).trans (.trans ?_ (Category.assoc _ _ _).symm)
    refine .trans ?_ (congrArg (homMk (ψ.map L.left) ≫ ·) ha'').symm
    refine .trans ?_ (hk.symm.trans (homMk_comp_homMk τ).symm)
    refine .trans ?_ (congrArg (· ≫ homMk h) hb).symm
    refine .trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (L.counit.homMk_component_naturality h)
  have h₄ : homMk (r.map (evalMod q)) = homMk (ψ.map (evalMod q)) ≫ homMk (a'.map (evalMod q)) :=
    (congrArg (mapHomotopyCategory (evalMod q)).map h₃).trans (Functor.map_comp _ _ _)
  rw [Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk] at h₁ h₂ ⊢
  rw [h₄]
  infer_instance

end moduleFamily

end SSet
