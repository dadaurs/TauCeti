/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFamily
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal.FullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Cartesian.Composition
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Comparison
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.PushforwardMap
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorFullSubcategory
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.ExtendFibration

/-!
# Full subfamilies of families of symmetric monoidal `∞`-categories

Let `p : X ⟶ N(Fin_*) × S` be a coCartesian fibration with symmetric monoidal members
`q s : Y s ⟶ N(Fin_*)` for the objects `s` of `S`, and let `P s` be a property of the objects of
the underlying `∞`-category of `Y s`. If `P s` is closed under tensor products for all `s`, and the
transition functors preserve these properties, then the full subcategories of the members on the
objects with the property `P s` form a family of symmetric monoidal `∞`-categories over `S`.

## Main definitions

* `SSet.fullSubfamily a q P`

## Main results

* `SSet.fullSubfamily.isTensorFamily`

## References

* J. Lurie, *Higher Algebra*, Proposition 2.2.1.1.
-/

public section

universe w' u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial TauCeti
  SSet.SymmetricMonoidal

namespace SSet

variable {X S : SSet.{u}} {p : X ⟶ nerve FinPointed.{u} ⊗ S} {Y : S _⦋0⦌ → SSet.{u}}
  (a : ∀ s, Y s ⟶ X) (q : ∀ s, Y s ⟶ nerve FinPointed.{u})
  (P : ∀ s, (fiber (q s) (FinPointed.mk 1).vertex : SSet) _⦋0⦌ → Prop)

/-- The full subfamily of a family with members `q s` on the objects whose components have the
properties `P s`. -/
def fullSubfamily : X.Subcomplex :=
  X.fullEnhancedSubcategory fun x ↦ ∀ (s : S _⦋0⦌) (y : (Y s) _⦋0⦌), (a s).app _ y = x →
    y ∈ (fullSubcategory (q s) (P s)).obj (op ⦋0⦌)

namespace fullSubfamily

variable {a q}
  (sq : ∀ s, IsPullback (a s) (q s) p (CartesianMonoidalCategory.lift (𝟙 _) (const s)))

include sq in
private lemma app_app (s : S _⦋0⦌) (y : (Y s) _⦋0⦌) :
    p.app _ ((a s).app _ y) = ((q s).app _ y, s) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (sq s).w _) y).trans
    (lift_id_const_app_zero s ((q s).app _ y))

include sq in
/-- The objects of the subfamily in a member. -/
lemma app_mem_iff (s : S _⦋0⦌) (y : (Y s) _⦋0⦌) :
    (a s).app _ y ∈ (fullSubfamily a q P).obj (op ⦋0⦌) ↔
      y ∈ (fullSubcategory (q s) (P s)).obj (op ⦋0⦌) := by
  rw [fullSubfamily, mem_fullEnhancedSubcategory_obj_zero_iff]
  refine ⟨fun h ↦ h s y rfl, fun h s' y' e ↦ ?_⟩
  have h' := (app_app sq s' y').symm.trans ((congrArg (p.app _) e).trans (app_app sq s y))
  obtain rfl : s' = s := congrArg Prod.snd h'
  obtain rfl : y' = y := Types.ext_of_isPullback ((sq s').app _) e (congrArg Prod.fst h')
  exact h

include sq in
/-- **Members of the subfamily.** -/
theorem exists_isPullback (s : S _⦋0⦌) :
    ∃ b : (fullSubcategory (q s) (P s) : SSet) ⟶ fullSubfamily a q P,
      b ≫ (fullSubfamily a q P).ι = (fullSubcategory (q s) (P s)).ι ≫ a s ∧
      IsPullback b ((fullSubcategory (q s) (P s)).ι ≫ q s) ((fullSubfamily a q P).ι ≫ p)
        (CartesianMonoidalCategory.lift (𝟙 _) (const s)) := by
  have h : (fullSubfamily a q P).preimage (a s) = fullSubcategory (q s) (P s) := by
    rw [fullSubfamily, preimage_fullEnhancedSubcategory, fullSubcategory_eq_fullEnhancedSubcategory]
    congr 1
    funext y
    have h₁ := app_mem_iff P sq s y
    rw [fullSubfamily, mem_fullEnhancedSubcategory_obj_zero_iff] at h₁
    exact propext (h₁.trans (mem_fullSubcategory_obj_zero_iff y))
  have h' := (Subcomplex.isPullback_preimage (fullSubfamily a q P) (a s)).flip.paste_vert (sq s)
  rw [← h]
  exact ⟨_, (Subcomplex.isPullback_preimage (fullSubfamily a q P) (a s)).w.symm, h'⟩

instance : InnerFibration (fullSubfamily a q P).ι :=
  inferInstanceAs (InnerFibration (X.fullEnhancedSubcategory _).ι)

instance [InnerFibration p] : InnerFibration ((fullSubfamily a q P).ι ≫ p) :=
  ⟨innerFibrations.comp_mem _ _ (mem_innerFibrations _) (mem_innerFibrations p)⟩

variable [Quasicategory S] [CoCartesianFibration p]
  (hPT : ∀ s, IsTensorClosed (q s) (P s))
  (htr : ∀ ⦃s s' : S _⦋0⦌⦄ (y : (fiber (q s) (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (y' : (fiber (q s') (FinPointed.mk 1).vertex : SSet) _⦋0⦌)
    (g : Edge ((a s).app _ y.val) ((a s').app _ y'.val)), g.IsCoCartesian p →
      (fst _ _ : nerve FinPointed.{u} ⊗ S ⟶ _).app _ (g.map p).edge =
        (Edge.id (FinPointed.mk.{u} 1).vertex).edge → P s y → P s' y')

/-- CoCartesian edges over a composite factor. -/
private lemma exists_isCoCartesian_right {x w z : X _⦋0⦌} {g : Edge x w}
    (hg : g.IsCoCartesian p) {h : Edge x z} (hh : h.IsCoCartesian p)
    {b₀ b₁ b₂ : (nerve FinPointed.{u} ⊗ S : SSet) _⦋0⦌} {d₁ : Edge b₀ b₁} {d₂ : Edge b₁ b₂}
    {d : Edge b₀ b₂} (c : Edge.CompStruct d₁ d₂ d) (h₁ : (g.map p).edge = d₁.edge)
    (h₂ : (h.map p).edge = d.edge) :
    ∃ k : Edge w z, k.IsCoCartesian p ∧ (k.map p).edge = d₂.edge := by
  obtain ⟨k, c', hc'⟩ := Edge.exists_compStruct_of_exists_lift_horn_zero p c.simplex g h
    (c.d₂.trans h₁.symm) (c.d₁.trans h₂.symm) fun σ₀ hσ₀ hτ ↦ hg.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  refine ⟨k, hg.right_of_compStruct hh c', ?_⟩
  rw [Edge.map_edge, ← c'.d₀, δ_naturality_apply, hc', c.d₀]

include sq hPT htr in
/-- The subfamily is closed under coCartesian edges. -/
theorem mem_of_isCoCartesian {x y : X _⦋0⦌} (hx : x ∈ (fullSubfamily a q P).obj (op ⦋0⦌))
    (g : Edge x y) (hg : g.IsCoCartesian p) : y ∈ (fullSubfamily a q P).obj (op ⦋0⦌) := by
  have (s : S _⦋0⦌) : CoCartesianFibration (q s) := .of_isPullback (sq s)
  have hex (x : X _⦋0⦌) : ∃ s y, (a s).app _ y = x := by
    obtain ⟨y, hy, -⟩ := Types.exists_of_isPullback ((sq (p.app _ x).2).app (op ⦋0⦌)) x (p.app _ x).1
      (lift_id_const_app_zero _ _).symm
    exact ⟨_, y, hy⟩
  obtain ⟨s, x, rfl⟩ := hex x
  obtain ⟨s', y, rfl⟩ := hex y
  rw [app_mem_iff P sq] at hx ⊢
  refine (mem_fullSubcategory_obj_zero_iff y).2 fun z f hf hfi hz ↦ ?_
  obtain ⟨z, rfl⟩ : ∃ z' : (fiber (q s') (FinPointed.mk 1).vertex : SSet) _⦋0⦌, z'.val = z :=
    ⟨_, fiber.coe_basePoint _ hz⟩
  have : X.Quasicategory := quasicategory_of_innerFibration p
  have hf' := (Edge.isCoCartesian_iff_map_of_isPullback (sq s') f).1 hf
  obtain ⟨h, ⟨c⟩⟩ := Edge.exists_compStruct g (f.map (a s'))
  have hh := hg.of_compStruct hf' c
  have hz' : (p.app _ ((a s').app _ z.val)).1 = (FinPointed.mk 1).vertex :=
    (congrArg Prod.fst (app_app sq s' z.val)).trans hz
  -- Factor the coCartesian edge over an edge of the member at `s`.
  let d := h.map p
  let d' : Edge ((q s).app _ x) (FinPointed.mk 1).vertex :=
    .mk d.edge.1 ((congrArg Prod.fst d.src_eq).trans (congrArg Prod.fst (app_app sq s x)))
      ((congrArg Prod.fst d.tgt_eq).trans hz')
  obtain ⟨w, g', hg', hge⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := q s) d'
  have hw : (q s).app _ w = (FinPointed.mk 1).vertex := by
    rw [← (g'.map (q s)).tgt_eq, hge]
    exact d'.tgt_eq
  obtain ⟨w, rfl⟩ : ∃ w' : (fiber (q s) (FinPointed.mk 1).vertex : SSet) _⦋0⦌, w'.val = w :=
    ⟨_, fiber.coe_basePoint _ hw⟩
  have hPw := prop_of_mem_fullSubcategory ((hPT s).mem_of_isCoCartesian hx g' hg') hw
  have hge' : ((g'.map (a s)).map p).edge = (d.edge.1, S.σ 0 s) := by
    refine (g'.map_map_edge_of_comp_eq (sq s).w).trans ?_
    refine (Edge.map_edge _ _).trans (Prod.ext ?_ (const_app_one s ((q s).app _ g'.edge)))
    exact (Edge.map_edge _ _).symm.trans hge
  obtain ⟨k, hk, hke⟩ := exists_isCoCartesian_right
    ((Edge.isCoCartesian_iff_map_of_isPullback (sq s) g').1 hg') hh
    (d₁ := (d.map (fst _ _)).tensor (Edge.id _)) (d₂ := (Edge.id _).tensor (d.map (snd _ _)))
    (d := (d.map (fst _ _)).tensor (d.map (snd _ _)))
    ((Edge.CompStruct.compId _).tensor (Edge.CompStruct.idComp _)) (hge'.trans
      (congrArg (fun v ↦ (d.edge.1, S.σ 0 v)) (congrArg Prod.snd (app_app sq s x)).symm)) rfl
  have hP := htr w z k hk (by
    rw [hke]
    exact congrArg (fun v ↦ (Edge.id v).edge) hz')
    ((congrArg (P s) (Subtype.ext (fiber.coe_basePoint _ hw))).mp hPw)
  exact (congrArg (P s') (Subtype.ext (fiber.coe_basePoint _ hz))).mpr hP

section

variable {ι : Type w'} {K : ι → SSet.{u}} [∀ s, CoCartesianFibration (q s)]
  (hP : ∀ s, IsClosedUnderEquivalences (P s))
  (hK : ∀ s, PreservesColimitsOfShapes K
    ((fiber (q s) (FinPointed.mk 1).vertex : SSet).fullEnhancedSubcategory (P s)).ι)

omit [S.Quasicategory] [CoCartesianFibration p] in
include sq hP hK in
/-- The inclusions of the fibres over `⟨1⟩` preserve and reflect colimits. -/
private lemma isColimitCocone_comp_fiberMap_iff {x : (nerve FinPointed.{u} ⊗ S : SSet) _⦋0⦌}
    (hx : x.1 = (FinPointed.mk 1).vertex) {i : ι}
    (φ : join (K i) Δ[0] ⟶ (fiber ((fullSubfamily a q P).ι ≫ p) x : SSet)) :
    IsColimitCocone (φ ≫ fiber.map (fullSubfamily a q P).ι rfl x) ↔ IsColimitCocone φ := by
  obtain ⟨b, hb, sqb⟩ := exists_isPullback P sq x.2
  have hx' : (CartesianMonoidalCategory.lift (𝟙 (nerve FinPointed.{u})) (const x.2)).app _
      (FinPointed.mk 1).vertex = x :=
    (lift_id_const_app_zero _ _).trans (Prod.ext hx.symm rfl)
  let I := fiber.isoOfIsPullbackOfEq sqb hx'
  let J := fiber.isoOfIsPullbackOfEq (sq x.2) hx'
  have h : I.hom ≫ fiber.map (fullSubfamily a q P).ι rfl x =
      fiber.map (fullSubcategory (q x.2) (P x.2)).ι rfl _ ≫ J.hom := by
    rw [← cancel_mono (fiber p x).ι, Category.assoc, Category.assoc, fiber.map_ι,
      fiber.isoOfIsPullbackOfEq_hom_ι_assoc, fiber.isoOfIsPullbackOfEq_hom_ι, hb,
      fiber.map_ι_assoc]
  have h' : φ ≫ fiber.map (fullSubfamily a q P).ι rfl x =
      ((φ ≫ I.inv) ≫ fiber.map (fullSubcategory (q x.2) (P x.2)).ι rfl _) ≫ J.hom := by
    rw [Category.assoc, ← h, Category.assoc, I.inv_hom_id_assoc]
  rw [h', isColimitCocone_comp_iff_of_isIso, SSet.isColimitCocone_comp_fiberMap_iff (hP _) (hK _),
    isColimitCocone_comp_iff_of_isIso]

include sq hPT htr hP hK in
/-- **Full subfamilies.** -/
theorem isTensorFamily (hq : ∀ s, SymmetricMonoidal (q s))
    (hKq : ∀ s, PreservesTensorColimits K (q s))
    (hKp : ∀ {x y : (nerve FinPointed.{u} ⊗ S : SSet) _⦋0⦌} (e : Edge x y),
      (fst _ _ : nerve FinPointed.{u} ⊗ S ⟶ _).app _ e.edge =
        (Edge.id (FinPointed.mk.{u} 1).vertex).edge → ∀ F : CoCartesianTransport p e,
          PreservesColimitsOfShapes K F.functor) :
    IsTensorFamily K ((fullSubfamily a q P).ι ≫ p) where
  coCartesianFibration := ⟨fun {x t} e ↦ by
    obtain ⟨z, g, hg, hge⟩ :=
      CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x.val) e
    obtain ⟨y, f, hf, hfq, -⟩ := hg.exists_lift_fullEnhancedSubcategory
      ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
        (mem_of_isCoCartesian P sq hPT htr x.property g hg))
    exact ⟨y, f, hf, hfq.trans hge⟩⟩
  exists_member s := by
    obtain ⟨b, -, h⟩ := exists_isPullback P sq s
    have := hq s
    exact ⟨_, b, _, h, (hPT s).symmetricMonoidal, (hKq s).fullSubcategory (hP s) (hPT s) (hK s)⟩
  preservesColimitsOfShapes {x y} e he F := by
    have : X.Quasicategory := quasicategory_of_innerFibration p
    obtain ⟨F'⟩ := CoCartesianFibration.exists_transport p e
    have h : EquivalentFunctors (F.functor ≫ fiber.map (fullSubfamily a q P).ι rfl y)
        (fiber.map (fullSubfamily a q P).ι rfl x ≫ F'.functor) := by
      refine EquivalentFunctors.iff_exists_edge.2 (F.exists_isEquivalence_fiberMap F' _ rfl
        fun x' y' g hg _ ↦ ?_)
      obtain ⟨z, g', hg', hge⟩ :=
        CoCartesianFibration.exists_isCoCartesian_lift (p := p) (x := x'.val)
          (g.map ((fullSubfamily a q P).ι ≫ p))
      exact Edge.IsCoCartesian.map_fullEnhancedSubcategory_ι hg hg'
        ((mem_fullEnhancedSubcategory_obj_zero_iff _ _).1
          (mem_of_isCoCartesian P sq hPT htr x'.property g' hg')) hge
    have hx : x.1 = (FinPointed.mk 1).vertex := by
      refine (congrArg Prod.fst e.src_eq).symm.trans ?_
      exact (congrArg (SimplicialObject.δ (nerve FinPointed.{u}) 1) he).trans (Edge.id _).src_eq
    have hy : y.1 = (FinPointed.mk 1).vertex := by
      refine (congrArg Prod.fst e.tgt_eq).symm.trans ?_
      exact (congrArg (SimplicialObject.δ (nerve FinPointed.{u}) 0) he).trans (Edge.id _).tgt_eq
    intro i φ hφ
    refine (isColimitCocone_comp_fiberMap_iff P sq hP hK hy _).1 ?_
    have h' := hKp e he F' i _ ((isColimitCocone_comp_fiberMap_iff P sq hP hK hx φ).2 hφ)
    rw [Category.assoc] at h' ⊢
    exact (h.comp_left φ).isColimitCocone_iff.2 h'

end

end fullSubfamily

end SSet
