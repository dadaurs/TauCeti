/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Presentable.RexStrictColimit
public import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Generation
import TauCeti.AlgebraicTopology.SimplicialSet.Join.ULift
import TauCeti.AlgebraicTopology.SimplicialSet.ShapeMarked.Replacement
import TauCeti.AlgebraicTopology.SimplicialSet.SmallTrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.SmallSimplices

/-!
# Functorial saturated replacements

Let `κ` be an uncountable regular cardinal, and consider simplicial sets with marked cocones of
`κ`-small shapes. The small object argument for the colimit cells gives a functorial replacement by
saturated objects, and a functorial factorization of morphisms into a monomorphism followed by a
trivial fibration through which saturated objects are obtained from saturated objects. Both
constructions preserve `κ`-filtered colimits.

## Main results

* `SSet.exists_saturated_replacement`: the replacement.
* `SSet.exists_saturated_factorization`: the factorization.

## References

* J. Lurie, *Higher Topos Theory*, §5.3.6 and Proposition A.1.2.5.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial Opposite SSet.modelCategoryQuillen

universe w u

namespace SSet

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] {ι : Type w} {K : ι → SSet.{max w u}}
  {T : ι → SSet.{w}} (e : ∀ i, join (K i) Δ[0] ≅ uliftFunctor.{u}.obj (T i))
  (hκ : Cardinal.aleph0 < κ) (hK : IsCardinalShapeFamily κ K)

/-- An object has the extension property for the colimit cells. -/
@[expose]
def HasColimitExtensions (A : ShapeMarked T) : Prop :=
  ∀ z (g : colimitCellSrc K z ⟶ (ShapeMarked.uliftFunctor.{w, u} e).obj A),
    ∃ l, colimitCellMap K z ≫ l = g

omit [Fact κ.IsRegular] in
variable {e} in
lemma HasColimitExtensions.saturated {A : ShapeMarked T} (hA : HasColimitExtensions e A) :
    saturated e A :=
  isSaturated_of_exists_extension _ hA

omit [Fact κ.IsRegular] in
include hκ in
private lemma hasCardinalLT_label_colimitCellSrc (z : ColimitCell ι) :
    HasCardinalLT (Σ i, (colimitCellSrc K z).Label i) κ :=
  have := subsingleton_label_colimitCellSrc (K := K) z
  hasCardinalLT_of_finite _ κ hκ.le

omit [Fact κ.IsRegular] in
include hκ in
private lemma hasCardinalLT_label_colimitCellTgt (z : ColimitCell ι) :
    HasCardinalLT (Σ i, (colimitCellTgt K z).Label i) κ :=
  have := subsingleton_label_colimitCellTgt (K := K) z
  hasCardinalLT_of_finite _ κ hκ.le

/-- A morphism that lifts against all the morphisms against which a family of monomorphisms lifts
is a monomorphism. -/
lemma mono_uliftFunctor_map_right {Z : Type*}
    {X Y : Z → ShapeMarked fun i ↦ join (K i) Δ[0]} (f : ∀ z, X z ⟶ Y z)
    (hf : ∀ z, Mono (f z).right) {A B : ShapeMarked T} (i : A ⟶ B)
    (hi : ∀ ⦃M N : ShapeMarked fun i ↦ join (K i) Δ[0]⦄ (q : M ⟶ N),
      (∀ z, HasLiftingProperty (f z) q) →
        HasLiftingProperty ((ShapeMarked.uliftFunctor.{w, u} e).map i) q) :
    Mono (uliftFunctor.{u}.map i.right) := by
  obtain ⟨E, j, r, hj, -, hr⟩ :=
    exists_mono_rlp_uliftFunctor_map.{w, u} (terminal.from A.right)
  let U := ShapeMarked.uliftFunctor.{w, u} e
  let C (X : SSet.{w}) : ShapeMarked fun i ↦ join (K i) Δ[0] :=
    ShapeMarked.cofree _ (uliftFunctor.{u}.obj X)
  let q : C E ⟶ C (⊤_ _) := ShapeMarked.cofreeLift (uliftFunctor.{u}.map r)
  let t : U.obj A ⟶ C E := ShapeMarked.cofreeLift (uliftFunctor.{u}.map j)
  let b : U.obj B ⟶ C (⊤_ _) :=
    ShapeMarked.cofreeLift (uliftFunctor.{u}.map (terminal.from B.right))
  have := hi q fun z ↦
    have : HasLiftingProperty (f z).right (uliftFunctor.{u}.map r) := hr _ (hf z)
    ShapeMarked.hasLiftingProperty_cofreeLift _ _
  have w : uliftFunctor.{u}.map j ≫ uliftFunctor.{u}.map r =
      uliftFunctor.{u}.map i.right ≫ uliftFunctor.{u}.map (terminal.from B.right) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (Subsingleton.elim _ _)
  have sq : CommSq t (U.map i) q b := ⟨ShapeMarked.cofree_hom_ext w⟩
  have h : uliftFunctor.{u}.map i.right ≫ sq.lift.right = uliftFunctor.{u}.map j :=
    congrArg (·.right) sq.fac_left
  have : Mono (uliftFunctor.{u}.map i.right ≫ sq.lift.right) := h ▸ SSet.mono_uliftFunctor_map j
  exact mono_of_mono _ sq.lift.right

/-- A morphism that lifts against all the morphisms against which a family of morphisms that are
injective on labels lifts is injective on labels. -/
private lemma injective_label_of_lift {Z : Type*}
    {X Y : Z → ShapeMarked fun i ↦ join (K i) Δ[0]} (f : ∀ z, X z ⟶ Y z)
    (hf : ∀ z i, Function.Injective ((f z).left.app ⟨i⟩ : (X z).Label i → (Y z).Label i))
    {A B : ShapeMarked T} (a : A ⟶ B)
    (ha : ∀ ⦃M N : ShapeMarked fun i ↦ join (K i) Δ[0]⦄ (q : M ⟶ N),
      (∀ z, HasLiftingProperty (f z) q) →
        HasLiftingProperty ((ShapeMarked.uliftFunctor.{w, u} e).map a) q) (i : ι) :
    Function.Injective (a.left.app ⟨i⟩ : A.Label i → B.Label i) := by
  let U := ShapeMarked.uliftFunctor.{w, u} e
  let C (L : ι → Type (max w u)) : ShapeMarked fun i ↦ join (K i) Δ[0] :=
    .mk (⊤_ _) L fun _ _ ↦ terminal.from _
  let E := C fun i ↦ Option ((U.obj A).Label i)
  let P := C fun _ ↦ PUnit
  have hC {M : ShapeMarked fun i ↦ join (K i) Δ[0]} {L : ι → Type (max w u)} {g h : M ⟶ C L}
      (H : ∀ i (m : M.Label i), g.left.app ⟨i⟩ m = h.left.app ⟨i⟩ m) : g = h :=
    ShapeMarked.hom_ext (terminal.hom_ext _ _) H
  let q : E ⟶ P := ShapeMarked.homMk (𝟙 _) (fun _ _ ↦ PUnit.unit) fun _ _ ↦ terminal.hom_ext _ _
  let t : U.obj A ⟶ E := ShapeMarked.homMk (terminal.from _) (fun _ ↦ some)
    fun _ _ ↦ terminal.hom_ext _ _
  let b : U.obj B ⟶ P := ShapeMarked.homMk (terminal.from _) (fun _ _ ↦ PUnit.unit)
    fun _ _ ↦ terminal.hom_ext _ _
  have := ha q fun z ↦ ⟨fun {s r} sq ↦ by
    classical
    let l : Y z ⟶ E := ShapeMarked.homMk (terminal.from _)
      (fun i y ↦ if h : ∃ x : (X z).Label i, (f z).left.app ⟨i⟩ x = y then
        s.left.app ⟨i⟩ h.choose else none) fun _ _ ↦ terminal.hom_ext _ _
    refine ⟨⟨l, hC fun i x ↦ ?_, hC fun _ _ ↦ rfl⟩⟩
    have h : ∃ x' : (X z).Label i, (f z).left.app ⟨i⟩ x' = (f z).left.app ⟨i⟩ x := ⟨x, rfl⟩
    exact (dite_eq_left h).trans (congrArg (s.left.app ⟨i⟩) (hf z i h.choose_spec))⟩
  have sq : CommSq t (U.map a) q b := ⟨hC fun _ _ ↦ rfl⟩
  intro x y hxy
  have h (x : A.Label i) : sq.lift.left.app ⟨i⟩ (ULift.up (a.left.app ⟨i⟩ x)) =
      some (ULift.up x) :=
    congrArg (fun g ↦ g.left.app ⟨i⟩ (ULift.up x)) sq.fac_left
  have h' := (h x).symm.trans ((congrArg (fun z ↦ sq.lift.left.app ⟨i⟩ (ULift.up z)) hxy).trans
    (h y))
  exact ULift.up_injective (Option.some_injective _ h')

lemma isMono_colimitCellMap (z : ColimitCell ι) : ShapeMarked.IsMono (colimitCellMap K z) where
  mono_right := mono_colimitCellMap_right K z
  injective_label i := by
    have := subsingleton_label_colimitCellSrc (K := K) z
    have := (sigma_mk_injective (β := fun i ↦ (colimitCellSrc K z).Label i) (i := i)).subsingleton
    exact Function.injective_of_subsingleton _

/-- A morphism that lifts against all the morphisms against which a family of monomorphisms lifts
is a monomorphism, also on labels. -/
lemma isMono_of_lift {Z : Type*}
    {X Y : Z → ShapeMarked fun i ↦ join (K i) Δ[0]} (f : ∀ z, X z ⟶ Y z)
    (hf : ∀ z, ShapeMarked.IsMono (f z)) {A B : ShapeMarked T} (a : A ⟶ B)
    (ha : ∀ ⦃M N : ShapeMarked fun i ↦ join (K i) Δ[0]⦄ (q : M ⟶ N),
      (∀ z, HasLiftingProperty (f z) q) →
        HasLiftingProperty ((ShapeMarked.uliftFunctor.{w, u} e).map a) q) :
    ShapeMarked.IsMono a where
  mono_right :=
    have := mono_uliftFunctor_map_right e f (fun z ↦ (hf z).mono_right) a ha
    uliftFunctor.{u}.mono_of_mono_map this
  injective_label := injective_label_of_lift e f (fun z ↦ (hf z).injective_label) a ha

variable {e} in
/-- Cellular morphisms are monomorphisms. -/
lemma IsColimitCellular.isMono {A B : ShapeMarked T} {q : A ⟶ B} (hq : IsColimitCellular e q) :
    ShapeMarked.IsMono q :=
  isMono_of_lift e (colimitCellMap K) isMono_colimitCellMap q hq

include hκ hK

include e in
/-- The models of the shapes in the smaller universe are `κ`-presentable. -/
lemma isCardinalPresentable_shape (i : ι) : IsCardinalPresentable (T i) κ :=
  (isCardinalPresentable_iff hκ _).2 ((hasCardinalLT_N_uliftFunctor_iff.{w, w, u} hκ _).1
    ((hasCardinalLT_N_iff_of_iso (e i)).1 (hasCardinalLT_N_join (hK.hasCardinalLT i)
      (hasCardinalLT_of_finite _ κ hκ.le))))

/-- The colimit cells have models between `κ`-presentable objects in the smaller universe. -/
theorem exists_arrow_iso_colimitCellMap (z : ColimitCell ι) :
    ∃ (A B : ShapeMarked T) (g : A ⟶ B), IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ ∧
      Nonempty (CategoryTheory.Arrow.mk ((ShapeMarked.uliftFunctor.{w, u} e).map g) ≅
        CategoryTheory.Arrow.mk (colimitCellMap K z)) :=
  have := hK.small
  have := isCardinalPresentable_shape e hκ hK
  ShapeMarked.exists_arrow_iso_of_hasCardinalLT e hκ _
    (hasCardinalLT_N_colimitCellSrc hK.hasCardinalLT z) (hasCardinalLT_label_colimitCellSrc hκ z)
    (hasCardinalLT_N_colimitCellTgt hK.hasCardinalLT z) (hasCardinalLT_label_colimitCellTgt hκ z)

/-- **Functorial saturated replacement.** -/
theorem exists_saturated_replacement :
    ∃ (R : ShapeMarked T ⥤ ShapeMarked T) (η : 𝟭 _ ⟶ R),
      (∀ A, HasColimitExtensions e (R.obj A)) ∧ (∀ A, IsColimitCellular e (η.app A)) ∧
      ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
        PreservesColimitsOfShape J R := by
  have := hK.small
  have := isCardinalPresentable_shape e hκ hK
  obtain ⟨R, η, h₁, h₂, h₃⟩ := ShapeMarked.exists_functorial_replacement e (colimitCellMap K) hκ
    (hasCardinalLT_N_colimitCellSrc hK.hasCardinalLT) (hasCardinalLT_label_colimitCellSrc hκ)
    (hasCardinalLT_N_colimitCellTgt hK.hasCardinalLT) (hasCardinalLT_label_colimitCellTgt hκ)
  exact ⟨R, η, h₁, h₂, h₃⟩

/-- **Functorial factorization through saturated objects.** -/
theorem exists_saturated_factorization :
    ∃ (F : Arrow (ShapeMarked T) ⥤ ShapeMarked T) (i : Arrow.leftFunc ⟶ F)
      (p : F ⟶ Arrow.rightFunc), i ≫ p = Arrow.leftToRight ∧
      (∀ φ, HasColimitExtensions e φ.right → HasColimitExtensions e (F.obj φ)) ∧
      (∀ φ, (monomorphisms SSet).rlp (uliftFunctor.{u}.map (p.app φ).right)) ∧
      (∀ φ, ShapeMarked.IsMono (i.app φ)) ∧
      ∀ (J : Type w) [SmallCategory J] [CategoryTheory.IsCardinalFiltered J κ],
        PreservesColimitsOfShape J F := by
  have := hK.small
  have := isCardinalPresentable_shape e hκ hK
  let S : ColimitCell ι ⊕ ULift.{w} ℕ → ShapeMarked fun i ↦ join (K i) Δ[0] :=
    Sum.elim (colimitCellSrc K) fun n ↦ .unmarked _ ∂Δ[n.down]
  let S' : ColimitCell ι ⊕ ULift.{w} ℕ → ShapeMarked fun i ↦ join (K i) Δ[0] :=
    Sum.elim (colimitCellTgt K) fun n ↦ .unmarked _ Δ[n.down]
  let f : ∀ z, S z ⟶ S' z := fun z ↦ match z with
    | .inl z => colimitCellMap K z
    | .inr n => ShapeMarked.unmarkedDesc (A := .unmarked _ _) ∂Δ[n.down].ι
  have hΔ (n : ℕ) := small_sigma_stdSimplex.{w, max w u} n
  have hΔ' (n : ℕ) := small_sigma_subcomplex.{w} (∂Δ[n] : (Δ[n] : SSet.{max w u}).Subcomplex)
  have hS (z) : Small.{w} (Σ n : ℕ, (S z).right _⦋n⦌) := match z with
    | .inl z => small_sigma_colimitCellSrc K z
    | .inr n => hΔ' n.down
  have hS' (z) : Small.{w} (Σ n : ℕ, (S' z).right _⦋n⦌) := match z with
    | .inl z => small_sigma_colimitCellTgt K z
    | .inr n => hΔ n.down
  have hu (X : SSet.{max w u}) (i : ι) :
      Small.{w} ((ShapeMarked.unmarked (fun i ↦ join (K i) Δ[0]) X).Label i) :=
    small_of_injective
      (Function.injective_of_subsingleton (fun x ↦ (isEmptyElim x : PEmpty.{w + 1})))
  have hu' (X : SSet.{max w u}) : HasCardinalLT
      (Σ i, (ShapeMarked.unmarked (fun i ↦ join (K i) Δ[0]) X).Label i) κ :=
    have : IsEmpty (Σ i, (ShapeMarked.unmarked (fun i ↦ join (K i) Δ[0]) X).Label i) :=
      ⟨fun x ↦ isEmptyElim x.2⟩
    hasCardinalLT_of_finite _ κ hκ.le
  have hm (n : ℕ) : Mono (Subcomplex.ι (∂Δ[n] : (Δ[n] : SSet.{max w u}).Subcomplex)) :=
    inferInstance
  have hN (n : ℕ) : HasCardinalLT (Δ[n] : SSet.{max w u}).N κ := hasCardinalLT_of_finite _ κ hκ.le
  have hN' (n : ℕ) :
      HasCardinalLT ((∂Δ[n] : (Δ[n] : SSet.{max w u}).Subcomplex) : SSet.{max w u}).N κ :=
    hasCardinalLT_N_of_mono (Subcomplex.ι ∂Δ[n]) (hN n)
  have hL (z i) : Small.{w} ((S z).Label i) := match z with
    | .inl z => small_label_colimitCellSrc K z i
    | .inr n => hu _ i
  have hL' (z i) : Small.{w} ((S' z).Label i) := match z with
    | .inl z => small_label_colimitCellTgt K z i
    | .inr n => hu _ i
  obtain ⟨F, i, p, hip, h₁, h₂, h₃⟩ := ShapeMarked.exists_functorial_factorization e f hκ
    (fun z ↦ match z with
      | .inl z => hasCardinalLT_N_colimitCellSrc hK.hasCardinalLT z
      | .inr n => hN' n.down)
    (fun z ↦ match z with
      | .inl z => hasCardinalLT_label_colimitCellSrc hκ z
      | .inr n => hu' _)
    (fun z ↦ match z with
      | .inl z => hasCardinalLT_N_colimitCellTgt hK.hasCardinalLT z
      | .inr n => hN _)
    (fun z ↦ match z with
      | .inl z => hasCardinalLT_label_colimitCellTgt hκ z
      | .inr n => hu' _)
  let U := ShapeMarked.uliftFunctor.{w, u} e
  refine ⟨F, i, p, hip, fun φ hφ z g ↦ ?_, fun φ ↦ ?_, fun φ ↦ ?_, h₃⟩
  · obtain ⟨l, hl⟩ := hφ z (g ≫ U.map (p.app φ))
    have sq : CommSq g (colimitCellMap K z) (U.map (p.app φ)) l := ⟨hl.symm⟩
    have : HasLiftingProperty (colimitCellMap K z) (U.map (p.app φ)) := h₁ φ (.inl z)
    exact ⟨sq.lift, sq.fac_left⟩
  · rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (ShapeMarked.hasLiftingProperty_unmarkedDesc_iff _ _).1 (h₁ φ (.inr ⟨n⟩))
  · exact isMono_of_lift e f (fun z ↦ match z with
      | .inl z => isMono_colimitCellMap z
      | .inr n => ⟨hm n.down, fun i x ↦ isEmptyElim (show (ShapeMarked.unmarked
        (fun i ↦ join (K i) Δ[0]) ∂Δ[n.down]).Label i from x)⟩)
      _ fun M N q hq ↦ h₂ φ q hq

end SSet
