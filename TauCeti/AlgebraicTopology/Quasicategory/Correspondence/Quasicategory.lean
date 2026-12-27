/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Fill

/-!
# The ∞-category of correspondences

For a geometric setup `(C, E)` on a quasicategory `C`, the simplicial set `corr C E` is a
quasicategory. A map from an inner horn of dimension at least three to `corr C E` is an
admissible diagram on the twisted arrows of the horn. These embed in the poset of intervals,
with image the chains that omit an endpoint other than the index of the missing face, so the
extension theorem for partial interval diagrams applies. In dimension two the filler is the
composite of spans.

## References

* C. Heyer, L. Mann, *6-Functor Formalisms and Smooth Representations*, Proposition 2.2.9.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace SSet.corr

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {N : ℕ} {k : Fin (N + 1)}

/-- The twisted arrows of a horn, as chains of intervals. -/
def hornInclusion (k : Fin (N + 1)) :
    twistedArrow.obj (Λ[N, k] : SSet.{u}) ⟶ shape.obj ⦋N⦌ :=
  twistedArrow.map Λ[N, k].ι ≫ twistedArrowIso.hom.app ⦋N⦌

lemma hornInclusion_comp (g : shape.obj ⦋N⦌ ⟶ C) :
    hornInclusion k ≫ g = twistedArrow.map Λ[N, k].ι ≫ twistedArrowIso.hom.app ⦋N⦌ ≫ g :=
  Category.assoc _ _ _

instance : Mono (hornInclusion.{u} k) := by
  have : Mono (twistedArrow.map (Λ[N, k] : (Δ[N] : SSet.{u}).Subcomplex).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    exact (NatTrans.mono_iff_mono_app (Λ[N, k] : (Δ[N] : SSet.{u}).Subcomplex).ι).mp
      inferInstance _
  have : Mono (twistedArrowIso.{u}.hom.app ⦋N⦌) := inferInstance
  exact mono_comp _ _

/-- The twisted arrows of a horn are the chains of intervals which omit an endpoint other
than the index of the missing face. -/
lemma range_hornInclusion (k : Fin (N + 1)) :
    Subcomplex.range (hornInclusion.{u} k) = properIntervals.hornSupport k := by
  ext ⟨⟨n⟩⟩ s
  obtain ⟨g, rfl⟩ := (Double.chainEquiv (m := ⦋n⦌) (n := ⦋N⦌)).surjective s
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨r, hr, h⟩ := (mem_horn_iff_notMem_range (d := n + 1 + n) y.val k).mp y.property
    have e : y.val.down = g := Double.chainEquiv.injective hy
    refine ⟨r, hr, fun i ↦ ⟨fun hi ↦ h ⟨Double.lo ⦋n⦌ i, ?_⟩, fun hi ↦ h ⟨Double.hi ⦋n⦌ i, ?_⟩⟩⟩
    · exact (congrArg (fun q : Double.ord ⦋n⦌ ⟶ ⦋N⦌ ↦ q.toOrderHom (Double.lo ⦋n⦌ i)) e).trans hi
    · exact (congrArg (fun q : Double.ord ⦋n⦌ ⟶ ⦋N⦌ ↦ q.toOrderHom (Double.hi ⦋n⦌ i)) e).trans hi
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨stdSimplex.objEquiv.symm g,
      (mem_horn_iff_notMem_range (d := n + 1 + n) _ k).mpr ⟨r, hr, ?_⟩⟩, rfl⟩
    rintro ⟨i, hi⟩
    change Fin (n + 1 + (n + 1)) at i
    induction i using Fin.addCases with
    | left i => exact (h i).1 hi
    | right i =>
      refine (h i.rev).2 (Eq.trans ?_ hi)
      exact congrArg g.toOrderHom (congrArg (Fin.natAdd (n + 1)) (Fin.rev_rev i))

/-- The interval diagram of a simplex of a standard simplex is induced by the corresponding
monotone map. -/
private lemma inv_twistedArrow_hom {n m : SimplexCategory} (y : (stdSimplex.{u}.obj m).obj (op n)) :
    twistedArrowIso.inv.app n ≫ twistedArrow.map (yonedaEquiv.symm y) ≫
      twistedArrowIso.hom.app m = shape.map (stdSimplex.objEquiv y) := by
  have h : yonedaEquiv.symm y = stdSimplex.map (stdSimplex.objEquiv y) := by
    rw [Equiv.symm_apply_eq]
    exact stdSimplex.objEquiv.injective (Category.id_comp (stdSimplex.objEquiv y)).symm
  have e := twistedArrowIso.{u}.hom.naturality (stdSimplex.objEquiv y)
  rw [Functor.comp_map] at e
  rw [h, e, Iso.inv_hom_id_app_assoc]

/-- A map into the twisted arrows of a horn which factors through the intervals of a simplex
of the horn is evaluated by the diagram on that simplex. -/
lemma comp_eq_diagram (f : twistedArrow.obj (Λ[N, k] : SSet.{u}) ⟶ C)
    {n : SimplexCategory} {K : SSet.{u}} (x : (Λ[N, k] : SSet.{u}).obj (op n))
    (w : K ⟶ shape.obj n) (s : K ⟶ twistedArrow.obj (Λ[N, k] : SSet.{u}))
    (h : s ≫ hornInclusion k = w ≫ shape.map (stdSimplex.objEquiv x.val)) :
    s ≫ f = w ≫ diagram f x := by
  have e : s = w ≫ twistedArrowIso.inv.app n ≫ twistedArrow.map (yonedaEquiv.symm x) := by
    have hx : yonedaEquiv.symm x.val = yonedaEquiv.symm x ≫ Λ[N, k].ι :=
      (yonedaEquiv_symm_comp x Λ[N, k].ι).symm
    rw [← cancel_mono (hornInclusion k), h, ← inv_twistedArrow_hom, hx, Functor.map_comp]
    simp only [hornInclusion, Category.assoc]
  rw [e, diagram, Category.assoc, Category.assoc]

/-- An admissible diagram on the twisted arrows of a horn is a valid partial interval
diagram. -/
lemma IsAdmissible.valid {f : twistedArrow.obj (Λ[N, k] : SSet.{u}) ⟶ C}
    (hf : IsAdmissible E f) : properIntervals.Valid E (hornInclusion k) f where
  mem i j l h e t ht := by
    let x : (Λ[N, k] : SSet.{u}).obj (op (Double.ord ⦋1⦌)) :=
      yonedaEquiv (X := twistedArrow.obj (Λ[N, k] : SSet.{u})) (n := ⦋1⦌) t
    have hx : Double.chain (stdSimplex.objEquiv x.val) =
        yonedaEquiv (properIntervals.step h e) := congrArg yonedaEquiv ht
    have hx₀ := congrArg (fun s ↦ OrderDual.ofDual (s.obj (0 : Fin 2)).down) hx
    have hx₁ := congrArg (fun s ↦ OrderDual.ofDual (s.obj (1 : Fin 2)).down) hx
    have a : (stdSimplex.objEquiv x.val).toOrderHom (0 : Fin 4) = i :=
      congrArg (fun I ↦ I.toProd.1) hx₀
    have b : (stdSimplex.objEquiv x.val).toOrderHom (1 : Fin 4) = j :=
      congrArg (fun I ↦ I.toProd.1) hx₁
    have c : (stdSimplex.objEquiv x.val).toOrderHom (3 : Fin 4) = l :=
      congrArg (fun I ↦ I.toProd.2) hx₀
    let w := horizontal.{u} (n := Double.ord ⦋1⦌)
      (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide)) (3 : Fin 4) (by decide)
    rw [comp_eq_diagram f x w t]
    · exact (hf _ x).mem _ _ _
    · refine ht.trans ?_
      refine nerve.hom_ext_of_preorder fun v ↦ ?_
      obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      apply ULift.ext
      apply OrderDual.ofDual.injective
      apply NonemptyInterval.toProd_injective
      fin_cases v
      · exact Prod.ext a.symm c.symm
      · exact Prod.ext b.symm c.symm
  square i j k' l h e g s hs := by
    let d : Δ[1] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}) := CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _)
    let x : (Λ[N, k] : SSet.{u}).obj (op (Double.ord ⦋1⦌)) :=
      yonedaEquiv (X := twistedArrow.obj (Λ[N, k] : SSet.{u})) (n := ⦋1⦌) (d ≫ s)
    have hx : Double.chain (stdSimplex.objEquiv x.val) =
        yonedaEquiv (d ≫ properIntervals.box h e g) :=
      congrArg (fun q ↦ yonedaEquiv (d ≫ q)) hs
    have hx₀ := congrArg (fun s ↦ OrderDual.ofDual (s.obj (0 : Fin 2)).down) hx
    have hx₁ := congrArg (fun s ↦ OrderDual.ofDual (s.obj (1 : Fin 2)).down) hx
    have a₀ : (stdSimplex.objEquiv x.val).toOrderHom (0 : Fin 4) = i :=
      congrArg (fun I ↦ I.toProd.1) hx₀
    have a₁ : (stdSimplex.objEquiv x.val).toOrderHom (1 : Fin 4) = j :=
      congrArg (fun I ↦ I.toProd.1) hx₁
    have a₂ : (stdSimplex.objEquiv x.val).toOrderHom (2 : Fin 4) = k' :=
      congrArg (fun I ↦ I.toProd.2) hx₁
    have a₃ : (stdSimplex.objEquiv x.val).toOrderHom (3 : Fin 4) = l :=
      congrArg (fun I ↦ I.toProd.2) hx₀
    let w := rect.{u} (n := Double.ord ⦋1⦌)
      (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide)
    rw [comp_eq_diagram f x w s]
    · exact (hf _ x).cartesian _ _ _
    · refine hs.trans ?_
      refine nerve.hom_ext_of_preorder fun v ↦ ?_
      obtain ⟨v₁, v₂⟩ := v
      obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
      obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
      apply ULift.ext
      apply OrderDual.ofDual.injective
      apply NonemptyInterval.toProd_injective
      fin_cases v₁ <;> fin_cases v₂
      · exact Prod.ext a₀.symm a₃.symm
      · exact Prod.ext a₀.symm a₂.symm
      · exact Prod.ext a₁.symm a₃.symm
      · exact Prod.ext a₁.symm a₂.symm

/-- A diagram on all the intervals is a simplex of correspondences if its coordinate edges are
admissible and its coordinate rectangles are Cartesian. -/
lemma isSimplex_of_cartesian {g : shape.obj ⦋N⦌ ⟶ C}
    (h : ∀ ⦃i j l : Fin (N + 1)⦄ (h : i ≤ j) (e : j ≤ l),
      yonedaEquiv (properIntervals.step h e ≫ g) ∈ E)
    (hg : properIntervals.Cartesian (α := Fin (N + 1)) g) : IsSimplex E g where
  mem a j e := by
    have ha : a.toOrderHom 0 ≤ a.toOrderHom 1 := a.toOrderHom.monotone (by decide)
    have : horizontal.{u} a j e = properIntervals.step (α := Fin (N + 1)) ha e := by
      refine nerve.hom_ext_of_preorder fun v ↦ ?_
      obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases v <;> rfl
    rw [this]
    exact h ha e
  cartesian a b e := by
    have ha : a.toOrderHom 0 ≤ a.toOrderHom 1 := a.toOrderHom.monotone (by decide)
    have hb : b.toOrderHom 0 ≤ b.toOrderHom 1 := b.toOrderHom.monotone (by decide)
    have : rect.{u} a b e = properIntervals.box (α := Fin (N + 1)) ha e hb := by
      refine nerve.hom_ext_of_preorder fun v ↦ ?_
      obtain ⟨v₁, v₂⟩ := v
      obtain ⟨v₁, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₁
      obtain ⟨v₂, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v₂
      fin_cases v₁ <;> fin_cases v₂ <;> rfl
    rw [this]
    exact hg ha e hb

lemma diagram_twistedArrowIso_hom_comp (g : shape.obj ⦋N⦌ ⟶ C) {m : SimplexCategory}
    (x : (Δ[N] : SSet.{u}).obj (op m)) :
    diagram (twistedArrowIso.hom.app ⦋N⦌ ≫ g) x = shape.map (stdSimplex.objEquiv x) ≫ g := by
  rw [← inv_twistedArrow_hom, diagram]
  rfl

/-- A simplex of correspondences gives an admissible diagram on the twisted arrows of the standard
simplex. -/
lemma IsSimplex.isAdmissible {g : shape.obj ⦋N⦌ ⟶ C} (hg : IsSimplex E g) :
    IsAdmissible E (twistedArrowIso.hom.app ⦋N⦌ ≫ g) := fun m x ↦ by
  rw [diagram_twistedArrowIso_hom_comp]
  exact hg.precomp _

/-- **Correspondences form an ∞-category.** For a geometric setup `(C, E)` on a quasicategory,
the simplicial set of correspondences is a quasicategory. -/
theorem quasicategory [Quasicategory C] (hE : IsGeometricSetup C E) :
    Quasicategory (corr C E) := by
  refine (quasicategory_iff_extension hE).mpr fun n i h₀ hₙ f hf ↦ ?_
  have : Nonempty (properIntervals.Interior i) := by
    have ne {r : ℕ} (hr : r < n + 4) (h : r ≠ 0) (h' : r ≠ n + 3) (hi : r ≠ i.val) :
        Nonempty (properIntervals.Interior i) :=
      ⟨⟨⟨r, hr⟩, fun e ↦ h (congrArg Fin.val e), fun e ↦ h' (congrArg Fin.val e),
        fun e ↦ hi (congrArg Fin.val e)⟩⟩
    by_cases h : i.val = 1
    · exact ne (r := 2) (by omega) (by omega) (by omega) (by omega)
    · exact ne (r := 1) (by omega) (by omega) (by omega) (by omega)
  have : Mono (Y := nerve (properIntervals.Poset (Fin (n + 3 + 1)))) (hornInclusion.{u} i) :=
    inferInstanceAs (Mono (hornInclusion.{u} i))
  obtain ⟨g, hg, hm, hc⟩ := hf.valid.exists_extension hE h₀.ne' hₙ.ne (range_hornInclusion i)
  refine ⟨twistedArrowIso.hom.app ⦋n + 3⦌ ≫ g, (isSimplex_of_cartesian hm hc).isAdmissible, ?_⟩
  rw [← hg]
  exact Category.assoc _ _ _

end SSet.corr
