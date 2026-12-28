/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.RightMappingSpace
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Homotopy
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Extension
public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Fill

/-!
# The quasicategory of correspondences

The right twisted arrows of a horn form exactly the union of the interval
faces omitting a label other than the missing index. Its admissibility tests
are those of the interval extension theorem. This gives all higher inner
horn fillers and, together with the direct two-dimensional construction,
the quasicategory theorem.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace SSet.corr

open properIntervals

variable {C : SSet.{u}} {E : Set (C _⦋1⦌)} {n : ℕ} {k : Fin (n + 1)}

/-- Identify the twisted arrows of the horn as a subobject of the interval nerve. -/
def hornInclusion (k : Fin (n + 1)) :
    twistedArrow.obj Λ[n, k] ⟶ nerve (Poset.{u} (Fin (n + 1))) :=
  twistedArrow.map Λ[n, k].ι ≫ twistedArrowIso.hom.app ⦋n⦌

instance mono_hornInclusion (k : Fin (n + 1)) : Mono (hornInclusion.{u} k) := by
  have : Mono (twistedArrow.{u}.map Λ[n, k].ι) := by
    have (m : SimplexCategoryᵒᵖ) : Mono ((twistedArrow.{u}.map Λ[n, k].ι).app m) := by
      change Mono (Λ[n, k].ι.app (op (Double.ord m.unop)))
      infer_instance
    exact NatTrans.mono_of_mono_app _
  exact mono_comp (twistedArrow.{u}.map Λ[n, k].ι) (twistedArrowIso.app ⦋n⦌).hom

lemma mem_horn_iff_chain {m : ℕ} (s : Δ[n].obj (op (Double.ord ⦋m⦌))) :
    s ∈ Λ[n, k].obj _ ↔
      Double.chain (stdSimplex.objEquiv s) ∈ (hornSupport.{u} k).obj (op ⦋m⦌) := by
  erw [mem_horn_iff_notMem_range, mem_hornSupport]
  apply exists_congr
  intro r
  rw [exists_prop]
  apply and_congr_right
  intro _
  constructor
  · intro hr i
    exact ⟨fun h ↦ hr ⟨Double.lo _ i, h⟩, fun h ↦ hr ⟨Double.hi _ i, h⟩⟩
  · rintro h ⟨i, hi⟩
    change Fin (m + 1 + (m + 1)) at i
    induction i using Fin.addCases with
    | left i => exact (h i).1 hi
    | right i =>
      apply (h i.rev).2
      change s.down.toOrderHom (Double.hi ⦋m⦌ i.rev) = r
      unfold Double.hi
      rw [Fin.rev_rev]
      exact hi

lemma range_hornInclusion (k : Fin (n + 1)) :
    Subcomplex.range (hornInclusion.{u} k) = hornSupport k := by
  ext ⟨⟨m⟩⟩ x
  constructor
  · rintro ⟨s, rfl⟩
    exact (mem_horn_iff_chain (m := m) s.val).mp s.property
  · intro hx
    let e := stdSimplex.objEquiv.trans (Double.chainEquiv.{u} (m := ⦋m⦌) (n := ⦋n⦌))
    obtain ⟨s, rfl⟩ := e.surjective x
    exact ⟨⟨s, (mem_horn_iff_chain (m := m) s).mpr hx⟩, rfl⟩

variable {m : SimplexCategory}

/-- The map of interval diagrams induced by a simplex of a horn. -/
def onFace (x : (Λ[n, k] : SSet.{u}).obj (op m)) :
    shape.obj m ⟶ twistedArrow.obj Λ[n, k] :=
  twistedArrowIso.inv.app m ≫ twistedArrow.map (yonedaEquiv.symm x)

lemma onFace_inclusion (x : (Λ[n, k] : SSet.{u}).obj (op m)) :
    onFace x ≫ hornInclusion k = shape.map (stdSimplex.objEquiv x.val) := by
  have hx : yonedaEquiv.symm x ≫ Λ[n, k].ι = stdSimplex.map (stdSimplex.objEquiv x.val) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_map, Equiv.symm_apply_apply]
    rfl
  unfold onFace hornInclusion
  erw [Category.assoc, ← Category.assoc (twistedArrow.map _), ← Functor.map_comp, hx,
    ← Functor.comp_map, twistedArrowIso.hom.naturality, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]

lemma missingChain {x : (Λ[n, k] : SSet.{u}) _⦋3⦌} {i j r l : Fin (n + 1)}
    (h : i ≤ j) (e : j ≤ r) (g : r ≤ l)
    (he : (hornInclusion k).app (op ⦋1⦌) x =
      yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ box h e g)) :
    let a := stdSimplex.objEquiv x.val
    a.toOrderHom 0 = i ∧ a.toOrderHom 1 = j ∧ a.toOrderHom 2 = r ∧ a.toOrderHom 3 = l := by
  have h₀ := congrArg (fun t ↦ t.obj 0) he
  have h₁ := congrArg (fun t ↦ t.obj 1) he
  exact ⟨congrArg (fun t ↦ (OrderDual.ofDual t.down).fst) h₀,
    congrArg (fun t ↦ (OrderDual.ofDual t.down).fst) h₁,
    congrArg (fun t ↦ (OrderDual.ofDual t.down).snd) h₁,
    congrArg (fun t ↦ (OrderDual.ofDual t.down).snd) h₀⟩

private lemma rect_eq_box (a b : ⦋1⦌ ⟶ ⦋n⦌) (h : a.toOrderHom 1 ≤ b.toOrderHom 0) :
    rect.{u} a b h = box (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) h
      (b.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) := by
  apply nerve.hom_ext_of_preorder
  rintro ⟨v, w⟩
  obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases s <;> fin_cases t <;> rfl

private lemma horizontal_eq_step (a : ⦋1⦌ ⟶ ⦋n⦌) (l : Fin (n + 1)) (h : a.toOrderHom 1 ≤ l) :
    horizontal.{u} a l h = step (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) h := by
  apply nerve.hom_ext_of_preorder
  intro v
  obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  fin_cases s <;> rfl

/-- The diagonal edge of a lifted rectangle gives the supporting tetrahedron. -/
lemma lift_box {i j r l : Fin (n + 1)} (h : i ≤ j) (e : j ≤ r) (g : r ≤ l)
    (s : Δ[1] ⊗ Δ[1] ⟶ twistedArrow.{u}.obj Λ[n, k])
    (hs : s ≫ hornInclusion k = box h e g) :
    ∃ x : (Λ[n, k] : SSet.{u}) _⦋3⦌, s =
      rect (SimplexCategory.mkOfLe 0 1 (by decide))
        (SimplexCategory.mkOfLe 2 3 (by decide)) (by decide) ≫ onFace x := by
  let d := CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 (Δ[1] : SSet.{u}))
  let x := yonedaEquiv (d ≫ s)
  have he : (hornInclusion k).app (op ⦋1⦌) x = yonedaEquiv (d ≫ box h e g) := by
    change (hornInclusion k).app _ (yonedaEquiv (d ≫ s)) = _
    rw [← yonedaEquiv_comp, Category.assoc, hs]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := missingChain (x := x) h e g he
  refine ⟨x, (cancel_mono (hornInclusion k)).mp ?_⟩
  erw [hs, Category.assoc, onFace_inclusion]
  let a : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 0 1 (by decide)
  let b : ⦋1⦌ ⟶ ⦋3⦌ := SimplexCategory.mkOfLe 2 3 (by decide)
  let t := stdSimplex.objEquiv x.val
  have ha : a ≫ t = SimplexCategory.Hom.mk (properIntervals.pair h) :=
    SimplexCategory.Hom.ext_one_left _ _ h₀ h₁
  have hb : b ≫ t = SimplexCategory.Hom.mk (properIntervals.pair g) :=
    SimplexCategory.Hom.ext_one_left _ _ h₂ h₃
  have ht : (a ≫ t).toOrderHom 1 ≤ (b ≫ t).toOrderHom 0 :=
    t.toOrderHom.monotone (show (1 : Fin 4) ≤ 2 by decide)
  change _ = rect (a ≫ t) (b ≫ t) ht
  simp only [ha, hb]
  rfl

/-- Admissibility on twisted arrows implies all the tests required by the
interval horn extension theorem. -/
lemma valid_of_admissible {f : twistedArrow.obj Λ[n, k] ⟶ C} (hf : IsAdmissible E f) :
    Valid E (hornInclusion k) f where
  square _ _ _ _ h e g s hs := by
    obtain ⟨x, rfl⟩ := lift_box h e g s hs
    erw [Category.assoc]
    exact (hf _ x).cartesian _ _ _
  mem := by
    intro i j l h e s hs
    let pr := CartesianMonoidalCategory.fst (Δ[1] : SSet.{u}) Δ[1]
    have he : (pr ≫ s) ≫ hornInclusion k = box h e (le_refl l) := by
      rw [Category.assoc, hs]
      apply nerve.hom_ext_of_preorder
      rintro ⟨v, w⟩
      obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
      fin_cases t <;> rfl
    obtain ⟨x, hx⟩ := lift_box h e le_rfl _ he
    let q := CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u}))
      (const (stdSimplex.obj₀Equiv.symm 0) : Δ[1] ⟶ Δ[1])
    have hq : q ≫ pr = 𝟙 _ := CartesianMonoidalCategory.lift_fst _ _
    have hv := congrArg (fun t ↦ q ≫ t) hx
    rw [← Category.assoc, hq, Category.id_comp, ← Category.assoc] at hv
    rw [hv, Category.assoc]
    exact (hf _ x).mem (SimplexCategory.mkOfLe 0 1 (by decide)) 3 (by decide)

/-- The two conditions in interval coordinates imply simplicial admissibility. -/
lemma admissible_of_valid {g : nerve (Poset (Fin (n + 1))) ⟶ C}
    (hm : ∀ ⦃i j l : Fin (n + 1)⦄ (h : i ≤ j) (e : j ≤ l),
      yonedaEquiv (step h e ≫ g) ∈ E)
    (hc : Cartesian g) : IsAdmissible E (twistedArrowIso.hom.app ⦋n⦌ ≫ g) := by
  have hg : IsSimplex (n := ⦋n⦌) E g := by
    constructor
    · intro a l h
      erw [horizontal_eq_step]
      exact hm _ _
    · intro a b h
      erw [rect_eq_box]
      exact hc _ _ _
  intro m x
  have hx : yonedaEquiv.symm x = stdSimplex.map (stdSimplex.objEquiv x) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_map, Equiv.symm_apply_apply]
  unfold diagram
  erw [hx, ← Functor.comp_map, twistedArrowIso.hom.naturality_assoc, ← Category.assoc,
    Iso.inv_hom_id_app, Category.id_comp]
  exact hg.precomp _

/-- The simplicial set of correspondences is a quasicategory. -/
theorem quasicategory [Quasicategory C] (hE : IsGeometricSetup C E) :
    Quasicategory (corr C E) := by
  apply (quasicategory_iff_extension hE).mpr
  intro n i hi hi' f hf
  have hi₀ : i ≠ ⊥ := ne_of_gt hi
  have hi₁ : i ≠ ⊤ := ne_of_lt hi'
  have : Nonempty (Interior i) := by
    by_cases e : i.val = 1
    · refine ⟨⟨2, by omega⟩, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h)
      · exact (by omega : (2 : ℕ) ≠ n + 3) (congrArg Fin.val h)
      · exact (by omega : (2 : ℕ) ≠ i.val) (congrArg Fin.val h)
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)
      · exact (by omega : (1 : ℕ) ≠ n + 3) (congrArg Fin.val h)
      · exact e (congrArg Fin.val h.symm)
  obtain ⟨g, hg, hm, hc⟩ := (valid_of_admissible hf).exists_extension hE hi₀ hi₁
    (range_hornInclusion i)
  refine ⟨_, admissible_of_valid hm hc, ?_⟩
  erw [← hg, hornInclusion, Category.assoc]

open HomotopyCategory

/-- Two correspondences give the same morphism precisely when their apexes
are isomorphic over the endpoints in the homotopy category of the base. -/
theorem homMk_eq_iff [Quasicategory C] (hE : IsGeometricSetup C E)
    {x y : (corr C E) _⦋0⦌} (f g : (corr C E).Edge x y) :
    homMk f = homMk g ↔ ∃ i : mk (apex g) ≅ mk (apex f),
      i.hom ≫ homMk (fstEdge f) = homMk (fstEdge g) ∧
      i.hom ≫ homMk (sndEdge f) = homMk (sndEdge g) := by
  have := quasicategory hE
  rw [← nonempty_homotopyL_iff hE]
  exact (by simpa using (homMk_comp_homMk_eq_iff f (Edge.id y) g))

variable [Quasicategory C] (hE : IsGeometricSetup C E) (x y : (corr C E) _⦋0⦌)

/-- The equivalence relation on spans induced by isomorphisms of apexes over
the endpoints. Its explicit description is given by `spanSetoid_iff`. -/
noncomputable def spanSetoid : Setoid (Span E (obj x) (obj y)) :=
  Setoid.ker (fun s ↦ homMk ((spanEquiv hE x y).symm s))

/-- The kernel relation has no identifications other than isomorphisms of
the middle objects commuting with the two legs in the homotopy category. -/
lemma spanSetoid_iff (s t : Span E (obj x) (obj y)) :
    (spanSetoid hE x y).r s t ↔
      let f := (spanEquiv hE x y).symm s
      let g := (spanEquiv hE x y).symm t
      ∃ i : mk (apex g) ≅ mk (apex f),
        i.hom ≫ homMk (fstEdge f) = homMk (fstEdge g) ∧
        i.hom ≫ homMk (sndEdge f) = homMk (sndEdge g) :=
  homMk_eq_iff hE _ _

/-- The connected components of the mapping anima are isomorphism classes of spans. -/
noncomputable def spanQuotientEquiv :
    _root_.Quotient (spanSetoid hE x y) ≃ π₀ ((corr C E).rightMappingSpace x y : SSet) := by
  have := quasicategory hE
  exact (Setoid.quotientKerEquivOfSurjective (fun s ↦ homMk ((spanEquiv hE x y).symm s))
    ((homMk_surjective hE).comp (spanEquiv hE x y).symm.surjective)).trans
      (rightMappingSpace.π₀Equiv x y).symm

end SSet.corr
