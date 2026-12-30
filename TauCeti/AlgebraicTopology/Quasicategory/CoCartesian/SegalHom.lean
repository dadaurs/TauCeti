/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.SegalCondition
import TauCeti.AlgebraicTopology.Quasicategory.Arrow.Equivalences
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Cancellation
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness

/-!
# Morphisms in terms of Segal components

Let `p : X ⟶ S` be a coCartesian fibration over a strict Segal simplicial set, such as the nerve of
a category, and let `e i : s ⟶ r i` be edges of `S` along which `p` satisfies the Segal condition,
so that the fibre over `s` is the product of the fibres over the `r i`. Let `x` and `y` be objects
over `s` and let `y ⟶ y' i` be coCartesian edges over `e i`. We prove that the morphisms `x ⟶ y`
over the identity of `s` are given by families of morphisms `x ⟶ y' i` over `e i`, in the homotopy
category.

For a symmetric monoidal quasicategory this says that a morphism to an object `(y₁, …, yₙ)` over
`⟨n⟩` consists of `n` morphisms to its components.

## Main results

* `SSet.Edge.IsCoCartesian.homMk_eq_of_comp_eq`: a coCartesian edge is right cancellable for
  morphisms with the same image in `S`.
* `SSet.IsSegalAlong.exists_homMk_comp_eq`: there is a morphism with given components.
* `SSet.IsSegalAlong.homMk_eq_of_comp_eq`: a morphism is determined by its components.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.1.10 and Remark 2.1.1.14.
-/

public section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

open HomotopyCategory

variable {X S : SSet.{u}} [S.IsStrictSegal] {p : X ⟶ S}

private lemma app_compStruct_eq {x y z : X _⦋0⦌} {f f' : Edge x y} {g g' : Edge y z}
    {h h' : Edge x z} (c : Edge.CompStruct f g h) (c' : Edge.CompStruct f' g' h')
    (hf : p.app _ f.edge = p.app _ f'.edge) (hg : p.app _ g.edge = p.app _ g'.edge) :
    p.app _ c.simplex = p.app _ c'.simplex := by
  refine IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0) ?_ ?_
  · rw [← δ_naturality_apply, ← δ_naturality_apply, c.d₀, c'.d₀, hg]
  · refine (δ_naturality_apply p 2 _).symm.trans (Eq.trans ?_ (δ_naturality_apply p 2 _))
    rw [c.d₂, c'.d₂, hf]

/-- A coCartesian edge is right cancellable in the homotopy category, for edges with the same image
in the base. -/
theorem Edge.IsCoCartesian.homMk_eq_of_comp_eq [X.Quasicategory] {x y z : X _⦋0⦌} {f : Edge x y}
    (hf : f.IsCoCartesian p) {g g' : Edge y z} (hg : p.app _ g.edge = p.app _ g'.edge)
    (h : homMk f ≫ homMk g = homMk f ≫ homMk g') : homMk g = homMk g' := by
  obtain ⟨k, hk⟩ := homMk_surjective (homMk f ≫ homMk g)
  obtain ⟨c⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 hk.symm
  obtain ⟨c'⟩ := (homMk_comp_homMk_eq_iff _ _ _).1 (h.symm.trans hk.symm)
  obtain ⟨d, -⟩ := exists_compStruct_of_exists_lift_horn_three_zero p
    (S.σ 2 (p.app _ c.simplex)) c (Edge.CompStruct.compId k) c'
    (by
      refine (δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _).trans ?_
      rw [← δ_naturality_apply, c.d₁]
      exact (σ_naturality_apply _ _ _).symm)
    ((δ_comp_σ_self_apply (2 : Fin 3) _).trans (app_compStruct_eq c c' rfl hg))
    (δ_comp_σ_succ_apply (2 : Fin 3) _)
    fun σ₀ hσ₀ hτ ↦ hf.exists_lift_horn_zero σ₀ hσ₀ _ hτ
  exact ((Category.comp_id _).symm.trans (congrArg (homMk g ≫ ·) (homMk_id _).symm)).trans
    (homMk_comp_homMk d)

omit [S.IsStrictSegal] in
private lemma mem_fiber_of_map_eq {s : S _⦋0⦌} {x y : X _⦋0⦌} (g : Edge x y)
    (hg : (g.map p).edge = S.σ 0 s) : g.edge ∈ (fiber p s).obj _ :=
  mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0) hg

omit [S.IsStrictSegal] in
private lemma app_map_ι {s : S _⦋0⦌} {x y : (fiber p s : SSet) _⦋0⦌} (g : Edge x y) :
    p.app _ (g.map (fiber p s).ι).edge = S.σ 0 s := by
  rw [← Edge.map_edge, g.map_map_edge_of_comp_eq (fiber.ι_comp p s), Edge.map_edge,
      const_app_one, Edge.id_edge]

/-- The inclusion of a fibre over a strict Segal simplicial set is faithful on homotopy
categories. -/
lemma homMk_eq_of_map_ι [InnerFibration p] [X.Quasicategory] {s : S _⦋0⦌}
    {x y : (fiber p s : SSet) _⦋0⦌} {g g' : Edge x y}
    (h : homMk (g.map (fiber p s).ι) = homMk (g'.map (fiber p s).ι)) : homMk g = homMk g' := by
  obtain ⟨c⟩ := (homMk_eq_homMk_iff _ _).1 h
  have hc : c.simplex ∈ (fiber p s).obj _ := by
    refine mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0) ?_
    refine (app_compStruct_eq c (Edge.CompStruct.idComp _) rfl
      ((app_map_ι g).trans (app_map_ι g).symm)).trans ?_
    rw [Edge.CompStruct.idComp_simplex, σ_naturality_apply, app_map_ι, op_comp,
      Functor.map_comp]
    rfl
  exact (homMk_eq_homMk_iff _ _).2 ⟨.mk ⟨c.simplex, hc⟩ (Subtype.ext c.d₂)
    (Subtype.ext c.d₀) (Subtype.ext c.d₁)⟩

section Pi

variable {ι : Type v} (C : ι → SSet.{u}) [HasProduct C]

private lemma pi_ext {n : ℕ} {a b : (∏ᶜ C) _⦋n⦌}
    (h : ∀ i, (Pi.π C i).app _ a = (Pi.π C i).app _ b) : a = b :=
  yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i ↦ yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]))

private lemma exists_pi {n : ℕ} (a : ∀ i, (C i) _⦋n⦌) :
    ∃ b : (∏ᶜ C) _⦋n⦌, ∀ i, (Pi.π C i).app _ b = a i :=
  ⟨yonedaEquiv (Pi.lift fun i ↦ yonedaEquiv.symm (a i)), fun i ↦ by
    rw [← yonedaEquiv_comp, limit.lift_π]; exact Equiv.apply_symm_apply _ _⟩

end Pi

variable {ι : Type v} {s : S _⦋0⦌} {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)}
  [HasProduct fun i ↦ (fiber p (r i) : SSet)]

private lemma exists_homMk_pi (C : ι → SSet.{u}) [HasProduct C] {x y : (∏ᶜ C) _⦋0⦌}
    (m : ∀ i, Edge ((Pi.π C i).app _ x) ((Pi.π C i).app _ y)) :
    ∃ g : Edge x y, ∀ i, (g.map (Pi.π C i)).edge = (m i).edge := by
  obtain ⟨b, hb⟩ := exists_pi C fun i ↦ (m i).edge
  refine ⟨Edge.mk b (pi_ext C fun i ↦ ?_) (pi_ext C fun i ↦ ?_), hb⟩
  · rw [δ_naturality_apply, hb, (m i).src_eq]
  · rw [δ_naturality_apply, hb, (m i).tgt_eq]

private lemma homMk_eq_of_map_π (C : ι → SSet.{u}) [HasProduct C] [∀ i, (C i).Quasicategory]
    {x y : (∏ᶜ C) _⦋0⦌} {g g' : Edge x y}
    (h : ∀ i, homMk (g.map (Pi.π C i)) = homMk (g'.map (Pi.π C i))) : homMk g = homMk g' := by
  have c (i) := ((homMk_eq_homMk_iff _ _).1 (h i)).some
  obtain ⟨b, hb⟩ := exists_pi C fun i ↦ (c i).simplex
  refine (homMk_eq_homMk_iff _ _).2 ⟨.mk b (pi_ext C fun i ↦ ?_) (pi_ext C fun i ↦ ?_)
    (pi_ext C fun i ↦ ?_)⟩
  · rw [δ_naturality_apply, hb, (c i).d₂, Edge.id_edge, Edge.id_edge, σ_naturality_apply]
  · rw [δ_naturality_apply, hb, (c i).d₀, Edge.map_edge]
  · rw [δ_naturality_apply, hb, (c i).d₁, Edge.map_edge]

section Transport

variable [CoCartesianFibration p] [S.Quasicategory] {t : S _⦋0⦌} {ε : Edge s t}
  (T : CoCartesianTransport p ε)

private abbrev transportHomotopy : Homotopy (fiber p s).ι (T.functor ≫ (fiber p t).ι) :=
  .mk' T.homotopy T.ι₀_homotopy T.ι₁_homotopy

omit [S.IsStrictSegal] [S.Quasicategory] [CoCartesianFibration p] in
private lemma isCoCartesian_component (z) :
    ((transportHomotopy T).component z).IsCoCartesian p :=
  (T.isCoCartesian z).of_edge_eq ((transportHomotopy T).component_edge z).symm

omit [S.IsStrictSegal] [S.Quasicategory] [CoCartesianFibration p] in
private lemma app_component (z) :
    p.app _ ((transportHomotopy T).component z).edge = ε.edge := by
  rw [Homotopy.component_edge, Homotopy.mk'_h, ← yonedaEquiv_comp, Category.assoc,
    T.homotopy_comp, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

omit [S.IsStrictSegal] in
/-- A coCartesian edge out of an object of the fibre is the transport edge followed by an
equivalence of the fibre. -/
private lemma exists_comparison (y : (fiber p s : SSet) _⦋0⦌) {y' : X _⦋0⦌}
    (h : Edge y.val y') (hh : p.app _ h.edge = ε.edge) :
    ∃ (hy' : y' ∈ (fiber p t).obj _) (k : Edge (T.functor.app _ y) ⟨y', hy'⟩),
      homMk ((transportHomotopy T).component y) ≫ homMk (k.map (fiber p t).ι) = homMk h ∧
        (h.IsCoCartesian p → k.IsEquivalence) := by
  obtain ⟨k, c, hc⟩ := (isCoCartesian_component T y).exists_compStruct h
    (hh.trans (app_component T y).symm)
  have hk : k.edge ∈ (fiber p t).obj _ := by
    rw [← c.d₀]
    exact δ_zero_mem_fiber (ε.tgt_eq) _ (hc.trans (congrArg _ (app_component T y)))
  have hy' : y' ∈ (fiber p t).obj _ := by
    rw [← h.tgt_eq]
    refine mem_fiber_of_app_eq_map _ _ _ (𝟙 _) ?_
    rw [δ_naturality_apply, hh, ε.tgt_eq]
    simp
  let k' : Edge (T.functor.app _ y) ⟨y', hy'⟩ :=
    Edge.mk ⟨k.edge, hk⟩ (Subtype.ext k.src_eq) (Subtype.ext k.tgt_eq)
  refine ⟨hy', k', homMk_comp_homMk c, fun h' ↦
    Edge.IsCoCartesian.isEquivalence_of_map_fiber_ι (p := p) ?_⟩
  exact (isCoCartesian_component T y).right_of_compStruct h' c

omit [S.IsStrictSegal] [S.Quasicategory] [CoCartesianFibration p] in
private lemma comp_component {x y : (fiber p s : SSet) _⦋0⦌} (g : Edge x y) :
    homMk (g.map (fiber p s).ι) ≫ homMk ((transportHomotopy T).component y) =
      homMk ((transportHomotopy T).component x) ≫
        homMk ((g.map T.functor).map (fiber p t).ι) :=
  (transportHomotopy T).homMk_component_naturality g

end Transport

omit [S.IsStrictSegal] in
private lemma edge_map_piFunctor (T : ∀ i, CoCartesianTransport p (e i))
    {x y : (fiber p s : SSet) _⦋0⦌} (g : Edge x y) (i : ι) :
    ((g.map (CoCartesianTransport.piFunctor T)).map (Pi.π _ i)).edge =
      (g.map (T i).functor).edge :=
  congrArg (fun f ↦ f.app _ g.edge) (CoCartesianTransport.piFunctor_π T i)

/-- Equality in the homotopy category only depends on the underlying edges. -/
lemma HomotopyCategory.homMk_eq_of_edge_eq {Y : SSet.{u}} {a b a' b' : Y _⦋0⦌}
    {g₁ g₂ : Edge a b} {g₁' g₂' : Edge a' b'} (h : homMk g₁ = homMk g₂)
    (h₁ : g₁.edge = g₁'.edge) (h₂ : g₂.edge = g₂'.edge) : homMk g₁' = homMk g₂' := by
  obtain rfl : a = a' := by rw [← g₁.src_eq, h₁, g₁'.src_eq]
  obtain rfl : b = b' := by rw [← g₁.tgt_eq, h₁, g₁'.tgt_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  exact h

/-- Whether a square commutes in the homotopy category only depends on the underlying edges. -/
lemma HomotopyCategory.homMk_square_of_edge_eq {Y : SSet.{u}} {a b c d a' b' c' d' : Y _⦋0⦌}
    {e₁ : Edge a b} {e₂ : Edge b d} {e₃ : Edge a c} {e₄ : Edge c d}
    {e₁' : Edge a' b'} {e₂' : Edge b' d'} {e₃' : Edge a' c'} {e₄' : Edge c' d'}
    (h : homMk e₁ ≫ homMk e₂ = homMk e₃ ≫ homMk e₄) (h₁ : e₁.edge = e₁'.edge)
    (h₂ : e₂.edge = e₂'.edge) (h₃ : e₃.edge = e₃'.edge) (h₄ : e₄.edge = e₄'.edge) :
    homMk e₁' ≫ homMk e₂' = homMk e₃' ≫ homMk e₄' := by
  obtain rfl : a = a' := by rw [← e₁.src_eq, h₁, e₁'.src_eq]
  obtain rfl : b = b' := by rw [← e₁.tgt_eq, h₁, e₁'.tgt_eq]
  obtain rfl : c = c' := by rw [← e₃.tgt_eq, h₃, e₃'.tgt_eq]
  obtain rfl : d = d' := by rw [← e₂.tgt_eq, h₂, e₂'.tgt_eq]
  obtain rfl := Edge.ext h₁
  obtain rfl := Edge.ext h₂
  obtain rfl := Edge.ext h₃
  obtain rfl := Edge.ext h₄
  exact h

/-- A functor which is full on homotopy categories is surjective on edges up to homotopy. -/
lemma HomotopyCategory.exists_homMk_map_eq {Y Z : SSet.{u}} [Y.Quasicategory]
    (F : Y ⟶ Z) [(mapHomotopyCategory F).Full] {a b : Y _⦋0⦌}
    (g : Edge (F.app _ a) (F.app _ b)) : ∃ v : Edge a b, homMk (v.map F) = homMk g := by
  obtain ⟨w, hw⟩ := (mapHomotopyCategory F).map_surjective
    (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b) (homMk g)
  obtain ⟨v, rfl⟩ := homMk_surjective w
  exact ⟨v, hw⟩

private lemma cancel_equivalence [X.Quasicategory] {a b c : X _⦋0⦌} {f f' : mk a ⟶ mk b}
    {k : Edge b c} (hk : k.IsEquivalence) (h : f ≫ homMk k = f' ≫ homMk k) : f = f' := by
  have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 hk
  exact (cancel_mono _).1 h

variable [CoCartesianFibration p] [S.Quasicategory] [X.Quasicategory]

/-- **Uniqueness.** A morphism over the identity of `s` is determined by its composites with
coCartesian edges over the `e i`. -/
theorem IsSegalAlong.homMk_eq_of_comp_eq (hp : IsSegalAlong p e) {x y : X _⦋0⦌} {u u' : Edge x y}
    (hu : (u.map p).edge = S.σ 0 s) (hu' : (u'.map p).edge = S.σ 0 s)
    {y' : ι → X _⦋0⦌} (c : ∀ i, Edge y (y' i)) (hc : ∀ i, (c i).IsCoCartesian p)
    (hce : ∀ i, ((c i).map p).edge = (e i).edge)
    (h : ∀ i, homMk u ≫ homMk (c i) = homMk u' ≫ homMk (c i)) : homMk u = homMk u' := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff p e).1 hp
  have : (mapHomotopyCategory (CoCartesianTransport.piFunctor T)).IsEquivalence :=
    hT.isEquivalence_mapHomotopyCategory
  have hm := mem_fiber_of_map_eq u hu
  have hm' := mem_fiber_of_map_eq u' hu'
  have hx : x ∈ (fiber p s).obj _ := by
    rw [← u.src_eq]; exact (fiber p s).map _ hm
  have hy : y ∈ (fiber p s).obj _ := by
    rw [← u.tgt_eq]; exact (fiber p s).map _ hm
  let v : Edge (X := (fiber p s : SSet)) ⟨x, hx⟩ ⟨y, hy⟩ :=
    Edge.mk ⟨u.edge, hm⟩ (Subtype.ext u.src_eq) (Subtype.ext u.tgt_eq)
  let v' : Edge (X := (fiber p s : SSet)) ⟨x, hx⟩ ⟨y, hy⟩ :=
    Edge.mk ⟨u'.edge, hm'⟩ (Subtype.ext u'.src_eq) (Subtype.ext u'.tgt_eq)
  suffices hv : homMk v = homMk v' from congrArg (mapHomotopyCategory (fiber p s).ι).map hv
  refine (mapHomotopyCategory (CoCartesianTransport.piFunctor T)).map_injective
    (homMk_eq_of_map_π (g := v.map _) (g' := v'.map _) _ fun i ↦ ?_)
  refine homMk_eq_of_edge_eq (g₁ := v.map (T i).functor) (g₂ := v'.map (T i).functor)
    (homMk_eq_of_map_ι ?_) (edge_map_piFunctor T v i).symm (edge_map_piFunctor T v' i).symm
  refine (isCoCartesian_component (T i) ⟨x, hx⟩).homMk_eq_of_comp_eq
    ((app_map_ι _).trans (app_map_ι _).symm) ?_
  refine (comp_component (T i) v).symm.trans (Eq.trans ?_ (comp_component (T i) v'))
  obtain ⟨_, k, hk, hk'⟩ := exists_comparison (T i) ⟨y, hy⟩ (c i) (hce i)
  refine cancel_equivalence ((hk' (hc i)).map (fiber p (r i)).ι) ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact (congrArg (homMk u ≫ ·) hk).trans ((h i).trans (congrArg (homMk u' ≫ ·) hk).symm)

/-- **Existence.** Given coCartesian edges `y ⟶ y' i` over `e i` and edges `x ⟶ y' i` over `e i`,
there is a morphism `x ⟶ y` over the identity of `s` with these composites. -/
theorem IsSegalAlong.exists_homMk_comp_eq (hp : IsSegalAlong p e) {x y : X _⦋0⦌}
    (hx : p.app _ x = s) (hy : p.app _ y = s)
    {y' : ι → X _⦋0⦌} (c : ∀ i, Edge y (y' i)) (hc : ∀ i, (c i).IsCoCartesian p)
    (hce : ∀ i, ((c i).map p).edge = (e i).edge) (h : ∀ i, Edge x (y' i))
    (hhe : ∀ i, ((h i).map p).edge = (e i).edge) :
    ∃ u : Edge x y, (u.map p).edge = S.σ 0 s ∧
      ∀ i, homMk u ≫ homMk (c i) = homMk (h i) := by
  obtain ⟨T, hT⟩ := (isSegalAlong_iff p e).1 hp
  have : (mapHomotopyCategory (CoCartesianTransport.piFunctor T)).IsEquivalence :=
    hT.isEquivalence_mapHomotopyCategory
  have hx' : x ∈ (fiber p s).obj _ :=
    mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (hx.trans (by simp))
  have hy' : y ∈ (fiber p s).obj _ :=
    mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (hy.trans (by simp))
  choose a k hk hk' using fun i ↦ exists_comparison (T i) ⟨y, hy'⟩ (c i) (hce i)
  choose b l hl _ using fun i ↦ exists_comparison (T i) ⟨x, hx'⟩ (h i) (hhe i)
  have hn (i) : ∃ n : Edge ((T i).functor.app _ ⟨x, hx'⟩) ((T i).functor.app _ ⟨y, hy'⟩),
      homMk n ≫ homMk (k i) = homMk (l i) := by
    have := (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).1 (hk' i (hc i))
    obtain ⟨n, hn⟩ := homMk_surjective (homMk (l i) ≫ inv (homMk (k i)))
    exact ⟨n, by rw [hn, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  choose n hn using hn
  have hπ (z : (fiber p s : SSet) _⦋0⦌) (i) : (T i).functor.app _ z =
      (Pi.π (fun i ↦ (fiber p (r i) : SSet)) i).app _
        ((CoCartesianTransport.piFunctor T).app _ z) :=
    (congrArg (fun f : (fiber p s : SSet) ⟶ (fiber p (r i) : SSet) ↦ f.app _ z)
      (CoCartesianTransport.piFunctor_π T i)).symm
  obtain ⟨g, hg⟩ := exists_homMk_pi (fun i ↦ (fiber p (r i) : SSet))
    (x := (CoCartesianTransport.piFunctor T).app _ ⟨x, hx'⟩)
    (y := (CoCartesianTransport.piFunctor T).app _ ⟨y, hy'⟩)
    fun i ↦ (n i).ofEq (hπ _ i) (hπ _ i)
  obtain ⟨v, hv⟩ := exists_homMk_map_eq (CoCartesianTransport.piFunctor T) g
  refine ⟨v.map (fiber p s).ι, (Edge.map_edge _ _).trans (app_map_ι v), fun i ↦ ?_⟩
  have h₁ : homMk (v.map (T i).functor) = homMk (n i) :=
    homMk_eq_of_edge_eq (congrArg (mapHomotopyCategory (Pi.π _ i)).map hv)
      (edge_map_piFunctor T v i) ((hg i).trans (Edge.ofEq_edge _ _ _))
  refine (congrArg (homMk (v.map (fiber p s).ι) ≫ ·) (hk i)).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (comp_component (T i) v)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (hl i))
  exact (congrArg (· ≫ _) (congrArg (mapHomotopyCategory (fiber p (r i)).ι).map h₁)).trans
    (((mapHomotopyCategory (fiber p (r i)).ι).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory (fiber p (r i)).ι).map (hn i)))

end SSet
