/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FullyFaithful
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Transport
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Uniqueness
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful.Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.SegalMap
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.CylinderComposition
public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.OverComparison
public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.AlgebraicTopology.Quasicategory.SymmetricMonoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.HomotopyInvariance

/-!
# `∞`-operads that are coCartesian fibrations

Let `p : O^⊗ ⟶ N(Fin_*)` be an `∞`-operad which is a coCartesian fibration. Then `p` is a symmetric
monoidal quasicategory: the transports along the inert projections `ρ i : ⟨n⟩ ⟶ ⟨1⟩` give a
categorical equivalence `O_⟨n⟩ ⟶ ∏ᵢ O_⟨1⟩`.

Essential surjectivity is the condition that every family of colors is represented by a vertex over
`⟨n⟩`. For full faithfulness, let `x` and `y` be vertices over `⟨n⟩` and let `y ⟶ T i y` be the
coCartesian edges of the transports. The Segal condition on mapping spaces, applied to the edges
over the identity of `⟨n⟩`, says that postcomposition with these edges is an equivalence
`Hom_{O_⟨n⟩}(x, y) ⟶ ∏ᵢ Hom(x, T i y)_{ρ i}`. Its components are the diagonal maps of the
transports, so the functors `T i` are jointly fully faithful.

The equivalence criterion for functors is stated with weak homotopy equivalences tested against Kan
complexes, so we assume the Segal condition on mapping spaces in this form
(`SSet.HasSegalEquivalences`).

## Main results

* `SSet.InfinityOperad.symmetricMonoidal`: an `∞`-operad that is a coCartesian fibration is a
  symmetric monoidal quasicategory.

## References

* J. Lurie, *Higher Algebra*, Example 2.1.2.18 and Proposition 2.1.2.12.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Limits Opposite
  Simplicial TauCeti

universe v u

namespace SSet

variable {X S : SSet.{u}}

/-! ### Mapping spaces of a fibre -/

/-- The mapping spaces of a fibre `X_s` are the spaces of maps of `X` lying over the identity of
`s`. -/
theorem fiber.exists_iso_rightMappingSpaceOver (p : X ⟶ S) {s : S _⦋0⦌}
    (x y : (fiber p s : SSet.{u}) _⦋0⦌) (e : Edge (p.app _ x.val) (p.app _ y.val))
    (he : e.edge = S.σ 0 s) :
    ∃ I : ((fiber p s : SSet.{u}).rightMappingSpace x y : SSet.{u}) ≅
        (rightMappingSpaceOver p e : SSet.{u}),
      I.hom ≫ (rightMappingSpaceOver p e).ι ≫ (X.rightMappingSpace x.val y.val).ι =
        ((fiber p s : SSet.{u}).rightMappingSpace x y).ι ≫
          Functor.whiskerLeft SimplexCategory.joinVertex.op (fiber p s).ι := by
  have hm : Mono (Functor.whiskerLeft SimplexCategory.joinVertex.op (fiber p s).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun m ↦ (NatTrans.mono_iff_mono_app (fiber p s).ι).1 inferInstance _
  -- The constant family at `e` consists of the degeneracies of `s`.
  have hc {m : SimplexCategory} (t : (X.rightMappingSpace x.val y.val : SSet.{u}).obj (op m)) :
      t ∈ (rightMappingSpaceOver p e).obj (op m) ↔
        (t.val : X.obj (op (SimplexCategory.joinVertex.obj m))) ∈ (fiber p s).obj _ := by
    have hs : ((S.rightMappingSpace (p.app _ x.val) (p.app _ y.val) : SSet.{u}).map
        (SimplexCategory.const m ⦋0⦌ 0).op (rightMappingSpace.obj₀Equiv.symm e)).val =
          S.map (SimplexCategory.const (SimplexCategory.joinVertex.obj m) ⦋0⦌ 0).op s := by
      change S.map (SimplexCategory.joinVertex.map (SimplexCategory.const m ⦋0⦌ 0)).op
        (rightMappingSpace.obj₀Equiv.symm e).val = _
      refine (congrArg _ ((rightMappingSpace.obj₀Equiv_symm_apply_coe e).trans he)).trans ?_
      refine (Functor.map_comp_apply S _ _ s).symm.trans ?_
      exact congrArg (fun f : SimplexCategory.joinVertex.obj m ⟶ ⦋0⦌ ↦ S.map f.op s)
        (Subsingleton.elim _ _)
    rw [rightMappingSpaceOver_eq_fiber, mem_fiber_iff, mem_fiber_iff, Subtype.ext_iff,
      rightMappingSpace.map_app_coe]
    exact Eq.congr_right hs
  have h : Subcomplex.range (((fiber p s : SSet.{u}).rightMappingSpace x y).ι ≫
      Functor.whiskerLeft SimplexCategory.joinVertex.op (fiber p s).ι) = Subcomplex.range
        ((rightMappingSpaceOver p e).ι ≫ (X.rightMappingSpace x.val y.val).ι) := by
    ext ⟨m⟩ t
    constructor
    · rintro ⟨t, rfl⟩
      let t' : (X.rightMappingSpace x.val y.val : SSet.{u}).obj (op m) :=
        (rightMappingSpace.map x y (fiber p s).ι).app _ t
      have ht : t'.val = (fiber p s).ι.app _ t.val := rightMappingSpace.map_app_coe (fiber p s).ι t
      exact ⟨⟨t', (hc t').2 (ht ▸ t.val.property)⟩, ht⟩
    · rintro ⟨t, rfl⟩
      have ht := (hc t.val).1 t.property
      induction m using SimplexCategory.rec with
      | _ m =>
        obtain ⟨h₁, h₂⟩ := (mem_rightMappingSpace_iff _).1 t.val.property
        exact ⟨⟨⟨t.val.val, ht⟩, (mem_rightMappingSpace_iff _).2
          ⟨Subtype.ext h₁, Subtype.ext h₂⟩⟩, rfl⟩
  exact ⟨Subcomplex.isoOfRangeEq _ _ h, Subcomplex.isoOfRangeEq_hom_comp _ _ h⟩

/-- A product of homotopy equivalences is a weak homotopy equivalence. -/
private lemma isWeakHomotopyEquivalence_piMap_of_homotopy_inverse {ι : Type v} {A B : ι → SSet.{u}}
    [HasProduct A] [HasProduct B] {f : ∀ i, A i ⟶ B i}
    (hf : ∀ i, ∃ g : B i ⟶ A i, Nonempty (Homotopy (f i ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy (g ≫ f i) (𝟙 _))) : IsWeakHomotopyEquivalence (Limits.Pi.map f) := by
  choose g h₁ h₂ using hf
  refine .of_homotopy _ (g := Limits.Pi.map g)
    (.mk' (Pi.lift fun i ↦ Pi.π _ i ▷ Δ[1] ≫ (h₁ i).some.h) ?_ ?_)
    (.mk' (Pi.lift fun i ↦ Pi.π _ i ▷ Δ[1] ≫ (h₂ i).some.h) ?_ ?_) <;>
  refine Pi.hom_ext _ _ fun i ↦ ?_
  · simp [ι₀_comp_assoc]
  · simp [ι₁_comp_assoc]
  · simp [ι₀_comp_assoc]
  · simp [ι₁_comp_assoc]

/-- The composition triangles of the coCartesian edge `y ⟶ T y` of a transport `T` with the maps
`x ⟶ y` of the fibre, as sections of the space of composites with `y ⟶ T y`. Their long edges are
given by the diagonal of `T`. -/
theorem CoCartesianTransport.exists_postcompSpace {p : X ⟶ S} {s t : S _⦋0⦌} {e : Edge s t}
    (T : CoCartesianTransport p e) (x y : (fiber p s : SSet.{u}) _⦋0⦌) :
    ∃ A : ((fiber p s : SSet.{u}).rightMappingSpace x y : SSet.{u}) ⟶
        (rightMappingSpace.postcompSpace x.val (T.edgeAt y) : SSet.{u}),
      A ≫ rightMappingSpace.postcompSpace.src x.val (T.edgeAt y) ≫
          (X.rightMappingSpace x.val y.val).ι =
        ((fiber p s : SSet.{u}).rightMappingSpace x y).ι ≫
          Functor.whiskerLeft SimplexCategory.joinVertex.op (fiber p s).ι ∧
      A ≫ rightMappingSpace.postcompSpace.tgt x.val (T.edgeAt y) ≫
          rightMappingSpace.toMappingSpace x.val (T.functor.app _ y).val ≫
            (X.mappingSpace x.val (T.functor.app _ y).val).ι =
        rightMappingSpace.toMappingSpace x y ≫ T.diagonal x y ≫ (mappingSpaceOver p _ _ _).ι := by
  obtain ⟨A, h₁, h₂⟩ := rightMappingSpace.exists_cylinder_postcompSpace T.homotopy T.ι₀_homotopy
    x y (x' := x.val) rfl rfl (T.edgeAt y) (T.yonedaEquiv_symm_edgeAt_edge y).symm
  refine ⟨A, h₁, uncurry_injective ?_⟩
  rw [Category.assoc, Category.assoc] at h₂
  refine h₂.trans ?_
  rw [← Category.assoc, CoCartesianTransport.uncurry_comp_diagonal_ι]

/-- The entries of the image of a vertex under the product of a family of transports. -/
private lemma CoCartesianTransport.π_app_piFunctor_app {p : X ⟶ S} {ι : Type v} {s : S _⦋0⦌}
    {r : ι → S _⦋0⦌} {e : ∀ i, Edge s (r i)} (T : ∀ i, CoCartesianTransport p (e i))
    [HasProduct fun i ↦ (fiber p (r i) : SSet.{u})] (y : (fiber p s : SSet.{u}) _⦋0⦌) (i : ι) :
    (Pi.π (fun i ↦ (fiber p (r i) : SSet.{u})) i).app _ ((piFunctor T).app _ y) =
      (T i).functor.app _ y := by
  rw [← NatTrans.comp_app_apply, piFunctor_π]

/-- A map of quasicategories which induces a weak homotopy equivalence of two-sided mapping spaces
also does on right mapping spaces. -/
private lemma isWeakHomotopyEquivalence_rightMappingSpace_map {Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] (f : X ⟶ Y) (x y : X _⦋0⦌)
    [IsWeakHomotopyEquivalence (mappingSpace.map x y f)] :
    IsWeakHomotopyEquivalence (rightMappingSpace.map x y f) := by
  have : IsWeakHomotopyEquivalence
      (rightMappingSpace.map x y f ≫ rightMappingSpace.toMappingSpace _ _) := by
    rw [← rightMappingSpace.toMappingSpace_comp_map]
    infer_instance
  exact .of_postcomp _ (rightMappingSpace.toMappingSpace _ _)

namespace InfinityOperad

variable {p : X ⟶ nerve FinPointed.{u}} {n : FinPointed.{u}}

/-- The coCartesian edges `y ⟶ T i y` of a family of transports along the inert projections. -/
private noncomputable def inertProjectionLifts
    (T : ∀ i : Fin n.len, CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i)))
    (y : (fiber p n.vertex : SSet.{u}) _⦋0⦌) : InertProjectionLifts p n y.val where
  app_eq := fiber.app_coe_obj₀ p _
  color i := ((T i).functor.app _ y).val
  edge i := (T i).edgeAt y
  isCoCartesian i := (T i).isCoCartesian_edgeAt y
  map_edge i := (T i).map_edgeAt_edge y

/-- Composition with an identity edge of the nerve. -/
private lemma homEquiv_ofEq_comp {a b c d : (nerve FinPointed.{u}) _⦋0⦌} (hb : d = a) (hc : d = b)
    (f : Edge b c) :
    nerve.homEquiv ((Edge.id d).ofEq hb hc) ≫ nerve.homEquiv f =
      nerve.homEquiv (f.ofEq (hc.symm.trans hb) rfl) := by
  subst hb hc
  exact (congrArg (· ≫ _) (nerve.homEquiv_id _)).trans (Category.id_comp _)

/-- **The transports along the inert projections of an `∞`-operad are jointly fully faithful.** -/
theorem isWeakHomotopyEquivalence_diagonal [InnerFibration p] [HasSegalEquivalences p]
    (T : ∀ i : Fin n.len, CoCartesianTransport p (nerve.edgeMk (FinPointed.ρ i)))
    (x y : (fiber p n.vertex : SSet.{u}) _⦋0⦌) :
    IsWeakHomotopyEquivalence (Pi.lift fun i ↦ (T i).diagonal x y) := by
  have := quasicategory_of_innerFibration p
  let L := inertProjectionLifts T y
  have hx : n.vertex = p.app _ x.val := (fiber.app_coe_obj₀ p x).symm
  have hy : n.vertex = p.app _ y.val := (fiber.app_coe_obj₀ p y).symm
  let e : Edge (p.app _ x.val) (p.app _ y.val) := (Edge.id n.vertex).ofEq hx hy
  obtain ⟨I, hI⟩ := fiber.exists_iso_rightMappingSpaceOver p x y e rfl
  -- The composition triangles of the transports with the maps `x ⟶ y` of the fibre.
  have hA (i : Fin n.len) : ∃ A : ((fiber p n.vertex : SSet.{u}).rightMappingSpace x y : SSet.{u}) ⟶
        (rightMappingSpace.postcompSpace x.val (L.edge i) : SSet.{u}),
      A ≫ rightMappingSpace.postcompSpace.src x.val (L.edge i) ≫
          (X.rightMappingSpace x.val y.val).ι =
        ((fiber p n.vertex : SSet.{u}).rightMappingSpace x y).ι ≫
          Functor.whiskerLeft SimplexCategory.joinVertex.op (fiber p n.vertex).ι ∧
      A ≫ rightMappingSpace.postcompSpace.tgt x.val (L.edge i) ≫
          rightMappingSpace.toMappingSpace x.val (L.color i) ≫
            (X.mappingSpace x.val (L.color i)).ι =
        rightMappingSpace.toMappingSpace x y ≫ (T i).diagonal x y ≫
          (mappingSpaceOver p _ _ _).ι := (T i).exists_postcompSpace x y
  choose A hA₁ hA₂ using hA
  let s (i : Fin n.len) : (rightMappingSpaceOver p e : SSet.{u}) ⟶
      (rightMappingSpaceOver.postcompSpace (L.edge i) e : SSet.{u}) :=
    rightMappingSpaceOver.postcompSpace.lift _ _ (𝟙 _) (I.inv ≫ A i) (by
      rw [← cancel_mono (X.rightMappingSpace x.val y.val).ι, Category.assoc, Category.assoc, hA₁,
        ← hI, Iso.inv_hom_id_assoc, Category.id_comp])
  obtain ⟨H⟩ := L.exists_homotopy_segalMap x.val e s fun i ↦
    rightMappingSpaceOver.postcompSpace.lift_src _ _ _ _ _
  have hs := (isWeakHomotopyEquivalence_iff_of_homotopy H).2
    (HasSegalEquivalences.isWeakHomotopyEquivalence_segalMap L x.val e)
  -- Compare the two models of mapping spaces over the edges of the base.
  have hσ (i : Fin n.len) : yonedaEquiv (yonedaEquiv.symm (nerve.edgeMk (FinPointed.ρ i)).edge) =
      (nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv ((L.edge i).map p))).edge := by
    rw [homEquiv_ofEq_comp, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact (L.map_edge i).symm
  let c := Limits.Pi.map fun i ↦ rightMappingSpaceOver.toMappingSpaceOver _ (hσ i)
  have hc : IsWeakHomotopyEquivalence c :=
    isWeakHomotopyEquivalence_piMap_of_homotopy_inverse fun i ↦
      rightMappingSpaceOver.exists_homotopy_inverse_toMappingSpaceOver _ (hσ i)
  have key (i : Fin n.len) : I.hom ≫ (s i ≫ rightMappingSpaceOver.postcompSpace.tgt (L.edge i) e
      (Equiv.apply_symm_apply _ _).symm) ≫ rightMappingSpaceOver.toMappingSpaceOver _ (hσ i) =
        rightMappingSpace.toMappingSpace x y ≫ (T i).diagonal x y := by
    refine (cancel_mono (mappingSpaceOver p _ _ _).ι).1 ?_
    simp only [Category.assoc, rightMappingSpaceOver.toMappingSpaceOver_ι,
      rightMappingSpaceOver.postcompSpace.tgt_ι_assoc, s,
      rightMappingSpaceOver.postcompSpace.lift_ι_assoc, Iso.hom_inv_id_assoc]
    exact hA₂ i
  have key' : I.hom ≫ (Pi.lift fun i ↦ s i ≫ rightMappingSpaceOver.postcompSpace.tgt (L.edge i) e
      (Equiv.apply_symm_apply _ _).symm) ≫ c =
        rightMappingSpace.toMappingSpace x y ≫ Pi.lift fun i ↦ (T i).diagonal x y := by
    refine Pi.hom_ext _ _ fun i ↦ Eq.trans ?_ ((key i).trans ?_)
    · simp only [c, Category.assoc, Limits.Pi.map_π, limit.lift_π_assoc, Fan.mk_π_app]
    · exact ((Category.assoc _ _ _).trans (congrArg _
        (Limits.Pi.lift_comp_π (fun i ↦ (T i).diagonal x y) i))).symm
  have h₁ := @IsWeakHomotopyEquivalence.comp _ _ _ _ c hs hc
  have h₂ := @IsWeakHomotopyEquivalence.comp _ _ _ I.hom _ inferInstance h₁
  have : IsWeakHomotopyEquivalence (rightMappingSpace.toMappingSpace x y ≫
      Pi.lift fun i ↦ (T i).diagonal x y) := key' ▸ h₂
  exact .of_precomp (rightMappingSpace.toMappingSpace x y) _

/-- **An `∞`-operad that is a coCartesian fibration satisfies the Segal condition on fibres.** -/
theorem isSegal [InfinityOperad p] [HasSegalEquivalences p] [CoCartesianFibration p] :
    IsSegal p := by
  have := quasicategory_of_innerFibration p
  refine (isSegal_iff p).2 fun n ↦ ?_
  have hT := fun i : Fin n.len ↦
    CoCartesianFibration.nonempty_coCartesianTransport p (nerve.edgeMk (FinPointed.ρ i))
  let T (i : Fin n.len) := (hT i).some
  have : Quasicategory (fiber p n.vertex : SSet.{u}) := fiber.quasicategory p _
  have : Quasicategory (fiber p (FinPointed.mk 1).vertex : SSet.{u}) :=
    fiber.quasicategory p _
  have : Quasicategory (∏ᶜ fun _ : Fin n.len ↦ (fiber p (FinPointed.mk 1).vertex : SSet.{u})) :=
    quasicategory_piObj _
  refine ⟨T, (QCat.isCategoricalEquivalence_iff _).2 ⟨fun x y ↦ ?_, fun z ↦ ?_⟩⟩
  · have := CoCartesianTransport.isWeakHomotopyEquivalence_mappingSpace_map_piFunctor T x y
      (isWeakHomotopyEquivalence_diagonal T x y)
    exact isWeakHomotopyEquivalence_rightMappingSpace_map (CoCartesianTransport.piFunctor T) x y
  · -- Represent the entries of `z` by a vertex `y` over `⟨n⟩`, and compare the coCartesian edges
    -- from `y` to the entries of `z` with those of the transports.
    let c (i : Fin n.len) := (Pi.π (fun _ : Fin n.len ↦
      (fiber p (FinPointed.mk 1).vertex : SSet.{u})) i).app _ z
    obtain ⟨y, L, hL⟩ := InfinityOperad.exists_inertProjectionLifts (p := p) n (fun i ↦ (c i).val)
      fun i ↦ fiber.app_coe_obj₀ p _
    obtain ⟨y, rfl⟩ : ∃ y' : (fiber p n.vertex : SSet.{u}) _⦋0⦌, y'.val = y :=
      ⟨_, fiber.coe_basePoint p L.app_eq⟩
    have hg (i : Fin n.len) : ∃ g : Edge ((T i).functor.app _ y) (c i), g.IsEquivalence := by
      have hi : L.color i = (c i).val := congrFun hL i
      obtain ⟨g, hg, -⟩ := Edge.IsCoCartesian.exists_isEquivalence (y' := c i)
        (f' := (L.edge i).ofEq rfl hi) ((T i).isCoCartesian_edgeAt y)
        ((L.isCoCartesian i).of_edge_eq rfl)
        ((L.map_edge i).trans ((T i).map_edgeAt_edge y).symm)
      exact ⟨g, hg⟩
    choose g hg using hg
    obtain ⟨G, hG⟩ := Edge.exists_map_π_eq
      (p₀ := (CoCartesianTransport.piFunctor T).app _ y) (p₁ := z) fun i ↦
        (g i).ofEq (CoCartesianTransport.π_app_piFunctor_app T y i).symm rfl
    exact ⟨y, G, (Edge.isEquivalence_iff_forall_isEquivalence_map_π G).2 fun i ↦ by
      rw [hG]
      exact (Edge.isEquivalence_ofEq_iff _ _).2 (hg i)⟩

/-- **An `∞`-operad that is a coCartesian fibration is a symmetric monoidal quasicategory.** -/
theorem symmetricMonoidal [InfinityOperad p] [HasSegalEquivalences p] [CoCartesianFibration p] :
    SymmetricMonoidal p where
  isSegal := isSegal

end InfinityOperad

end SSet
