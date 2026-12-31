/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.TensorColimits
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FamilyColimit
public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.AccessibleFunctor.Constant
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Families
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FiberColimit
import TauCeti.AlgebraicTopology.Quasicategory.CardinalSmallColimit
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Invariance
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.MonoidProduct
import TauCeti.AlgebraicTopology.Quasicategory.ColimitSketch.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeEquivalence
import TauCeti.AlgebraicTopology.Quasicategory.Limit.ColimitCoconeUniqueness
import TauCeti.AlgebraicTopology.Quasicategory.Limit.SplitCoequalizer
import TauCeti.AlgebraicTopology.Quasicategory.SplitDiagram

/-!
# Realizations in a symmetric monoidal quasicategory

Let `q : C^⊗ ⟶ N(Fin_*)` be a symmetric monoidal quasicategory whose underlying quasicategory `C`
has geometric realizations, and let `a ⊗ -` preserve them for all `a`. Then `q` has fibrewise
realizations (`SSet.HasFiberwiseRealizations`): every simplicial object of a fibre `C^⊗_⟨n⟩ ≃ C^n`
has a colimit in the fibre, which is also a colimit in `C^⊗`. This is the hypothesis under which
modules over commutative algebras form a coCartesian fibration (`SSet.modules`).

The functors `C^m ⟶ C^n` given by the maps of `Fin_*` preserve realizations in each variable, hence
simultaneously, since `Δ^op` is sifted. So realizations in the fibres are preserved by the
pushforward along edges of `N(Fin_*)`, and therefore are colimits in `C^⊗`.

## Main results

* `SSet.isColimitCocone_of_forall_proj`, `SSet.IsColimitCocone.comp_proj`: colimits in a product.
* `SSet.PreservesProductColimits.isColimitCocone_comp_map`: the operations of a homotopy commutative
  monoid preserve sifted colimits.
* `SSet.PreservesTensorColimits.isColimitCocone_comp_transport`: sifted colimits in the fibres are
  preserved by the transport functors.
* `SSet.PreservesTensorColimits.hasFiberwiseRealizations`: the criterion.

## References

* J. Lurie, *Higher Algebra*, Proposition 3.2.3.1.
-/

public section

universe w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite Simplicial
  TauCeti Limits

namespace SSet

section Product

variable {J : Type} {A : J → SSet.{u}} {K : SSet.{u}}

/-- A cocone in a product is a colimit cocone if its components are. -/
theorem isColimitCocone_of_forall_proj {ψ : join K Δ[0] ⟶ piObj A}
    (h : ∀ j, IsColimitCocone (ψ ≫ piObj.proj A j)) : IsColimitCocone ψ := by
  rw [isColimitCocone_iff_rlp]
  intro U V i hi
  refine ⟨fun {f g} sq ↦ ?_⟩
  have w := congrArg (fun k ↦ (coslice.homEquiv k).val) sq.w
  rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Category.comp_id] at w
  have H (j) : ∃ l : V ⟶ coslice (ψ ≫ piObj.proj A j),
      join.map (𝟙 _) i ≫ (coslice.homEquiv l).val = (coslice.homEquiv f).val ≫ piObj.proj A j ∧
      join.map (join.inl _ _) (𝟙 _) ≫ (coslice.homEquiv l).val =
        (coslice.homEquiv g).val ≫ piObj.proj A j := by
    let f' : U ⟶ coslice (ψ ≫ piObj.proj A j) := coslice.homEquiv.symm
      ⟨(coslice.homEquiv f).val ≫ piObj.proj A j, by rw [reassoc_of% (coslice.homEquiv f).property]⟩
    let g' : V ⟶ coslice (join.inl _ _ ≫ ψ ≫ piObj.proj A j) := coslice.homEquiv.symm
      ⟨(coslice.homEquiv g).val ≫ piObj.proj A j, by
        rw [reassoc_of% (coslice.homEquiv g).property]⟩
    have sq' : CommSq f' i (coslice.map (join.inl K Δ[0]) (𝟙 _) (by simp)) g' :=
      ⟨coslice.hom_ext (by
        rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, Category.comp_id, reassoc_of% w])⟩
    have := (isColimitCocone_iff_rlp _).1 (h j) i hi
    refine ⟨sq'.lift, ?_, ?_⟩
    · have := congrArg (fun k ↦ (coslice.homEquiv k).val) sq'.fac_left
      simpa only [coslice.homEquiv_comp_coe, f', Equiv.apply_symm_apply] using this
    · have := congrArg (fun k ↦ (coslice.homEquiv k).val) sq'.fac_right
      simpa only [coslice.homEquiv_comp_map_coe, g', Equiv.apply_symm_apply, Category.comp_id]
        using this
  choose l hl hl' using H
  refine ⟨⟨⟨coslice.homEquiv.symm ⟨piObj.lift fun j ↦ (coslice.homEquiv (l j)).val,
    piObj.hom_ext fun j ↦ (coslice.homEquiv (l j)).property⟩, coslice.hom_ext ?_,
    coslice.hom_ext ?_⟩⟩⟩
  · rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply]
    exact piObj.hom_ext hl
  · rw [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, Category.comp_id]
    exact piObj.hom_ext hl'

/-- If the factors of a product have colimits of a shape, then the components of a colimit cocone in
the product are colimit cocones. -/
theorem IsColimitCocone.comp_proj [∀ j, (A j).Quasicategory] {ψ : join K Δ[0] ⟶ piObj A}
    (hψ : IsColimitCocone ψ)
    (hA : ∀ j (f : K ⟶ A j), ∃ φ : join K Δ[0] ⟶ A j, join.inl _ _ ≫ φ = f ∧ IsColimitCocone φ)
    (j : J) : IsColimitCocone (ψ ≫ piObj.proj A j) := by
  choose χ hχ hχ' using fun j ↦ hA j (join.inl _ _ ≫ ψ ≫ piObj.proj A j)
  have h := hψ.equivalentFunctors (ψ := piObj.lift χ) (isColimitCocone_of_forall_proj hχ')
    (piObj.hom_ext fun j ↦ (Category.assoc _ _ _).trans (hχ j).symm)
  exact (h.comp_right (piObj.proj A j)).isColimitCocone_iff.2 (hχ' j)

/-- Categorical equivalences reflect colimit cocones. -/
lemma QCat.IsCategoricalEquivalence.isColimitCocone_comp_iff {U V : QCat.{u}} {F : U ⟶ V}
    (hF : QCat.IsCategoricalEquivalence F) (φ : join K Δ[0] ⟶ U.obj) :
    IsColimitCocone (φ ≫ F.hom) ↔ IsColimitCocone φ := by
  have hp := hF.preservesColimitsOfShapes (fun _ : Unit ↦ K)
  refine ⟨fun h ↦ ?_, hp () φ⟩
  obtain ⟨d, hd, -⟩ := hF.exists_isColimit (join.inl _ _ ≫ φ)
    ⟨_, (isColimitCocone_iff_of_eq (by simp)).1 h⟩
  have hd' := (isColimitCocone_iff d).2 hd
  have h' : EquivalentFunctors (φ ≫ F.hom) ((coslice.objEquiv d).val ≫ F.hom) :=
    h.equivalentFunctors (hp () _ hd') (by
      rw [← Category.assoc, ← Category.assoc, (coslice.objEquiv d).property])
  exact (EquivalentFunctors.of_comp_right (k := F.hom) hF h').isColimitCocone_iff.2 hd'

end Product

section Monoid

variable {ι : Type w'} {S : ι → SSet.{u}} {M : FinPointed.{u} ⥤ SSet.{u}}
  [∀ n, Quasicategory (M.obj n)]

/-- **The operations of a commutative monoid preserve sifted colimits.** Let `M` be a homotopy
commutative monoid, given by a functor on finite pointed sets with the Segal condition, whose
multiplication preserves colimits of a sifted shape in each variable. Then all functors `M f`
preserve them. -/
theorem PreservesProductColimits.isColimitCocone_comp_map
    (hS : ∀ n : FinPointed.{u}, QCat.IsCategoricalEquivalence (X := ⟨M.obj n, inferInstance⟩)
      (Y := ⟨piObj fun _ : Fin n.len ↦ M.obj (.mk 1), inferInstance⟩)
        (ObjectProperty.homMk (piObj.lift fun i ↦ M.map (FinPointed.ρ i))))
    (h : PreservesProductColimits S M) (hC : HasColimitsOfShapes S (M.obj (.mk 1))) {i : ι}
    [(S i).Quasicategory] [IsSifted (S i)]
    (h₀ : ∀ d : M.obj (.mk 1) _⦋0⦌, IsColimitCocone (const d : join (S i) Δ[0] ⟶ _))
    {m n : FinPointed.{u}} (f : m ⟶ n) {ψ : join (S i) Δ[0] ⟶ M.obj m} (hψ : IsColimitCocone ψ) :
    IsColimitCocone (ψ ≫ M.map f) := by
  refine ((hS n).isColimitCocone_comp_iff _).1 (isColimitCocone_of_forall_proj fun j ↦ ?_)
  obtain ⟨g, hg, hg'⟩ := (isMultilinearMonoid_iff S M).1 (h.isMultilinearMonoid hS) f j
  have hg' : EquivalentFunctors (M.map f ≫ M.map (FinPointed.ρ j))
    (piObj.lift (fiberProjections M f j) ≫ g) := hg'
  refine (hg'.comp_left ψ).isColimitCocone_iff.2 ?_
  rw [← Category.assoc]
  refine isColimitCocone_comp_of_isContinuous_pi h₀ hg fun k ↦ ?_
  exact IsColimitCocone.comp_proj (((hS m).isColimitCocone_comp_iff _).2 hψ) (fun _ ↦ hC i) k.val

end Monoid

section Tensor

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- The shape of simplicial objects is connected: the object `[0]` has an edge to every object. -/
lemma simplicialShape.isConnected : simplicialShape.{u}.IsConnected := by
  have h (k : simplicialShape.{u} _⦋0⦌) :
      π₀.mk (X := simplicialShape.{u}) ⟨nerveEquiv.symm (op ⦋0⦌)⟩ = π₀.mk k := by
    obtain ⟨k⟩ := k
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective k
    let e := nerve.edgeMk (SimplexCategory.isTerminalZero.from n.unop).op
    exact π₀.sound (Edge.mk ⟨e.edge⟩ (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))
  refine (isConnected_iff _).2 ⟨⟨fun a b ↦ ?_⟩, ⟨⟨nerveEquiv.symm (op ⦋0⦌)⟩⟩⟩
  obtain ⟨a, rfl⟩ := π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := π₀.mk_surjective b
  exact (h a).symm.trans (h b)

/-- If the underlying quasicategory of `q` has colimits of a shape, then so do the values of the
strict model of `q`. -/
private lemma strictModel.exists_isColimitCocone [SymmetricMonoidal q] {K : SSet.{u}}
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (fiber q (FinPointed.mk 1).vertex))
    {n : FinPointed.{u}} (d : K ⟶ (strictModel q).obj n) :
    ∃ φ : join K Δ[0] ⟶ (strictModel q).obj n, join.inl _ _ ≫ φ = d ∧ IsColimitCocone φ := by
  have hS := strictModel.isCategoricalEquivalence_segal q SymmetricMonoidal.isSegal
  have he n := strictModel.isCategoricalEquivalence_eval q n
  let M := strictModel q
  have hM₁ (d : K ⟶ M.obj (.mk 1)) :
      ∃ φ : join K Δ[0] ⟶ M.obj (.mk 1), join.inl _ _ ≫ φ = d ∧ IsColimitCocone φ := by
    obtain ⟨φ, hφ, hφ'⟩ := hC ⟨⟩ (d ≫ strictModel.eval q (.mk 1))
    obtain ⟨c, hc, -⟩ := (he (.mk 1)).exists_isColimit d ⟨_, (isColimitCocone_iff_of_eq hφ).1 hφ'⟩
    exact ⟨_, (coslice.objEquiv c).property, (isColimitCocone_iff c).2 hc⟩
  choose φ hφ hφ' using fun i : Fin n.len ↦ hM₁ (d ≫ M.map (FinPointed.ρ i))
  obtain ⟨c, hc, -⟩ := (hS n).exists_isColimit d
    ⟨_, (isColimitCocone_iff_of_eq (φ := piObj.lift φ)
      (f := d ≫ piObj.lift fun i ↦ M.map (FinPointed.ρ i))
      (piObj.hom_ext fun i ↦ hφ i)).1
      (isColimitCocone_of_forall_proj hφ')⟩
  exact ⟨_, (coslice.objEquiv c).property, (isColimitCocone_iff c).2 hc⟩

/-- The transport functors of a symmetric monoidal quasicategory preserve colimits of a sifted
shape `K` if constant cocones of shape `K` are colimit cocones. -/
private lemma isColimitCocone_comp_transport_of_const [SymmetricMonoidal q]
    {K : SSet.{u}} [K.Quasicategory] [IsSifted K]
    (h : PreservesTensorColimits (fun _ : PUnit.{1} ↦ K) q)
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (fiber q (FinPointed.mk 1).vertex))
    (h₀ : ∀ d : (strictModel q).obj (.mk 1) _⦋0⦌, IsColimitCocone (const d : join K Δ[0] ⟶ _))
    {s t : (nerve FinPointed.{u}) _⦋0⦌} {e : Edge s t}
    (F : CoCartesianTransport q e) {φ : join K Δ[0] ⟶ (fiber q s : SSet)}
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ F.functor) := by
  have hS := strictModel.isCategoricalEquivalence_segal q SymmetricMonoidal.isSegal
  have he n := strictModel.isCategoricalEquivalence_eval q n
  let M := strictModel q
  obtain ⟨m, rfl⟩ : ∃ m, FinPointed.vertex m = s := nerveEquiv.symm.surjective s
  obtain ⟨n, rfl⟩ : ∃ n, FinPointed.vertex n = t := nerveEquiv.symm.surjective t
  have (n : FinPointed.{u}) : Quasicategory (fiber q n.vertex : SSet) := inferInstance
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  -- Lift the cocone to the strict model.
  have sq : CommSq (initial.to _) (initial.to _) (strictModel.eval q m) φ :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have := strictModel.rlp_eval q m (initial.to (join K Δ[0])) (.infer_property _)
  obtain ⟨ψ, rfl⟩ : ∃ ψ, ψ ≫ strictModel.eval q m = φ := ⟨sq.lift, sq.fac_right⟩
  have hψ := ((he m).isColimitCocone_comp_iff _).1 hφ
  have h₂ : EquivalentFunctors (strictModel.eval q m ≫ F.functor)
      (M.map f ≫ strictModel.eval q n) :=
    EquivalentFunctors.iff_exists_edge.2 (strictModel.exists_isEquivalence_map_eval q f F)
  rw [Category.assoc]
  refine (h₂.comp_left ψ).isColimitCocone_iff.2 ?_
  rw [← Category.assoc]
  refine ((he n).isColimitCocone_comp_iff _).2 ?_
  exact h.preservesProductColimits.isColimitCocone_comp_map (i := ⟨⟩) hS
    (fun _ ↦ strictModel.exists_isColimitCocone hC) h₀ f hψ

/-- **The transports of a symmetric monoidal quasicategory preserve sifted colimits.** Let `K` be a
sifted and weakly contractible quasicategory, such that the underlying quasicategory of `q` has
colimits of shape `K` which are preserved by `a ⊗ -` for all `a`. Then all transport functors of
`q` preserve colimits of shape `K`. -/
theorem PreservesTensorColimits.isColimitCocone_comp_transport [SymmetricMonoidal q]
    {K : SSet.{u}} [K.Quasicategory] [IsSifted K] [IsWeaklyContractible K]
    (h : PreservesTensorColimits (fun _ : PUnit.{1} ↦ K) q)
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (fiber q (FinPointed.mk 1).vertex))
    {s t : (nerve FinPointed.{u}) _⦋0⦌} {e : Edge s t}
    (F : CoCartesianTransport q e) {φ : join K Δ[0] ⟶ (fiber q s : SSet)}
    (hφ : IsColimitCocone φ) : IsColimitCocone (φ ≫ F.functor) :=
  isColimitCocone_comp_transport_of_const h hC
    (fun d ↦ isColimitCocone_const_of_isWeaklyContractible d) F hφ

/-- A symmetric monoidal quasicategory has fibrewise colimits of a connected sifted shape `K` if
its tensor product preserves them and constant cocones of shape `K` are colimit cocones. -/
private lemma hasFiberwiseColimits_of_const [SymmetricMonoidal q]
    {K : SSet.{u}} [K.Quasicategory] [IsSifted K] [K.IsConnected]
    (h : PreservesTensorColimits (fun _ : PUnit.{1} ↦ K) q)
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (fiber q (FinPointed.mk 1).vertex))
    (h₀ : ∀ d : (strictModel q).obj (.mk 1) _⦋0⦌, IsColimitCocone (const d : join K Δ[0] ⟶ _)) :
    HasFiberwiseColimits K q := by
  have : CoCartesianFibration q := SymmetricMonoidal.toCoCartesianFibration
  have : X.Quasicategory := quasicategory_of_innerFibration q
  have he n := strictModel.isCategoricalEquivalence_eval q n
  refine hasFiberwiseColimits_iff.2 fun b d hd ↦ ?_
  obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective b
  -- Lift the diagram to the strict model.
  have sq : CommSq (initial.to _) (initial.to _) (strictModel.eval q n) (fiber.lift d q _ hd) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  have := strictModel.rlp_eval q n (initial.to K) (.infer_property _)
  obtain ⟨ψ, hψ, hψ'⟩ := strictModel.exists_isColimitCocone hC sq.lift
  have hψ₁ : join.inl _ _ ≫ ψ ≫ strictModel.eval q n = fiber.lift d q _ hd := by
    rw [reassoc_of% hψ, sq.fac_right]
  refine ⟨(ψ ≫ strictModel.eval q n) ≫ (fiber q _).ι, ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (fiber q _).ι) hψ₁).trans (fiber.lift_ι _ _ _ _))
  · refine isColimitCocone_comp_fiber_ι _ fun b' e ψ' hψ'' ↦ ?_
    obtain ⟨F⟩ := CoCartesianFibration.exists_transport q e
    refine ((F.isCoCartesianPushforward (ψ ≫ strictModel.eval q n)).equivalentFunctors
      hψ'').isColimitCocone_iff.1 ?_
    exact isColimitCocone_comp_transport_of_const h hC h₀ F
      (((he n).isColimitCocone_comp_iff _).2 hψ')
  · exact (Category.assoc _ _ _).trans
      ((congrArg ((ψ ≫ strictModel.eval q n) ≫ ·) (fiber.ι_comp q _)).trans (comp_const _ _))

/-- **Sifted colimits in a symmetric monoidal quasicategory.** Let `K` be a sifted and weakly
contractible quasicategory, such that the underlying quasicategory of `q` has colimits of shape `K`
which are preserved by `a ⊗ -` for all `a`. Then `q` has fibrewise colimits of shape `K`. -/
theorem PreservesTensorColimits.hasFiberwiseColimits [SymmetricMonoidal q]
    {K : SSet.{u}} [K.Quasicategory] [IsSifted K] [IsWeaklyContractible K]
    (h : PreservesTensorColimits (fun _ : PUnit.{1} ↦ K) q)
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ K) (fiber q (FinPointed.mk 1).vertex)) :
    HasFiberwiseColimits K q :=
  hasFiberwiseColimits_of_const h hC fun d ↦ isColimitCocone_const_of_isWeaklyContractible d

/-- **Realizations in a symmetric monoidal quasicategory.** Let `q` be a symmetric monoidal
quasicategory whose underlying quasicategory has geometric realizations, and let `a ⊗ -` preserve
them for all `a`. Then `q` has fibrewise realizations. -/
theorem PreservesTensorColimits.hasFiberwiseRealizations [SymmetricMonoidal q]
    (h : PreservesTensorColimits (fun _ : PUnit.{1} ↦ simplicialShape.{u}) q)
    (hC : HasColimitsOfShapes (fun _ : PUnit.{1} ↦ simplicialShape.{u})
      (fiber q (FinPointed.mk 1).vertex)) : HasFiberwiseRealizations q :=
  have : IsSifted simplicialShape.{u} := isSifted_uliftFunctor_nerve_simplexCategory_op
  have := simplicialShape.isConnected.{u}
  hasFiberwiseColimits_of_const h hC fun d ↦ simplicialShape.isColimitCocone_const d

end Tensor

end SSet
