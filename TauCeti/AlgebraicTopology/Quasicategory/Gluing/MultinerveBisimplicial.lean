/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.DiagonalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.GridFunctoriality
public import TauCeti.AlgebraicTopology.Quasicategory.Gluing.MultinerveSplit

/-!
# The bisimplicial sets of cartesian multigrids in a quasicategory

Let `C` be a quasicategory with pullbacks, and let `E₁`, `E₂` and `E k` be classes of edges of `C`,
with `E₁` and `E₂` contained in a geometric setup `E₀`. For every `m` consider the simplicial set of
diagrams on the multi-indices of size `m`, and in it the cartesian multigrids for the classes `E k`
and the cartesian transformations between them. Its simplices with edges in `E₀`, and its grids of
pullback squares with edges in `E₁` and `E₂`, form two bisimplicial sets. Their diagonals are the
cartesian multinerves for the classes `E₀, E k` and `E₁, E₂, E k`.

## Main declarations

* `SSet.multigridBase`, `SSet.multigridSquares`: the two bisimplicial sets.
* `SSet.multigridSquaresToBase`: restriction to the diagonal of the two directions.
* `SSet.cartesianMultinerveDiagonal`: the map of cartesian multinerves which restricts to the
  diagonal of the first two directions.
* `SSet.cartesianMultinerveToBase`, `SSet.cartesianMultinerveToSquares`: the isomorphisms from the
  cartesian multinerves to the diagonals of the two bisimplicial sets.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite MonoidalClosed
  CategoryTheory.nerve TauCeti

namespace SSet

variable {C : SSet.{u}}

section Pre

variable {K K' : SSet.{u}}

/-- Restriction along a map of simplicial sets restricts naturality squares. -/
lemma naturalitySquare_pre_app (g : K ⟶ K') (k : K _⦋1⦌) (α : ((ihom K').obj C) _⦋1⦌) :
    naturalitySquare k (((pre g).app C).app _ α) = naturalitySquare (g.app _ k) α := by
  rw [naturalitySquare, naturalitySquare, ← yonedaEquiv_symm_comp, ← yonedaEquiv_symm_comp]
  have h := id_tensor_pre_app_comp_ev g C
  rw [← Category.comp_id (yonedaEquiv.symm k), ← tensorHom_comp_tensorHom, Category.assoc,
    id_tensorHom, h, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.comp_id]

/-- Restriction along a map of simplicial sets preserves cartesian transformations. -/
lemma pre_app_mem_cartesianEdges (g : K ⟶ K') {E : Set (C _⦋1⦌)} {α : ((ihom K').obj C) _⦋1⦌}
    (hα : α ∈ cartesianEdges K' E) : ((pre g).app C).app _ α ∈ cartesianEdges K E := by
  refine ⟨fun x ↦ ?_, fun k ↦ ?_⟩
  · rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pre_app_comp_evalAt]
    exact hα.1 _
  · rw [naturalitySquare_pre_app]
    exact hα.2 _

lemma ihomObj₀Equiv_pre_app (g : K ⟶ K') (F : ((ihom K').obj C) _⦋0⦌) :
    ihomObj₀Equiv K C (((pre g).app C).app _ F) = g ≫ ihomObj₀Equiv K' C F := by
  obtain ⟨F, rfl⟩ := (ihomObj₀Equiv K' C).symm.surjective F
  rw [pre_app_app_ihomObj₀Equiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Pre

variable {κ : Type u} {L : Set κ} {n m : ℕ} {E₀ E₁ E₂ : Set (C _⦋1⦌)} {E : κ → Set (C _⦋1⦌)}

variable (E) in
/-- The property of a vertex of the simplicial set of diagrams on multi-indices of being a cartesian
multigrid. -/
def IsMultigridVertex (F : ((ihom (nerve (MultiIndex L n))).obj C) _⦋0⦌) : Prop :=
  IsCartesianMultigrid E (ihomObj₀Equiv _ C F)

lemma IsMultigridVertex.pre_app {F : ((ihom (nerve (MultiIndex L n))).obj C) _⦋0⦌}
    (hF : IsMultigridVertex E F) (θ : Fin (m + 1) →o Fin (n + 1)) :
    IsMultigridVertex E (((pre (multiIndexMap L θ)).app C).app _ F) := by
  rw [IsMultigridVertex, ihomObj₀Equiv_pre_app]
  exact IsCartesianMultigrid.map_comp hF θ

section Base

variable (L E₀ E) in
/-- The chains of cartesian transformations with components in `E₀` between cartesian multigrids of
all sizes. -/
noncomputable def multigridBase : SimplicialObject SSet.{u} where
  obj k := (gridBase (cartesianEdges (nerve (MultiIndex L k.unop.len)) E₀)
    (IsMultigridVertex (L := L) (n := k.unop.len) E) : SSet)
  map θ := gridBaseMap ((pre (multiIndexMap L θ.unop.toOrderHom)).app C)
    (fun _ h ↦ pre_app_mem_cartesianEdges _ h) fun _ h ↦ h.pre_app _
  map_id k := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    exact congrArg (fun f : (ihom (nerve (MultiIndex L k.unop.len))).obj C ⟶ _ ↦ f.app n x.val)
      (congrArg (fun f ↦ f.app C) (pre_id (nerve (MultiIndex L k.unop.len))))
  map_comp {j k l} θ θ' := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    exact congrArg (fun f : (ihom (nerve (MultiIndex L j.unop.len))).obj C ⟶ _ ↦ f.app n x.val)
      (congrArg (fun f ↦ f.app C) (pre_map (multiIndexMap L θ'.unop.toOrderHom)
        (multiIndexMap L θ.unop.toOrderHom)))

end Base

section Squares

variable [Quasicategory C] (hC : IsGeometricSetup C Set.univ)

include hC in
/-- Reindexing preserves the pullback squares of cartesian transformations between cartesian
multigrids. -/
lemma comp_pre_mem_cartesianSquaresOn (θ : Fin (m + 1) →o Fin (n + 1))
    {σ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (ihom (nerve (MultiIndex L n))).obj C}
    (hσ : σ ∈ cartesianSquaresOn (cartesianEdges _ E₁) (cartesianEdges _ E₂)
      (IsMultigridVertex E)) :
    σ ≫ (pre (multiIndexMap L θ)).app C ∈ cartesianSquaresOn (cartesianEdges _ E₁)
      (cartesianEdges _ E₂) (IsMultigridVertex E) := by
  obtain ⟨⟨⟨h₁, h₂⟩, h⟩, hP⟩ := mem_cartesianSquaresOn_iff.1 hσ
  refine mem_cartesianSquaresOn_iff.2 ⟨⟨⟨fun b ↦ ?_, fun a ↦ ?_⟩, ?_⟩, fun a b ↦ ?_⟩
  · rw [square.edgeFst_comp_edge]
    exact pre_app_mem_cartesianEdges _ (h₁ b)
  · rw [square.edgeSnd_comp_edge]
    exact pre_app_mem_cartesianEdges _ (h₂ a)
  · refine (isPullbackSquare_iff_forall_evalAt hC).2 fun x ↦ ?_
    rw [Category.assoc, pre_app_comp_evalAt]
    exact (isPullbackSquare_iff_forall_evalAt hC).1 h _
  · rw [square.vertex_comp]
    exact (hP a b).pre_app θ

variable (L E₁ E₂ E) in
/-- The grids of pullback squares of cartesian transformations with components in `E₁` and `E₂`
between cartesian multigrids of all sizes. -/
noncomputable def multigridSquares : SimplicialObject SSet.{u} where
  obj k := squareNerve (cartesianSquaresOn (cartesianEdges (nerve (MultiIndex L k.unop.len)) E₁)
    (cartesianEdges (nerve (MultiIndex L k.unop.len)) E₂)
      (IsMultigridVertex (L := L) (n := k.unop.len) E))
  map θ := squareNerveMap ((pre (multiIndexMap L θ.unop.toOrderHom)).app C)
    fun _ h ↦ comp_pre_mem_cartesianSquaresOn hC _ h
  map_id k := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    exact (congrArg (x.val ≫ ·) (congrArg (fun f ↦ f.app C)
      (pre_id (nerve (MultiIndex L k.unop.len))))).trans (Category.comp_id _)
  map_comp {j k l} θ θ' := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    exact (congrArg (x.val ≫ ·) (congrArg (fun f ↦ f.app C)
      (pre_map (multiIndexMap L θ'.unop.toOrderHom) (multiIndexMap L θ.unop.toOrderHom)))).trans
        (Category.assoc _ _ _).symm

variable (hE₀ : IsGeometricSetup C E₀) (h₁₀ : E₁ ⊆ E₀) (h₂₀ : E₂ ⊆ E₀)

variable (L E) in
/-- Restriction to the diagonal of the grids of cartesian transformations. -/
noncomputable def multigridSquaresToBase :
    multigridSquares L E₁ E₂ E hC ⟶ multigridBase L E₀ E where
  app k := Subcomplex.lift (squareNerveToBase _)
    (range_squareNerveToBase_cartesianSquaresOn_le (isGeometricSetup_cartesianEdges _ hC hE₀)
      (cartesianEdges_mono h₁₀) (cartesianEdges_mono h₂₀))
  naturality j k θ := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_)
    exact diagonalSimplex_comp ((pre (multiIndexMap L θ.unop.toOrderHom)).app C) x.val

end Squares

section Reindex

/-- The monotone map on lifted chains given by a monotone map of chains. -/
def upMap (θ : Fin (m + 1) →o Fin (n + 1)) :
    ULift.{u} (Fin (m + 1)) →o ULift.{u} (Fin (n + 1)) :=
  ⟨fun i ↦ ⟨θ i.down⟩, fun _ _ h ↦ ULift.up_le.2 (θ.monotone (ULift.down_le.2 h))⟩

/-- The monotone map on lifted grids given by a monotone map of chains. -/
def upMap₂ (θ : Fin (m + 1) →o Fin (n + 1)) :
    ULift.{u} (Fin (m + 1) × Fin (m + 1)) →o ULift.{u} (Fin (n + 1) × Fin (n + 1)) :=
  ⟨fun i ↦ ⟨(θ i.down.1, θ i.down.2)⟩, fun _ _ h ↦ ULift.up_le.2
    ⟨θ.monotone (ULift.down_le.2 h).1, θ.monotone (ULift.down_le.2 h).2⟩⟩

variable (n) in
/-- The diagonal of the grid. -/
def upDiagonal : ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (n + 1) × Fin (n + 1)) :=
  ⟨fun i ↦ ⟨(i.down, i.down)⟩, fun i j h ↦ by
    have := ULift.down_le.2 h
    exact ULift.up_le.2 ⟨this, this⟩⟩

lemma sliceDiagram_multiIndexMap (θ : Fin (m + 1) →o Fin (n + 1))
    (F : nerve (MultiIndex (some '' L) n) ⟶ C) :
    sliceDiagram (OrderHom.ofClass (splitIso L m)) (multiIndexMap (some '' L) θ ≫ F) =
      nerveMap (upMap θ).monotone.functor ≫ sliceDiagram (OrderHom.ofClass (splitIso L n)) F ≫
        (pre (multiIndexMap L θ)).app C :=
  sliceDiagram_nerveMap _ _ (MultiIndex.map L θ).monotone (upMap θ).monotone
    (MultiIndex.map (some '' L) θ).monotone (fun _ _ ↦ funext fun i ↦ by cases i <;> rfl) F

lemma sliceDiagram_multiIndexMap₂ (θ : Fin (m + 1) →o Fin (n + 1))
    (F : nerve (MultiIndex (some '' (some '' L)) n) ⟶ C) :
    sliceDiagram (OrderHom.ofClass (splitIso₂ L m)) (multiIndexMap (some '' (some '' L)) θ ≫ F) =
      nerveMap (upMap₂ θ).monotone.functor ≫ sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F ≫
        (pre (multiIndexMap L θ)).app C :=
  sliceDiagram_nerveMap _ _ (MultiIndex.map L θ).monotone (upMap₂ θ).monotone
    (MultiIndex.map (some '' (some '' L)) θ).monotone
    (fun _ _ ↦ funext fun i ↦ by rcases i with _ | _ | _ <;> rfl) F

/-- The nerve of the map which repeats the first coordinate. -/
def duplicateMap (L : Set κ) (n : ℕ) :
    nerve (MultiIndex (some '' L) n) ⟶ nerve (MultiIndex (some '' (some '' L)) n) :=
  nerveMap (MultiIndex.duplicate L n)

lemma multiIndexMap_comp_duplicateMap (θ : Fin (m + 1) →o Fin (n + 1)) :
    multiIndexMap (some '' L) θ ≫ duplicateMap L n =
      duplicateMap L m ≫ multiIndexMap (some '' (some '' L)) θ :=
  congrArg nerveMap (MultiIndex.duplicate_comp_map L θ).symm

lemma sliceDiagram_duplicateMap (F : nerve (MultiIndex (some '' (some '' L)) n) ⟶ C) :
    sliceDiagram (OrderHom.ofClass (splitIso L n)) (duplicateMap L n ≫ F) =
      nerveMap (upDiagonal n).monotone.functor ≫
        sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F := by
  refine (sliceDiagram_nerveMap _ (OrderHom.ofClass (splitIso₂ L n)) monotone_id
    (upDiagonal n).monotone (MultiIndex.duplicate L n).monotone
    (fun _ _ ↦ funext fun i ↦ by rcases i with _ | _ | _ <;> rfl) F).trans ?_
  have h : (pre (𝟙 (nerve (MultiIndex L n)))).app C = 𝟙 _ := by rw [pre_id]; rfl
  exact congrArg (_ ≫ ·) ((congrArg (sliceDiagram _ F ≫ ·) h).trans (Category.comp_id _))

lemma stdSimplex_map_comp_isoNerve {j k : SimplexCategory} (θ : j ⟶ k) :
    SSet.stdSimplex.map θ ≫ (SSet.stdSimplex.isoNerve k.len).hom =
      (SSet.stdSimplex.isoNerve j.len).hom ≫ nerveMap (upMap θ.toOrderHom).monotone.functor :=
  hom_ext_of_preorder fun _ ↦ rfl

lemma stdSimplex_map_tensorHom_comp_isoNerve {j k : SimplexCategory} (θ : j ⟶ k) :
    (SSet.stdSimplex.map θ ⊗ₘ SSet.stdSimplex.map θ) ≫ (prodStdSimplex.isoNerve k.len k.len).hom =
      (prodStdSimplex.isoNerve j.len j.len).hom ≫
        nerveMap (upMap₂ θ.toOrderHom).monotone.functor :=
  hom_ext_of_preorder fun _ ↦ rfl

lemma lift_id_comp_isoNerve (n : ℕ) :
    lift (𝟙 _) (𝟙 _) ≫ (prodStdSimplex.isoNerve.{u} n n).hom =
      (SSet.stdSimplex.isoNerve n).hom ≫ nerveMap (upDiagonal n).monotone.functor :=
  hom_ext_of_preorder fun _ ↦ rfl

end Reindex

section Diagonal

variable [Quasicategory C] [Finite κ] (hC : IsGeometricSetup C Set.univ)
  (hE₀ : IsGeometricSetup C E₀) (h₁₀ : E₁ ⊆ E₀) (h₂₀ : E₂ ⊆ E₀)

include hC hE₀ h₁₀ h₂₀ in
/-- Repeating the first coordinate sends cartesian multigrids to cartesian multigrids. -/
lemma IsCartesianMultigrid.duplicateMap_comp
    {F : nerve (MultiIndex (some '' (some '' L)) n) ⟶ C}
    (hF : IsCartesianMultigrid (fun i ↦ i.elim E₁ fun j ↦ j.elim E₂ E) F) :
    IsCartesianMultigrid (fun i ↦ i.elim E₀ E) (duplicateMap L n ≫ F) := by
  obtain ⟨h, h₁, h₂, -⟩ := (isCartesianMultigrid_iff_sliceDiagram₂ hC F).1 hF
  rw [isCartesianMultigrid_iff_sliceDiagram, sliceDiagram_duplicateMap]
  refine ⟨fun w ↦ h (upDiagonal n w), fun w w' hw ↦ ?_⟩
  have hw' := ULift.down_le.2 hw
  let x : ULift.{u} (Fin (n + 1) × Fin (n + 1)) := ⟨(w'.down, w.down)⟩
  have hx : upDiagonal n w ≤ x := ULift.up_le.2 ⟨hw', le_rfl⟩
  have hx' : x ≤ upDiagonal n w' := ULift.up_le.2 ⟨le_rfl, hw'⟩
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (homOfLE hx) (homOfLE hx')
    (homOfLE (hx.trans hx'))).2 rfl
  have := (isGeometricSetup_cartesianEdges (nerve (MultiIndex L n)) hC hE₀).mem_of_compStruct
    (s.map (sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F))
    (cartesianEdges_mono h₁₀ (h₁ hx rfl)) (cartesianEdges_mono h₂₀ (h₂ hx' rfl))
  refine Set.mem_of_eq_of_mem (congrArg ((sliceDiagram _ F).app _) ?_) this
  exact edge_eq_of_eq ((leEdge hw).map (nerveMap (upDiagonal n).monotone.functor))
    (leEdge (hx.trans hx')) rfl rfl

variable (L E) in
/-- Restriction of cartesian multigrids to the diagonal of the first two directions. -/
def cartesianMultinerveDiagonal :
    cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim E₁ fun j ↦ j.elim E₂ E)
        (some '' (some '' L)) ⟶
      cartesianMultinerve C (fun i : Option κ ↦ i.elim E₀ E) (some '' L) where
  app n := TypeCat.ofHom fun F ↦ ⟨duplicateMap L n.unop.len ≫ F.val,
    F.property.duplicateMap_comp hC hE₀ h₁₀ h₂₀⟩
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext
    (congrArg (· ≫ F.val) (multiIndexMap_comp_duplicateMap θ.unop.toOrderHom).symm)

/-- The map `cartesianMultinerveDiagonal` precomposes a multigrid with the map which repeats the
first coordinate. -/
lemma cartesianMultinerveDiagonal_app_apply_coe {n : SimplexCategoryᵒᵖ}
    (F : (cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim E₁ fun j ↦ j.elim E₂ E)
      (some '' (some '' L))).obj n) :
    ((cartesianMultinerveDiagonal L E hC hE₀ h₁₀ h₂₀).app n F).val =
      duplicateMap L n.unop.len ≫ F.val := rfl

/-- The simplex of families of diagrams given by a diagram on the multi-indices. -/
lemma isCartesianMultigrid_iff_yonedaEquiv_mem (F : nerve (MultiIndex (some '' L) n) ⟶ C) :
    IsCartesianMultigrid (fun i ↦ i.elim E₀ E) F ↔
      SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve n).hom ≫
        sliceDiagram (OrderHom.ofClass (splitIso L n)) F) ∈
          (gridBase (cartesianEdges (nerve (MultiIndex L n)) E₀)
            (IsMultigridVertex E)).obj (op ⦋n⦌) := by
  rw [isCartesianMultigrid_iff_sliceDiagram, yonedaEquiv_isoNerve_comp_mem_gridBase_iff]
  rfl

include hC in
/-- The grid of families of diagrams given by a diagram on the multi-indices. -/
lemma isCartesianMultigrid_iff_mem_cartesianSquaresOn
    (F : nerve (MultiIndex (some '' (some '' L)) n) ⟶ C) :
    IsCartesianMultigrid (fun i ↦ i.elim E₁ fun j ↦ j.elim E₂ E) F ↔
      ∀ a b : ⦋1⦌ ⟶ ⦋n⦌, (SSet.stdSimplex.map a ⊗ₘ SSet.stdSimplex.map b) ≫
        (prodStdSimplex.isoNerve n n).hom ≫ sliceDiagram (OrderHom.ofClass (splitIso₂ L n)) F ∈
          cartesianSquaresOn (cartesianEdges (nerve (MultiIndex L n)) E₁)
            (cartesianEdges (nerve (MultiIndex L n)) E₂) (IsMultigridVertex E) := by
  rw [isCartesianMultigrid_iff_sliceDiagram₂ hC, isoNerve_comp_mem_cartesianSquaresOn_iff]
  rfl

variable (L E₀ E) in
/-- A cartesian multigrid is a chain of cartesian multigrids in the remaining directions. -/
noncomputable def cartesianMultinerveToBase :
    cartesianMultinerve C (fun i : Option κ ↦ i.elim E₀ E) (some '' L) ⟶
      (SimplicialObject.diag _).obj (multigridBase L E₀ E) where
  app k := TypeCat.ofHom fun F ↦ ⟨SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve k.unop.len).hom ≫
    sliceDiagram (OrderHom.ofClass (splitIso L k.unop.len)) F.val),
      (isCartesianMultigrid_iff_yonedaEquiv_mem F.val).1 F.property⟩
  naturality j k θ := by
    refine ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext ?_
    refine (congrArg (fun G ↦ SSet.yonedaEquiv ((SSet.stdSimplex.isoNerve k.unop.len).hom ≫ G))
      (sliceDiagram_multiIndexMap θ.unop.toOrderHom F.val)).trans ?_
    refine Eq.trans ?_ (congrArg (((ihom (nerve (MultiIndex L k.unop.len))).obj C).map θ)
      (SSet.yonedaEquiv_comp _ ((pre (multiIndexMap L θ.unop.toOrderHom)).app C)))
    refine Eq.trans ?_ (SSet.yonedaEquiv_naturality (m := k.unop) (n := j.unop) θ.unop _).symm
    rw [← Category.assoc, ← stdSimplex_map_comp_isoNerve]
    simp only [Category.assoc]

variable (L E₁ E₂ E) in
/-- A cartesian multigrid is a grid of cartesian multigrids in the remaining directions. -/
noncomputable def cartesianMultinerveToSquares :
    cartesianMultinerve C (fun i : Option (Option κ) ↦ i.elim E₁ fun j ↦ j.elim E₂ E)
        (some '' (some '' L)) ⟶
      (SimplicialObject.diag _).obj (multigridSquares L E₁ E₂ E hC) where
  app k := TypeCat.ofHom fun F ↦ ⟨(prodStdSimplex.isoNerve k.unop.len k.unop.len).hom ≫
    sliceDiagram (OrderHom.ofClass (splitIso₂ L k.unop.len)) F.val,
      (isCartesianMultigrid_iff_mem_cartesianSquaresOn hC F.val).1 F.property⟩
  naturality j k θ := by
    refine ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext ?_
    refine (congrArg ((prodStdSimplex.isoNerve k.unop.len k.unop.len).hom ≫ ·)
      (sliceDiagram_multiIndexMap₂ θ.unop.toOrderHom F.val)).trans ?_
    rw [← Category.assoc, ← stdSimplex_map_tensorHom_comp_isoNerve]
    simp only [Category.assoc]
    rfl

instance isIso_cartesianMultinerveToBase : IsIso (cartesianMultinerveToBase L E₀ E) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  exact (((sliceDiagramEquiv (splitIso L k.unop.len)).trans
    ((SSet.stdSimplex.isoNerve k.unop.len).symm.homFromEquiv.trans SSet.yonedaEquiv)).subtypeEquiv
      fun F ↦ isCartesianMultigrid_iff_yonedaEquiv_mem F).bijective

instance isIso_cartesianMultinerveToSquares :
    IsIso (cartesianMultinerveToSquares L E₁ E₂ E hC) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  exact (((sliceDiagramEquiv (splitIso₂ L k.unop.len)).trans
    (prodStdSimplex.isoNerve k.unop.len k.unop.len).symm.homFromEquiv).subtypeEquiv
      fun F ↦ isCartesianMultigrid_iff_mem_cartesianSquaresOn hC F).bijective

/-- Under the identification of the cartesian multinerves with diagonals, restriction to the
diagonal of the first two directions is the diagonal of the levelwise restriction maps. -/
lemma cartesianMultinerveToSquares_comp_diag_map :
    cartesianMultinerveToSquares L E₁ E₂ E hC ≫
        (SimplicialObject.diag _).map (multigridSquaresToBase L E hC hE₀ h₁₀ h₂₀) =
      cartesianMultinerveDiagonal L E hC hE₀ h₁₀ h₂₀ ≫ cartesianMultinerveToBase L E₀ E := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun F ↦ Subtype.ext ?_)
  refine Eq.trans ?_ (congrArg (fun G ↦ SSet.yonedaEquiv
    ((SSet.stdSimplex.isoNerve k.unop.len).hom ≫ G)) (sliceDiagram_duplicateMap F.val)).symm
  refine congrArg SSet.yonedaEquiv ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (lift_id_comp_isoNerve k.unop.len)).trans (Category.assoc _ _ _))

end Diagonal

end SSet
