/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialCategory.CopresheafLimit
public import TauCeti.AlgebraicTopology.SimplicialNerve.Elements
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge
import TauCeti.AlgebraicTopology.SimplicialNerve.FullSubcategory
import TauCeti.AlgebraicTopology.SimplicialNerve.Homotopy
import TauCeti.AlgebraicTopology.SimplicialNerve.Quasicategory
import TauCeti.AlgebraicTopology.SimplicialNerve.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex
import TauCeti.AlgebraicTopology.SimplicialSet.Slice.ConeBoundary

/-!
# Simplices of the elements of a simplicial copresheaf

An `n`-simplex of the elements of a simplicial copresheaf `M` on `C` is an `(n + 1)`-simplex of the
simplicial nerve of the collage of `M` whose first vertex is the cone point and whose face opposite
to it is in the simplicial nerve of `C`. We describe the vertices and some edges in these terms,
and prove that the elements of a corepresentable copresheaf have an initial vertex, given by the
identity.

## Main definitions

* `CategoryTheory.SimplicialCopresheaf.elementsSimplex`: simplices of the elements.
* `CategoryTheory.SimplicialCopresheaf.elementsVertex m`: the vertex over `X` given by an element
  `m` of `M X`, seen as a morphism from the cone point to `X`.

## Main results

* `CategoryTheory.SimplicialCopresheaf.exists_edge_elementsVertex`: edges from triangles in the
  simplicial nerve of the collage.
* `CategoryTheory.SimplicialCopresheaf.rlp_toCoslice`: the elements of `Hom(X, -)` and the coslice
  of the simplicial nerve under `X`.
* `CategoryTheory.SimplicialCopresheaf.isInitialVertex_elementsVertex_idHom`.

## References

* J. Lurie, *Higher Topos Theory*, §2.2.1.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory Simplicial Opposite SimplicialNerve
  MorphismProperty

universe w v u

namespace CategoryTheory.SimplicialCopresheaf

open SSet

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {M N : SimplicialCopresheaf C}

section simplex

variable {n : ℕ} (k : Δ[n + 1] ⟶ SimplicialNerve (Collage M)) (t : Δ[n] ⟶ SimplicialNerve C)
  (h₀ : SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0) ≫ k = M.coneMap)
  (h₁ : stdSimplex.δ 0 ≫ k = t ≫ simplicialNerveMap M.collageι)

/-- The simplex of the elements of `M` given by a simplex `k` of the simplicial nerve of the collage
whose first vertex is the cone point and whose face opposite to it is the image of a simplex `t`. -/
noncomputable def elementsSimplex : Δ[n] ⟶ M.elements :=
  M.isPullback_elements.lift (coslice.homEquiv.symm ⟨(join.coneIso n).hom ≫ k, by
    rw [join.inl_comp_coneIso_hom_assoc, h₀]⟩) t (by
    rw [coslice.comp_π, Equiv.apply_symm_apply, join.inr_comp_coneIso_hom_assoc, h₁])

lemma homEquiv_elementsSimplex : (coslice.homEquiv (elementsSimplex k t h₀ h₁ ≫ M.elementsι)).val =
    (join.coneIso n).hom ≫ k := by
  rw [elementsSimplex, IsPullback.lift_fst, Equiv.apply_symm_apply]

@[reassoc (attr := simp)]
lemma elementsSimplex_π : elementsSimplex k t h₀ h₁ ≫ M.elementsπ = t :=
  M.isPullback_elements.lift_snd _ _ _

/-- A map to the elements of `M` is determined by the associated map to the collage and by its
projection. -/
lemma elements_hom_ext {T : SSet.{max u v}} {f g : T ⟶ M.elements}
    (h : (coslice.homEquiv (f ≫ M.elementsι)).val = (coslice.homEquiv (g ≫ M.elementsι)).val)
    (h' : f ≫ M.elementsπ = g ≫ M.elementsπ) : f = g :=
  M.isPullback_elements.hom_ext (coslice.hom_ext h) h'

lemma homEquiv_comp_elementsMap {T : SSet.{max u v}} (f : T ⟶ M.elements) (φ : Hom M N) :
    (coslice.homEquiv ((f ≫ φ.elementsMap) ≫ N.elementsι)).val =
      (coslice.homEquiv (f ≫ M.elementsι)).val ≫ simplicialNerveMap φ.collageMap := by
  rw [Category.assoc, Hom.elementsMap_ι, ← Category.assoc, Hom.homEquiv_comp_cosliceMap]

lemma elementsSimplex_map (φ : Hom M N) : elementsSimplex k t h₀ h₁ ≫ φ.elementsMap =
    elementsSimplex (k ≫ simplicialNerveMap φ.collageMap) t
      (by rw [reassoc_of% h₀, Hom.coneMap_comp])
      (by rw [reassoc_of% h₁, Hom.collageι_comp_nerveMap]) :=
  elements_hom_ext (by
    rw [homEquiv_comp_elementsMap, homEquiv_elementsSimplex, homEquiv_elementsSimplex,
      Category.assoc]) (by simp)

/-- The faces of the simplices of the elements. -/
lemma δ_elementsSimplex {k : Δ[n + 2] ⟶ SimplicialNerve (Collage M)}
    {t : Δ[n + 1] ⟶ SimplicialNerve C} (h₀ h₁) (i : Fin (n + 2))
    {k' : Δ[n + 1] ⟶ SimplicialNerve (Collage M)} {t' : Δ[n] ⟶ SimplicialNerve C} (h₀' h₁')
    (hk : stdSimplex.δ i.succ ≫ k = k') (ht : stdSimplex.δ i ≫ t = t') :
    stdSimplex.δ i ≫ elementsSimplex k t h₀ h₁ = elementsSimplex k' t' h₀' h₁' := by
  refine elements_hom_ext ?_ (by simp [ht])
  rw [Category.assoc, coslice.homEquiv_comp_coe, homEquiv_elementsSimplex,
    homEquiv_elementsSimplex, ← hk, ← cancel_epi (join.coneIso n).inv, Iso.inv_hom_id_assoc,
    ← join.δ_succ_comp_coneIso_inv_assoc, Iso.inv_hom_id_assoc]

end simplex

section vertex

variable {X Y : C}

/-- The morphism of the collage given by a morphism of `C`. -/
noncomputable def Collage.inclMap (M : SimplicialCopresheaf C) (f : X ⟶ Y) :
    Collage.incl M X ⟶ Collage.incl M Y :=
  (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ M.collageι.map X Y)

lemma yonedaEquiv_symm_vertexEquiv_comp_collageι (X : C) :
    SSet.yonedaEquiv.symm ((vertexEquiv C).symm X) ≫ simplicialNerveMap M.collageι =
      SSet.yonedaEquiv.symm ((vertexEquiv (Collage M)).symm (Collage.incl M X)) := by
  rw [SSet.yonedaEquiv_symm_comp, simplicialNerveMap_app_vertexEquiv_symm]
  rfl

private lemma const_zero_comp {S : SSet.{u}} {x y : S _⦋0⦌} (e : Edge x y) :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + 1⦌ 0) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.yonedaEquiv.symm x := by
  refine (SSet.yonedaEquiv_symm_naturality_left (X := S) _ e.edge).trans
    (congrArg _ (.trans ?_ e.src_eq))
  refine congrArg (fun a ↦ S.map (Quiver.Hom.op a) e.edge) ?_
  ext j : 3
  fin_cases j
  rfl

private lemma const_zero_comp_simplex {S : SSet.{u}} {x y z : S _⦋0⦌} {e : Edge x y} {e' : Edge y z}
    {e'' : Edge x z} (h : Edge.CompStruct e e' e'') :
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1 + 1⦌ 0) ≫
      SSet.yonedaEquiv.symm h.simplex = SSet.yonedaEquiv.symm x := by
  refine (SSet.yonedaEquiv_symm_naturality_left (X := S) _ h.simplex).trans
    (congrArg _ (.trans ?_ e.src_eq))
  rw [← h.d₂]
  refine .trans ?_ (S.map_comp_apply _ _ _)
  refine congrArg (fun a ↦ S.map (Quiver.Hom.op a) h.simplex)
    (?_ : _ = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2)
  ext j : 3
  fin_cases j
  rfl

/-- The vertex over `X` of the elements of `M` given by an element of `M X`, seen as a morphism `m`
of the collage from the cone point to `X`. -/
noncomputable def elementsVertex (m : Collage.conePt M ⟶ Collage.incl M X) : M.elements _⦋0⦌ :=
  SSet.yonedaEquiv (elementsSimplex (SSet.yonedaEquiv.symm (edgeMk m).edge)
    (SSet.yonedaEquiv.symm ((vertexEquiv C).symm X))
    ((const_zero_comp _).trans M.coneMap_eq.symm) (by
      rw [yonedaEquiv_symm_vertexEquiv_comp_collageι, stdSimplex.δ_comp_yonedaEquiv_symm,
        (edgeMk m).tgt_eq]))

@[simp]
lemma elementsπ_app_elementsVertex (m : Collage.conePt M ⟶ Collage.incl M X) :
    M.elementsπ.app _ (elementsVertex m) = (vertexEquiv C).symm X := by
  rw [elementsVertex, ← SSet.yonedaEquiv_comp, elementsSimplex_π, Equiv.apply_symm_apply]

lemma homEquiv_elementsVertex (m : Collage.conePt M ⟶ Collage.incl M X) :
    (coslice.homEquiv (SSet.yonedaEquiv.symm (elementsVertex m) ≫ M.elementsι)).val =
      (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (edgeMk m).edge := by
  rw [elementsVertex, Equiv.symm_apply_apply, homEquiv_elementsSimplex]

/-- The action of a morphism of copresheaves on elements, seen as morphisms from the cone point. -/
noncomputable def Hom.mapHomCone (φ : Hom M N) (m : Collage.conePt M ⟶ Collage.incl M X) :
    Collage.conePt N ⟶ Collage.incl N X :=
  (eHomEquiv SSet).symm (eHomEquiv SSet m ≫ φ.collageMap.map (Collage.conePt M) (Collage.incl M X))

/-- The morphism of the collage from the cone point to `X` given by a vertex of `M X`. -/
noncomputable def coneHom {X : C} (x : 𝟙_ SSet.{v} ⟶ M.obj X) :
    Collage.conePt M ⟶ Collage.incl M X :=
  (eHomEquiv SSet).symm x

lemma eHomEquiv_coneHom {X : C} (x : 𝟙_ SSet.{v} ⟶ M.obj X) : eHomEquiv SSet (coneHom x) = x :=
  Equiv.apply_symm_apply _ _

lemma Hom.mapHomCone_coneHom (φ : Hom M N) (x : 𝟙_ SSet.{v} ⟶ M.obj X) :
    φ.mapHomCone (coneHom x) = coneHom (x ≫ φ.app X) := by
  let g (y : 𝟙_ SSet.{v} ⟶ M.obj X) : Collage.conePt N ⟶ Collage.incl N X := coneHom (y ≫ φ.app X)
  exact congrArg g (eHomEquiv_coneHom x)

lemma elementsMap_app_elementsVertex (φ : Hom M N) (m : Collage.conePt M ⟶ Collage.incl M X) :
    φ.elementsMap.app _ (elementsVertex m) = elementsVertex (φ.mapHomCone m) := by
  rw [elementsVertex, ← SSet.yonedaEquiv_comp, elementsSimplex_map]
  refine congrArg SSet.yonedaEquiv ?_
  congr 1
  rw [SSet.yonedaEquiv_symm_comp]
  refine congrArg SSet.yonedaEquiv.symm
    ((congrArg Edge.edge (edgeMk_map_simplicialNerveMap φ.collageMap m)).trans ?_)
  exact Edge.ofEq_edge _ _ _

/-- Triangles in the simplicial nerve of the collage whose first vertex is the cone point give edges
between the vertices of the elements of `M`. -/
theorem exists_edge_elementsVertex (f : X ⟶ Y) (m : Collage.conePt M ⟶ Collage.incl M X)
    (m' : Collage.conePt M ⟶ Collage.incl M Y)
    (h : Nonempty (Edge.CompStruct (edgeMk m) (edgeMk (Collage.inclMap M f)) (edgeMk m'))) :
    ∃ e : Edge (elementsVertex m) (elementsVertex m'), M.elementsπ.app _ e.edge =
      (edgeMk f).edge := by
  obtain ⟨h⟩ := h
  have h₁ : stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm h.simplex =
      SSet.yonedaEquiv.symm (edgeMk f).edge ≫ simplicialNerveMap M.collageι := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, h.d₀, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm (.trans ?_
      (congrArg Edge.edge (edgeMk_map_simplicialNerveMap M.collageι f)).symm)
    exact (Edge.ofEq_edge _ _ _).symm
  let s := elementsSimplex (SSet.yonedaEquiv.symm h.simplex) _
    ((const_zero_comp_simplex h).trans M.coneMap_eq.symm) h₁
  refine ⟨Edge.mk (SSet.yonedaEquiv s) ?_ ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [elementsVertex, ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    refine δ_elementsSimplex _ _ 1 _ _ ?_ ?_
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ h.d₂)
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ (edgeMk f).src_eq)
  · apply SSet.yonedaEquiv.symm.injective
    rw [elementsVertex, ← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    refine δ_elementsSimplex _ _ 0 _ _ ?_ ?_
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ h.d₁)
    · exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg _ (edgeMk f).tgt_eq)
  · change M.elementsπ.app _ (SSet.yonedaEquiv s) = _
    rw [← SSet.yonedaEquiv_comp, elementsSimplex_π, Equiv.apply_symm_apply]

end vertex

section corepresentable

variable (X : C)

/-- The identity of `X`, as a morphism from the cone point to `X` in the collage of `Hom(X, -)`. -/
noncomputable def Collage.idHom :
    Collage.conePt (corepresentable X) ⟶ Collage.incl (corepresentable X) X :=
  (eHomEquiv SSet).symm (eId SSet X)

lemma Collage.idHom_eq : Collage.idHom X = coneHom (eHomEquiv SSet (𝟙 X)) :=
  congrArg (eHomEquiv SSet).symm (eHomEquiv_id SSet X).symm

lemma collageι_comp_collageDesc :
    (corepresentable X).collageι.comp SSet (collageDesc X) = .id SSet C := rfl

private lemma coneMap_comp_collageDesc : 𝟙 _ ≫ (corepresentable X).coneMap ≫
    simplicialNerveMap (collageDesc X) = SSet.const ((vertexEquiv C).symm X) := by
  rw [Category.id_comp, coneMap_eq, SSet.yonedaEquiv_symm_comp,
    simplicialNerveMap_app_vertexEquiv_symm, ← SSet.yonedaEquiv_const ((vertexEquiv C).symm _),
    Equiv.symm_apply_apply]
  rfl

/-- The comparison of the elements of `Hom(X, -)` with the coslice of the simplicial nerve under
`X`. -/
noncomputable def toCoslice : (corepresentable X).elements ⟶
    coslice (SSet.const ((vertexEquiv C).symm X) : (Δ[0] : SSet.{max u v}) ⟶ _) :=
  (corepresentable X).elementsι ≫ coslice.map (𝟙 _) _ (coneMap_comp_collageDesc X)

lemma toCoslice_π : toCoslice X ≫ coslice.π _ = (corepresentable X).elementsπ := by
  rw [toCoslice, Category.assoc, coslice.map_π, (corepresentable X).isPullback_elements.w_assoc,
    ← simplicialNerveMap_comp, collageι_comp_collageDesc, simplicialNerveMap_id, Category.comp_id]

private lemma hasLiftingProperty_toCoslice (n : ℕ) :
    HasLiftingProperty ∂Δ[n].ι (toCoslice X) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let t := b ≫ coslice.π _
  have hdesc : simplicialNerveMap (corepresentable X).collageι ≫
      simplicialNerveMap (collageDesc X) = 𝟙 _ := by
    rw [← simplicialNerveMap_comp, collageι_comp_collageDesc, simplicialNerveMap_id]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := coslice.exists_lift_boundary_of_endpoints
    (t ≫ simplicialNerveMap (corepresentable X).collageι) (fun m τ β hτ h₀ h₁ ↦ by
      refine exists_lift_boundary_of_endpoints _ hτ ?_
      rw [h₀, h₁, coneMap_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        NatTrans.comp_app_apply, vertexEquiv_simplicialNerveMap_app]
      exact (monomorphisms SSet).rlp.id_mem _) (coneMap_comp_collageDesc X)
      (a ≫ (corepresentable X).elementsι) b
      (by rw [Category.assoc, (corepresentable X).isPullback_elements.w, ← toCoslice_π,
        Category.assoc, sq.w_assoc, Category.assoc])
      (by rw [Category.assoc, hdesc, Category.comp_id])
      (by rw [Category.assoc]; exact sq.w)
  refine ⟨⟨⟨(corepresentable X).isPullback_elements.lift l t hl₂, ?_, ?_⟩⟩⟩
  · refine (corepresentable X).isPullback_elements.hom_ext ?_ ?_
    · rw [Category.assoc, IsPullback.lift_fst, hl₁]
    · rw [Category.assoc, IsPullback.lift_snd, ← toCoslice_π, sq.w_assoc]
  · rw [toCoslice, IsPullback.lift_fst_assoc, hl₃]

/-- The comparison map between the elements of `Hom(X, -)` and the coslice of the simplicial nerve
under `X` is a trivial fibration. -/
theorem rlp_toCoslice : (monomorphisms SSet.{max u v}).rlp (toCoslice X) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_toCoslice _ n

/-- **The identity is an initial vertex of the elements of `Hom(X, -)`.** -/
theorem isInitialVertex_elementsVertex_idHom [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] :
    (corepresentable X).elements.IsInitialVertex (elementsVertex (Collage.idHom X)) := by
  rw [← isInitialVertex_app_iff_of_rlp_monomorphisms (rlp_toCoslice X)]
  have : (simplicialNerveMap (collageDesc X)).app _ (edgeMk (Collage.idHom X)).edge =
      (Edge.id ((vertexEquiv C).symm X)).edge := by
    refine (congrArg Edge.edge (edgeMk_map_simplicialNerveMap _ (Collage.idHom X))).trans ?_
    refine (Edge.ofEq_edge _ _ _).trans ?_
    have h : (eHomEquiv SSet).symm (eHomEquiv SSet (Collage.idHom X) ≫
        (collageDesc X).map (Collage.conePt _) (Collage.incl _ X)) = 𝟙 X :=
      (Equiv.symm_apply_eq _).2 ((congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans
        ((Category.comp_id _).trans (eHomEquiv_id SSet X).symm))
    have h' : (edgeMk (𝟙 X)).edge = (Edge.id ((vertexEquiv C).symm X)).edge := by
      rw [edgeMk_edge, ← nerve.edgeMk_edge, nerve.edgeMk_id]
      exact (congrArg Edge.edge (Edge.map_id (nerveEquiv.symm X) (fromNerve C))).trans
        (congrArg (fun x ↦ (Edge.id x).edge) (vertexEquiv_symm_apply C X).symm)
    exact (congrArg (fun f : X ⟶ X ↦ (edgeMk f).edge) h).trans h'
  have h : (toCoslice X).app _ (elementsVertex (Collage.idHom X)) = coslice.idVertex _ := by
    refine coslice.objEquiv.injective (Subtype.ext ?_)
    rw [coslice.objEquiv_idVertex_coe, elementsVertex, ← SSet.yonedaEquiv_comp,
      coslice.objEquiv_apply, Equiv.symm_apply_apply, toCoslice, ← Category.assoc,
      coslice.homEquiv_comp_map_coe, homEquiv_elementsSimplex, join.map_id, Category.id_comp,
      Category.assoc]
    refine (congrArg ((join.coneIso 0).hom ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm this).trans ?_))).trans (comp_const _ _)
    rw [Equiv.symm_apply_eq, yonedaEquiv_const_one]
  rw [h]
  exact coslice.isInitialVertex_idVertex _

variable {X} {Y : C}

private lemma eId_comp_eHomWhiskerRight (f : X ⟶ Y) :
    eId SSet Y ≫ eHomWhiskerRight SSet f Y = eHomEquiv SSet f := by
  rw [eHomWhiskerRight, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    unitors_inv_equal, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

private lemma eHomEquiv_idHom_comp_inclMap (f : X ⟶ Y) :
    (λ_ _).inv ≫ (eId SSet X ⊗ₘ eHomEquiv SSet f) ≫ eComp SSet X X Y = eHomEquiv SSet f := by
  rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
    Category.comp_id]

/-- **Edges of the elements of `Hom(X, -)`.** A morphism `f : X ⟶ Y` gives an edge from the identity
of `X` to the image of the identity of `Y` under precomposition with `f`. -/
theorem exists_edge_elementsMap_corepresentableMap (f : X ⟶ Y) :
    ∃ e : Edge (elementsVertex (Collage.idHom X))
        ((corepresentableMap f).elementsMap.app _ (elementsVertex (Collage.idHom Y))),
      (corepresentable X).elementsπ.app _ e.edge = (edgeMk f).edge := by
  rw [elementsMap_app_elementsVertex]
  refine exists_edge_elementsVertex f _ _ (nonempty_compStruct (.ofEq (.id _) rfl ?_))
  refine congrArg _ ((eHomEquiv SSet).injective ?_)
  have h₁ : eHomEquiv SSet ((corepresentableMap f).mapHomCone (Collage.idHom Y)) =
      eHomEquiv SSet f :=
    (Equiv.apply_symm_apply _ _).trans ((congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans
      (eId_comp_eHomWhiskerRight f))
  have h₂ : eHomEquiv SSet (Collage.idHom X ≫ Collage.inclMap _ f) = eHomEquiv SSet f := by
    refine (eHomEquiv_comp SSet _ _).trans (.trans ?_ (eHomEquiv_idHom_comp_inclMap f))
    exact congrArg₂ (fun a b ↦ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ eComp SSet X X Y)
      (Equiv.apply_symm_apply _ _) ((Equiv.apply_symm_apply _ _).trans (Category.comp_id _))
  exact h₁.trans h₂.symm

end corepresentable

end CategoryTheory.SimplicialCopresheaf
