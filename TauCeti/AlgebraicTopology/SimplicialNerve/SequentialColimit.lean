/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Colimit
public import TauCeti.AlgebraicTopology.SimplicialSet.InfiniteSpine
import Mathlib.CategoryTheory.Functor.OfSequence
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.LeftFibration.TowerTelescope
import TauCeti.AlgebraicTopology.SimplicialNerve.Elements
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSection
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsSimplex
import TauCeti.AlgebraicTopology.SimplicialNerve.ElementsTower

/-!
# Sequential colimits in the simplicial nerve

Let `X₀ ⟶ X₁ ⟶ X₂ ⟶ ⋯` be a sequence of cofibrations in a simplicial category `C` whose mapping
simplicial sets are Kan complexes, that is, of morphisms that induce Kan fibrations of mapping
simplicial sets, and let `S` be the cone point of a strict cocone under it. If `Hom(S, Y)` maps to
the limit of the `Hom(Xₙ, Y)` by a trivial fibration for every `Y`, then `S` is a colimit of the
sequence in the simplicial nerve of `C`.

## Main definitions

* `CategoryTheory.SimplicialNerve.natSpine`: the infinite spine in the nerve of the natural numbers.

## Main results

* `CategoryTheory.SimplicialNerve.isColimitCocone_natSpine`: the criterion, for a sequence with a
  strict cocone given by a functor.
* `CategoryTheory.SimplicialNerve.exists_isColimitCocone_sequence`: the criterion, for a sequence of
  morphisms.

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.2.4.1.
-/

public section

open CategoryTheory SimplicialCategory EnrichedCategory SSet Limits MorphismProperty Simplicial
  Opposite HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalCategory

universe w v u

namespace CategoryTheory.SimplicialNerve

open SimplicialCopresheaf SimplicialCopresheaf.Hom

/-- The edge from `a` to `b` in the nerve of a preorder, for `a ≤ b`. -/
noncomputable def leEdge {W : Type w} [Preorder W] {a b : W} (h : a ≤ b) :
    join (Δ[0] : SSet.{w}) Δ[0] ⟶ nerve W :=
  (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).edge

/-- The source of the edge from `a` to `b`. -/
lemma inl_leEdge {W : Type w} [Preorder W] {a b : W} (h : a ≤ b) :
    join.inl _ _ ≫ leEdge h = const (nerveEquiv.symm a) := by
  rw [leEdge, join.inl_comp_coneIso_hom_assoc, ← SimplexCategory.δ_one_eq_const]
  exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
    ((congrArg SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).src_eq).trans
      (SSet.yonedaEquiv_symm_zero _))

/-- The target of the edge from `a` to `b`. -/
lemma inr_leEdge {W : Type w} [Preorder W] {a b : W} (h : a ≤ b) :
    join.inr _ _ ≫ leEdge h = const (nerveEquiv.symm b) := by
  rw [leEdge, join.inr_comp_coneIso_hom_assoc]
  exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
    ((congrArg SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE h)).tgt_eq).trans
      (SSet.yonedaEquiv_symm_zero _))

/-- The image of an edge under a functor. -/
lemma leEdge_comp {W W' : Type w} [Preorder W] [Preorder W'] {a b : W} (h : a ≤ b)
    (F : W ⥤ W') : leEdge h ≫ nerveMap F = leEdge (F.map (homOfLE h)).le := by
  rw [leEdge, leEdge, Category.assoc, SSet.yonedaEquiv_symm_comp]
  refine congrArg (fun x ↦ (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm x) ?_
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

/-- The infinite spine in the nerve of the natural numbers. -/
noncomputable def natSpine : infiniteSpine.{w} ⟶ nerve (ULift.{w} ℕ) :=
  infiniteSpine.desc (fun n ↦ leEdge (W := ULift.{w} ℕ) (a := ⟨n⟩) (b := ⟨n + 1⟩) n.le_succ) fun _ ↦
      (inr_leEdge _).trans (inl_leEdge _).symm

/-- The edges of the infinite spine in the nerve of the natural numbers. -/
@[reassoc (attr := simp)]
lemma edge_natSpine (n : ℕ) : infiniteSpine.edge n ≫ natSpine.{w} =
    leEdge (W := ULift.{w} ℕ) (a := ⟨n⟩) (b := ⟨n + 1⟩) n.le_succ :=
  infiniteSpine.edge_desc _ _ n

section Strict

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- An initial object remains initial when a terminal object is added. -/
private def isInitialIncl {W : Type*} [Category* W] {a : W} (ha : IsInitial a) :
    IsInitial (WithTerminal.incl.obj a) :=
  IsInitial.ofUniqueHom (fun x ↦ match x with
    | .of x => WithTerminal.incl.map (ha.to x)
    | .star => WithTerminal.homFrom a) fun x f ↦ match x with
      | .of _ => WithTerminal.incl.congr_map (ha.hom_ext (WithTerminal.down f) _)
      | .star => Subsingleton.elim _ _

/-- The natural numbers `m ≥ n`. -/
private abbrev Tail (n : ℕ) : Type w := ULift.{w} {m : ℕ // n ≤ m}

private def tailFunctor (n : ℕ) : Tail.{w} n ⥤ ULift.{w} ℕ :=
  Monotone.functor (f := fun m ↦ ⟨m.down.val⟩) fun _ _ h ↦ h

private def shift (n : ℕ) : Tail.{w} (n + 1) ⥤ Tail.{w} n :=
  Monotone.functor (f := fun m ↦ ⟨⟨m.down.val, n.le_succ.trans m.down.property⟩⟩) fun _ _ h ↦ h

private abbrev tailMk {n : ℕ} (m : ℕ) (h : n ≤ m) : Tail.{w} n := ⟨⟨m, h⟩⟩

private def isInitialTail (n : ℕ) : IsInitial (tailMk.{w} n le_rfl) :=
  IsInitial.ofUniqueHom (fun m ↦ homOfLE m.down.property) fun _ _ ↦ Subsingleton.elim _ _

/-- The edge from `n` to `n + 1`. -/
private noncomputable abbrev tailEdge (n : ℕ) : join (Δ[0] : SSet.{w}) Δ[0] ⟶ nerve (Tail.{w} n) :=
  leEdge (a := tailMk n le_rfl) (b := tailMk (n + 1) n.le_succ) n.le_succ

private lemma tailEdge_comp (n : ℕ) : tailEdge n ≫ nerveMap (tailFunctor n) =
    infiniteSpine.edge n ≫ natSpine.{w} := by
  rw [leEdge_comp, edge_natSpine]
  rfl

private lemma inr_tailEdge (n : ℕ) : join.inr _ _ ≫ tailEdge.{w} n =
    join.inl _ _ ≫ tailEdge.{w} (n + 1) ≫ nerveMap (shift n) := by
  rw [leEdge_comp, inr_leEdge, inl_leEdge]
  rfl

variable (T : WithTerminal (ULift.{max u v} ℕ) ⥤ C)

/-- The `n`-th object of the sequence. -/
private abbrev seqObj (n : ℕ) : C := T.obj (.of ⟨n⟩)

/-- The `n`-th map of the sequence. -/
private abbrev seqMap (n : ℕ) : seqObj T n ⟶ seqObj T (n + 1) :=
  T.map (WithTerminal.incl.map (homOfLE (ULift.up_le.2 n.le_succ)))

/-- The morphisms from `T n` to the later objects of the sequence and to the cone point. -/
private noncomputable def tailFamily (n : ℕ) :
    CompatibleVertices (WithTerminal.map (tailFunctor n) ⋙ T) (corepresentable (seqObj T n)) :=
  .ofIsInitial (isInitialIncl (isInitialTail n)) (WithTerminal.map (tailFunctor n) ⋙ T)

/-- The triangle on `T n`, `T (n + 1)` and the cone point in the elements of `Hom(T n, -)`. -/
private noncomputable def tailTriangle (n : ℕ) :
    join (join Δ[0] Δ[0]) Δ[0] ⟶ (corepresentable (seqObj T n)).elements :=
  join.map (tailEdge n) (𝟙 _) ≫ nerve.joinWithTerminal _ ≫ (tailFamily T n).toElements

private instance (a b : ULift.{w} ℕ) :
    Subsingleton (WithTerminal.of a ⟶ WithTerminal.of b) :=
  inferInstanceAs (Subsingleton (a ⟶ b))

private lemma map_shift_comp (n : ℕ) :
    WithTerminal.map (shift.{w} n) ⋙ WithTerminal.map (tailFunctor n) =
      WithTerminal.map (tailFunctor (n + 1)) :=
  Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ by
    cases x <;> cases y
    · exact Subsingleton.elim (α := WithTerminal.of (_ : ULift.{w} ℕ) ⟶ .of (_ : ULift.{w} ℕ)) _ _
    · exact Subsingleton.elim (α := WithTerminal.of (C := ULift.{w} ℕ) _ ⟶ .star) _ _
    · exact (WithTerminal.false_of_from_star f).elim
    · exact Subsingleton.elim (α := WithTerminal.star (C := ULift.{w} ℕ) ⟶ .star) _ _

private lemma toElements_congr {L K : Type (max u v)} [SmallCategory L] [SmallCategory K]
    {T : K ⥤ C} {M : SimplicialCopresheaf C} {G G' : L ⥤ K} (h : G = G')
    (m : CompatibleVertices (G ⋙ T) M) (m' : CompatibleVertices (G' ⋙ T) M)
    (hm : ∀ l, HEq (m.app l) (m'.app l)) : m.toElements = m'.toElements := by
  subst h
  exact congrArg _ (CompatibleVertices.ext (funext fun l ↦ eq_of_heq (hm l)))

private lemma tailFamily_toElements (n : ℕ) :
    (tailFamily T (n + 1)).toElements ≫ (corepresentableMap (seqMap T n)).elementsMap =
      nerveMap (WithTerminal.map (shift n)) ≫ (tailFamily T n).toElements := by
  rw [CompatibleVertices.toElements_comp_elementsMap, CompatibleVertices.nerveMap_comp_toElements]
  refine (toElements_congr (map_shift_comp n) _ _ fun x ↦ ?_).symm
  cases x
  all_goals
    refine heq_of_eq ?_
    refine .trans ?_ (eHomEquiv_comp_eHomWhiskerRight _ _).symm
    refine congrArg (eHomEquiv SSet) (.trans (T.congr_map ?_) (T.map_comp _ _))
  · exact Subsingleton.elim (α := WithTerminal.of (_ : ULift.{max u v} ℕ) ⟶
      .of (_ : ULift.{max u v} ℕ)) _ _
  · exact Subsingleton.elim (α := WithTerminal.of (C := ULift.{max u v} ℕ) _ ⟶ .star) _ _

private lemma yonedaEquiv_symm_elementsVertex_comp {M N : SimplicialCopresheaf C} (φ : Hom M N)
    {X : C} (x : 𝟙_ SSet.{v} ⟶ M.obj X) :
    SSet.yonedaEquiv.symm (elementsVertex (coneHom x)) ≫ φ.elementsMap =
      SSet.yonedaEquiv.symm (elementsVertex (coneHom (x ≫ φ.app X))) := by
  rw [SSet.yonedaEquiv_symm_comp, elementsMap_app_elementsVertex, Hom.mapHomCone_coneHom]

private lemma inr_tailTriangle (n : ℕ) : join.map (join.inr _ _) (𝟙 _) ≫ tailTriangle T n =
    join.map (join.inl _ _) (𝟙 _) ≫ tailTriangle T (n + 1) ≫
      (corepresentableMap (seqMap T n)).elementsMap := by
  simp only [tailTriangle, Category.assoc]
  rw [tailFamily_toElements, ← join.map_comp_assoc, inr_tailEdge,
    ← nerve.join_map_nerveMap_joinWithTerminal_assoc, ← join.map_comp_assoc, ← join.map_comp_assoc,
    Category.id_comp, Category.id_comp, Category.assoc]

private lemma tailTriangle_π (n : ℕ) :
    tailTriangle T n ≫ (corepresentable (seqObj T n)).elementsπ =
      join.map (infiniteSpine.edge n) (𝟙 _) ≫ strictCocone natSpine T := by
  rw [tailTriangle, strictCocone, Category.assoc, Category.assoc, CompatibleVertices.toElements_π,
    ← nerveMap_comp_nerveToSimplicialNerve, ← nerve.join_map_nerveMap_joinWithTerminal_assoc,
    ← join.map_comp_assoc, ← join.map_comp_assoc, tailEdge_comp, Category.id_comp]

private lemma const_comp_toElements {L : Type (max u v)} [SmallCategory L] {T : L ⥤ C}
    {M : SimplicialCopresheaf C} (m : CompatibleVertices T M) (l : L) :
    const (nerveEquiv.symm l) ≫ m.toElements =
      SSet.yonedaEquiv.symm (elementsVertex (coneHom (m.app l))) := by
  rw [← m.toElements_app_vertex, SSet.yonedaEquiv_symm_zero]
  exact const_comp _ _

private lemma inl_inl_tailTriangle (n : ℕ) :
    join.inl _ _ ≫ join.inl _ _ ≫ tailTriangle T n =
      SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom (seqObj T n))) := by
  rw [tailTriangle, join.inl_map_assoc, nerve.inl_joinWithTerminal_assoc, ← Category.assoc,
    inl_leEdge, ← Category.assoc]
  refine (const_comp_toElements (tailFamily T n) (.of (tailMk n le_rfl))).trans ?_
  rw [Collage.idHom_eq]
  refine congrArg (fun x : seqObj T n ⟶ seqObj T n ↦ SSet.yonedaEquiv.symm (elementsVertex
    (coneHom (M := corepresentable (seqObj T n)) (eHomEquiv SSet x)))) ?_
  exact ((WithTerminal.map (tailFunctor n) ⋙ T).congr_map
    ((isInitialIncl (isInitialTail n)).hom_ext _ (𝟙 _))).trans (Functor.map_id _ _)

private lemma inr_tailTriangle' (n : ℕ) : join.inr _ _ ≫ tailTriangle T n =
    SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom (T.obj .star))) ≫
      (corepresentableMap (T.map (WithTerminal.homFrom ⟨n⟩))).elementsMap := by
  rw [tailTriangle, join.inr_map_assoc, Category.id_comp, nerve.inr_joinWithTerminal_assoc]
  refine (const_comp_toElements (tailFamily T n) .star).trans ?_
  rw [Collage.idHom_eq]
  refine .trans ?_ (yonedaEquiv_symm_elementsVertex_comp _ _).symm
  refine congrArg (fun x ↦ SSet.yonedaEquiv.symm (elementsVertex
    (coneHom (M := corepresentable (seqObj T n)) x))) ?_
  exact ((eHomEquiv_comp_eHomWhiskerRight _ _).trans (by rw [Category.comp_id]; rfl)).symm

variable [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)]

/-- **Strict sequential colimits.** Let `T` be a sequence in `C` with a strict cocone. If the maps
of the sequence are cofibrations, in the sense that they induce Kan fibrations of mapping simplicial
sets, and if `Hom(S, Y)` maps to the limit of the `Hom(Tₙ, Y)` by trivial fibrations for the cone
point `S`, then the cocone is a colimit cocone in the simplicial nerve. -/
theorem isColimitCocone_natSpine
    (hf : ∀ n Y, Fibration (eHomWhiskerRight SSet (T.map (WithTerminal.incl.map
      (homOfLE (ULift.up_le.2 n.le_succ) : (⟨n⟩ : ULift.{max u v} ℕ) ⟶ ⟨n + 1⟩))) Y))
    (h : ∀ (Y : C) ⦃A B : SSet.{v}⦄ (i : A ⟶ B) [Mono i] (a : A ⟶ (T.obj .star ⟶[SSet] Y))
      (b : ∀ n : ℕ, B ⟶ (T.obj (.of ⟨n⟩) ⟶[SSet] Y)),
      (∀ n, b (n + 1) ≫ eHomWhiskerRight SSet (T.map (WithTerminal.incl.map
        (homOfLE (ULift.up_le.2 n.le_succ) : (⟨n⟩ : ULift.{max u v} ℕ) ⟶ ⟨n + 1⟩))) Y = b n) →
      (∀ n, a ≫ eHomWhiskerRight SSet (T.map (WithTerminal.homFrom ⟨n⟩)) Y = i ≫ b n) →
      ∃ l : B ⟶ (T.obj .star ⟶[SSet] Y), i ≫ l = a ∧
        ∀ n, l ≫ eHomWhiskerRight SSet (T.map (WithTerminal.homFrom ⟨n⟩)) Y = b n) :
    IsColimitCocone (strictCocone natSpine T) := by
  let E : TowerOver (SimplicialNerve C) :=
    { obj n := (corepresentable (seqObj T n)).elements
      proj n := (corepresentable (seqObj T n)).elementsπ
      map n := (corepresentableMap (seqMap T n)).elementsMap
      map_proj n := Hom.elementsMap_π _ }
  have (n : ℕ) : LeftFibration (E.proj n) :=
    leftFibration_elementsπ _ fun Y ↦ inferInstanceAs (SSet.KanComplex (seqObj T n ⟶[SSet] Y))
  have (n : ℕ) : LeftFibration (E.map n) := Hom.leftFibration_elementsMap _ (hf n)
  obtain ⟨L, s, θ, hθ, hθs, hs, hL, hL'⟩ := exists_rlp_elements_tower
    (M := fun n ↦ corepresentable (seqObj T n))
    (fun n ↦ corepresentableMap (seqMap T n)) (K := corepresentable (T.obj .star))
    (fun n ↦ corepresentableMap (T.map (WithTerminal.homFrom (ULift.up n))))
    (fun n Y ↦ by
      refine (eHomWhiskerRight_comp _ _ _ _).symm.trans ?_
      rw [← T.map_comp]
      rfl) h
  refine E.isColimitCocone_infiniteSpine (L := L) (s := s) hs hL hL' (tailTriangle T) (fun n ↦ ?_)
    (inr_tailTriangle T)
    (t := SSet.yonedaEquiv.symm (elementsVertex (Collage.idHom (T.obj .star))) ≫ θ) ?_
    (fun n ↦ ?_) fun n ↦ (tailTriangle_π T n).symm
  · rw [inl_inl_tailTriangle, Equiv.apply_symm_apply]
    exact isInitialVertex_elementsVertex_idHom _
  · rw [SSet.yonedaEquiv_comp, isInitialVertex_app_iff_of_rlp_monomorphisms hθ,
      Equiv.apply_symm_apply]
    exact isInitialVertex_elementsVertex_idHom _
  · rw [Category.assoc, hθs, inr_tailTriangle']

omit [∀ X Y : C, SSet.KanComplex (X ⟶[SSet] Y)] in
private lemma coneIso_hom_yonedaEquiv_symm_comp {L : Type (max u v)} [SmallCategory L] (T : L ⥤ C)
    {a b : L} (f : a ⟶ b) : ((join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) ≫
      nerveToSimplicialNerve T =
        (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (edgeMk (T.map f)).edge := by
  rw [Category.assoc]
  refine congrArg ((join.coneIso 0).hom ≫ ·) ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
  exact congrArg SSet.yonedaEquiv.symm (nerveToSimplicialNerve_app_mk₁ T f)

private lemma join_map_const_joinWithTerminal {L : Type w} [SmallCategory L] (a : L) :
    join.map (const (nerveEquiv.symm a)) (𝟙 Δ[0]) ≫ nerve.joinWithTerminal L =
      (join.coneIso 0).hom ≫
        SSet.yonedaEquiv.symm (nerve.edgeMk (WithTerminal.homFrom a)).edge := by
  refine nerve.join_hom_ext_of_isTerminal WithTerminal.starTerminal ?_ ?_ ?_
  · rw [join.inr_map_assoc, Category.id_comp, nerve.inr_joinWithTerminal]
  · rw [join.inr_comp_coneIso_hom_assoc]
    exact (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm (nerve.edgeMk (WithTerminal.homFrom a)).tgt_eq).trans
        (SSet.yonedaEquiv_symm_zero _))
  · rw [join.inl_map_assoc, nerve.inl_joinWithTerminal, join.inl_comp_coneIso_hom_assoc,
      ← SimplexCategory.δ_one_eq_const]
    refine .trans ?_ ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      ((congrArg SSet.yonedaEquiv.symm (nerve.edgeMk (WithTerminal.homFrom a)).src_eq).trans
        (SSet.yonedaEquiv_symm_zero _))).symm
    exact const_comp _ _

/-- **Sequential colimits in the simplicial nerve.** Let `X₀ ⟶ X₁ ⟶ ⋯` be a sequence of cofibrations
in `C`, in the sense that they induce Kan fibrations of mapping simplicial sets, and let `S` be a
strict cocone under it such that `Hom(S, Y)` maps to the limit of the `Hom(Xₙ, Y)` by trivial
fibrations. Then `S` is a colimit of the sequence in the simplicial nerve, with the given maps to
`S`. -/
theorem exists_isColimitCocone_sequence {X : ℕ → C} (i : ∀ n, X n ⟶ X (n + 1)) {S : C}
    (j : ∀ n, X n ⟶ S) (hj : ∀ n, i n ≫ j (n + 1) = j n)
    (hf : ∀ n Y, Fibration (eHomWhiskerRight SSet (i n) Y))
    (h : ∀ (Y : C) ⦃A B : SSet.{v}⦄ (k : A ⟶ B) [Mono k] (a : A ⟶ (S ⟶[SSet] Y))
      (b : ∀ n : ℕ, B ⟶ (X n ⟶[SSet] Y)),
      (∀ n, b (n + 1) ≫ eHomWhiskerRight SSet (i n) Y = b n) →
      (∀ n, a ≫ eHomWhiskerRight SSet (j n) Y = k ≫ b n) →
      ∃ l : B ⟶ (S ⟶[SSet] Y), k ≫ l = a ∧ ∀ n, l ≫ eHomWhiskerRight SSet (j n) Y = b n) :
    ∃ r : join infiniteSpine.{max u v} Δ[0] ⟶ SimplicialNerve C, IsColimitCocone r ∧
      (∀ n, infiniteSpine.edge n ≫ join.inl _ _ ≫ r =
        (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (edgeMk (i n)).edge) ∧
      ∀ n, join.map (join.inl _ _ ≫ infiniteSpine.edge n) (𝟙 _) ≫ r =
        (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (edgeMk (j n)).edge := by
  let F : ULift.{max u v} ℕ ⥤ C :=
    Monotone.functor (f := ULift.down) (fun _ _ h ↦ h) ⋙ Functor.ofSequence i
  have hF (n : ℕ) : F.map (homOfLE (ULift.up_le.2 n.le_succ) :
      (⟨n⟩ : ULift.{max u v} ℕ) ⟶ ⟨n + 1⟩) = i n := Functor.ofSequence_map_homOfLE_succ i n
  have hc {a b : ℕ} (f : a ⟶ b) : (Functor.ofSequence i).map f ≫ j b = j a := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le f.le
    induction m with
    | zero =>
      obtain rfl : f = 𝟙 a := Subsingleton.elim _ _
      exact (congrArg (· ≫ j a) ((Functor.ofSequence i).map_id a)).trans (Category.id_comp _)
    | succ m ih =>
      obtain rfl : f = homOfLE (a.le_add_right m) ≫ homOfLE (a + m).le_succ :=
        Subsingleton.elim _ _
      refine (congrArg (· ≫ j (a + m + 1)) ((Functor.ofSequence i).map_comp _ _)).trans ?_
      rw [Category.assoc]
      refine (congrArg (_ ≫ ·) (.trans (congrArg (· ≫ j (a + m + 1))
        (Functor.ofSequence_map_homOfLE_succ i (a + m))) (hj (a + m)))).trans (ih _)
  let T : WithTerminal (ULift.{max u v} ℕ) ⥤ C :=
    WithTerminal.lift F (fun n ↦ j n.down) fun _ _ f ↦ hc (homOfLE f.le)
  refine ⟨strictCocone natSpine T, isColimitCocone_natSpine T (fun n Y ↦ ?_) ?_, fun n ↦ ?_,
    fun n ↦ ?_⟩
  · exact (congrArg (fun k : X n ⟶ X (n + 1) ↦ Fibration (eHomWhiskerRight SSet k Y)) (hF n)).mpr
      (hf n Y)
  · intro Y A B k _ a b hb hab
    refine h Y k a b (fun n ↦ ?_) hab
    exact (congrArg (fun k : X n ⟶ X (n + 1) ↦ b (n + 1) ≫ eHomWhiskerRight SSet k Y)
      (hF n)).symm.trans (hb n)
  · rw [strictCocone, join.inl_map_assoc, nerve.inl_joinWithTerminal_assoc, edge_natSpine_assoc,
      leEdge, nerveMap_comp_nerveToSimplicialNerve, coneIso_hom_yonedaEquiv_symm_comp]
    exact congrArg (fun k : X n ⟶ X (n + 1) ↦
      (join.coneIso 0).hom ≫ SSet.yonedaEquiv.symm (edgeMk k).edge) (hF n)
  · rw [strictCocone, ← join.map_comp_assoc, Category.assoc, edge_natSpine, inl_leEdge,
      Category.id_comp, ← Category.assoc, join_map_const_joinWithTerminal,
      coneIso_hom_yonedaEquiv_symm_comp]
    rfl

end Strict

end CategoryTheory.SimplicialNerve
