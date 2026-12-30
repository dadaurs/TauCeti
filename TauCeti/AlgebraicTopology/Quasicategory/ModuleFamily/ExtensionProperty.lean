/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.ModuleFamily.FreeExtension

/-!
# The extension property of categories of modules

Let `F : C ⟶ E` be a symmetric monoidal functor, let `a` be a commutative algebra in `C`, and let
`φ : F a ⟶ b` be a map of commutative algebras. The example is `E = Mod_a(C)` with the free modules
`F = a ⊗ -` and the canonical map `φ : a ⊗ a ⟶ a`. We say that `φ` has the *extension property* if
for every symmetric monoidal functor `T : C ⟶ D` which preserves realizations and every map
`φ' : T a ⟶ b'` to a unit algebra, there is a symmetric monoidal functor `G : E ⟶ D` with an
equivalence `T ≃ G F` which takes `φ'` to `G φ`. We show that the category of modules has this
property, and that the property is invariant under equivalences.

## Main definitions and results

* `SSet.CoCartesianFunctor.HasExtensionProperty F φ`
* `SSet.modulesOver.hasExtensionProperty_freeFunctor`

## References

* J. Lurie, *Higher Algebra*, Sections 4.8.4 and 4.8.5.
* P. Scholze, *Geometry and Higher Category Theory*, Lecture III, Theorem 3.11.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite TauCeti
  TauCeti.MarkedFinPointed SSet.InfinityOperad

namespace SSet

open HomotopyCategory LiftCategory moduleFamily modulesOver

/-- A map to the total space of `q` is a *coCartesian lift* if it sends all edges to coCartesian
edges. The coCartesian lifts of the identity of the finite pointed sets are the unit algebras. -/
@[expose]
def IsCoCartesianLift {K X B : SSet.{u}} (q : X ⟶ B) (b : K ⟶ X) : Prop :=
  ∀ ⦃m n : K _⦋0⦌⦄ (e : Edge m n), (e.map b).IsCoCartesian q

variable {X : SSet.{u}} {q : X ⟶ nerve FinPointed.{u}}

/-- A morphism of sections between commutative algebras is given by an edge in the quasicategory of
commutative algebras. -/
lemma exists_edge_commAlgebras {a b : LiftCategory q (𝟙 (nerve FinPointed.{u}))}
    (J : Homotopy a.val b.val) (hJ : J.h ≫ q = fst _ _ ≫ 𝟙 _)
    (ha : ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n), FinPointed.inert e.edge.hom →
      (e.map a.val).IsCoCartesian q)
    (hb : ∀ ⦃m n : (nerve FinPointed.{u}) _⦋0⦌⦄ (e : Edge m n), FinPointed.inert e.edge.hom →
      (e.map b.val).IsCoCartesian q) :
    ∃ (A B : (commAlgebras q : SSet) _⦋0⦌) (φ : Edge A B), algebraSection A = a.val ∧
      algebraSection B = b.val ∧ CartesianMonoidalCategory.lift (fst _ _)
        (snd _ _ ≫ yonedaEquiv.symm φ.edge) ≫ univAlgebra q = J.h := by
  have h (z : Δ[1] _⦋0⦌) : (ihomOver.obj₀Equiv ((ihomOver.homEquiv.symm ⟨J.h, hJ⟩ :
      Δ[1] ⟶ ihomOver q (𝟙 _)).app _ z)).val =
        CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ J.h := by
    rw [ihomOver.obj₀Equiv_app_coe, Equiv.apply_symm_apply]
  have h₀ : CartesianMonoidalCategory.lift (𝟙 (nerve FinPointed.{u}))
      (const (stdSimplex.obj₀Equiv.symm 0)) ≫ J.h = a.val := J.h₀
  have h₁ : CartesianMonoidalCategory.lift (𝟙 (nerve FinPointed.{u}))
      (const (stdSimplex.obj₀Equiv.symm 1)) ≫ J.h = b.val := J.h₁
  let Φ : Δ[1] ⟶ commAlgebras q := Subcomplex.lift (ihomOver.homEquiv.symm ⟨J.h, hJ⟩) (by
    rw [commAlgebras_eq_fullEnhancedSubcategory, range_le_fullEnhancedSubcategory_iff]
    intro z m n e he
    rw [h]
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    fin_cases i
    · exact (ha e he).of_edge_eq (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) h₀).symm
    · exact (hb e he).of_edge_eq (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) h₁).symm)
  have hΦ : nerve FinPointed.{u} ◁ Φ ≫ univAlgebra q = J.h := by
    rw [← ihomOver.homEquiv_comp_coe, Subcomplex.lift_ι, Equiv.apply_symm_apply]
  have hs (z : Δ[1] _⦋0⦌) : algebraSection (Φ.app _ z) =
      CartesianMonoidalCategory.lift (𝟙 _) (const z) ≫ J.h := by
    rw [← hΦ, lift_whiskerLeft_assoc, const_comp]
  let ε : Edge (X := Δ[1]) (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1) :=
    .mk (yonedaEquiv (𝟙 _)) (stdSimplex.obj₀Equiv.injective rfl)
      (stdSimplex.obj₀Equiv.injective rfl)
  refine ⟨_, _, ε.map Φ, (hs _).trans h₀, (hs _).trans h₁, ?_⟩
  have hε : yonedaEquiv.symm (ε.map Φ).edge = Φ := by
    rw [Equiv.symm_apply_eq]
    exact (Edge.map_edge _ _).trans ((yonedaEquiv_comp (𝟙 _) Φ).symm.trans
      (congrArg yonedaEquiv (Category.id_comp Φ)))
  rw [hε, ← hΦ]
  exact congrArg (· ≫ univAlgebra q) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- The *extension property* of a map of commutative algebras `φ : F a ⟶ b`: each symmetric monoidal
functor `T` out of `C` with a map `T a ⟶ b'` to a unit algebra is of the form `G F`, such that the
map is the image of `φ` under `G`. All functors preserve realizations. -/
@[expose]
def CoCartesianFunctor.HasExtensionProperty {Y : SSet.{u}} {y : Y ⟶ nerve FinPointed.{u}}
    (F : CoCartesianFunctor q y) {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))}
    {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    (φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b) : Prop :=
  ∀ ⦃X' : SSet.{u}⦄ ⦃q' : X' ⟶ nerve FinPointed.{u}⦄ [SymmetricMonoidal q'],
    HasFiberwiseRealizations q' → ∀ (T : CoCartesianFunctor q q'),
      T.PreservesFiberwiseRealizations → ∀ ⦃b' : LiftCategory q' (𝟙 (nerve FinPointed.{u}))⦄,
        IsCoCartesianLift q' b'.val → ∀ φ' : (push T.hom T.hom_comp (𝟙 _)).obj a ⟶ b',
          ∃ (G : CoCartesianFunctor y q') (l : of (p := q') (r := q) T.hom T.hom_comp ⟶
              of (F.hom ≫ G.hom) (by rw [Category.assoc, G.hom_comp, F.hom_comp]))
            (θ : (push G.hom G.hom_comp (𝟙 _)).obj b ⟶ b'),
              G.PreservesFiberwiseRealizations ∧ IsIso l ∧
                ((precomp a.val q' a.property).map l ≫ (push G.hom G.hom_comp (𝟙 _)).map φ) ≫ θ =
                  φ'

private lemma comp_map_comp_map {C D : Type*} [Category* C] [Category* D] (Φ : C ⥤ D)
    {x y z w : C} {v v' : D} (f : v ⟶ Φ.obj x) (g : x ⟶ y) (h : y ⟶ z) (k : z ⟶ w)
    (t : Φ.obj w ⟶ v') :
    ((f ≫ Φ.map g) ≫ Φ.map h) ≫ Φ.map k ≫ t = (f ≫ Φ.map (g ≫ h ≫ k)) ≫ t := by
  simp

/-- **Invariance of the extension property.** Let `E : D' ⟶ D` be a symmetric monoidal functor which
preserves realizations and which identifies `φ' : F' a ⟶ b'` with `φ : F a ⟶ b`. If `φ` has the
extension property, then so does `φ'`. -/
theorem CoCartesianFunctor.HasExtensionProperty.of_comp {Y Y' : SSet.{u}}
    {y : Y ⟶ nerve FinPointed.{u}} {y' : Y' ⟶ nerve FinPointed.{u}} [InnerFibration q]
    [InnerFibration y] [InnerFibration y'] {F : CoCartesianFunctor q y}
    {F' : CoCartesianFunctor q y'}
    {a : LiftCategory q (𝟙 (nerve FinPointed.{u}))} {b : LiftCategory y (𝟙 (nerve FinPointed.{u}))}
    {b' : LiftCategory y' (𝟙 (nerve FinPointed.{u}))}
    {φ : (push F.hom F.hom_comp (𝟙 _)).obj a ⟶ b} (h : F.HasExtensionProperty φ)
    {φ' : (push F'.hom F'.hom_comp (𝟙 _)).obj a ⟶ b'} (E : CoCartesianFunctor y' y)
    (hE : E.PreservesFiberwiseRealizations)
    (χ : of (p := y) (r := q) (F'.hom ≫ E.hom) (by rw [Category.assoc, E.hom_comp, F'.hom_comp]) ≅
      of F.hom F.hom_comp) (β : (push E.hom E.hom_comp (𝟙 _)).obj b' ⟶ b)
    (hφ : (push E.hom E.hom_comp (𝟙 _)).map φ' ≫ β = (precomp a.val y a.property).map χ.hom ≫ φ) :
    F'.HasExtensionProperty φ' := by
  intro X' q' _ hq' T hT c hc ψ
  have hc' : CoCartesianFibration q' := SymmetricMonoidal.toCoCartesianFibration
  have _ := hc'.toInnerFibration
  obtain ⟨G, l, θ, hG, hl, h⟩ := h hq' T hT hc ψ
  let κ := (push G.hom G.hom_comp q).map χ.inv
  have hκ : IsIso κ := inferInstance
  let G' : CoCartesianFunctor y' q' :=
    { hom := E.hom ≫ G.hom
      hom_comp := by rw [Category.assoc, G.hom_comp, E.hom_comp]
      isCoCartesian_map _ hf := (G.isCoCartesian_map _ (E.isCoCartesian_map _ hf)).of_edge_eq rfl }
  refine ⟨G', l ≫ κ, (push G.hom G.hom_comp (𝟙 _)).map β ≫ θ,
    preservesFiberwiseRealizations_iff.2 fun s c hs hc ↦
      preservesFiberwiseRealizations_iff.1 hG s (c ≫ E.hom) (by rw [Category.assoc, E.hom_comp, hs])
        (preservesFiberwiseRealizations_iff.1 hE s c hs hc),
    @IsIso.comp_isIso _ _ _ _ _ _ _ hl hκ, ?_⟩
  have h₁ : (precomp a.val q' a.property).map κ =
      (push G.hom G.hom_comp (𝟙 _)).map ((precomp a.val y a.property).map χ.inv) :=
    (push_map_precomp_map G.hom G.hom_comp a.val a.property χ.inv).symm
  have h₂ : (push (E.hom ≫ G.hom) (by rw [Category.assoc, G.hom_comp, E.hom_comp]) (𝟙 _)).map φ' =
      (push G.hom G.hom_comp (𝟙 _)).map ((push E.hom E.hom_comp (𝟙 _)).map φ') :=
    (push_map_push_map E.hom E.hom_comp G.hom G.hom_comp φ').symm
  have h₃ : (precomp a.val y a.property).map χ.inv ≫ (push E.hom E.hom_comp (𝟙 _)).map φ' ≫ β =
      φ := by
    refine (congrArg (_ ≫ ·) hφ).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ φ) (((precomp a.val y a.property).map_comp _ _).symm.trans
      ((congrArg _ χ.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _)))).trans ?_
    exact Category.id_comp φ
  have h₄ : (precomp a.val q' a.property).map (l ≫ κ) =
      (precomp a.val q' a.property).map l ≫
        (push G.hom G.hom_comp (𝟙 _)).map ((precomp a.val y a.property).map χ.inv) :=
    (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) h₁)
  refine (congrArg (· ≫ _) (congrArg₂ (· ≫ ·) h₄ h₂)).trans (.trans ?_ h)
  refine .trans ?_ (congrArg (fun z ↦ (_ ≫ (push G.hom G.hom_comp (𝟙 _)).map z) ≫ θ) h₃)
  exact comp_map_comp_map (push G.hom G.hom_comp (𝟙 _)) _ _ _ _ _

variable [SymmetricMonoidal q]

namespace modulesOver

variable (A : (commAlgebras q : SSet) _⦋0⦌) (hq : HasFiberwiseRealizations q)
  (c : UnitalCleavage q) {s : X ⟶ bare A} (hs : s ≫ bareEval A = 𝟙 X)

/-- **The extension property of the category of modules.** -/
theorem hasExtensionProperty_freeFunctor
    {ε : of (p := π A) (r := π A) (forgetTensor A ≫ (freeFunctor A hq c hs).hom)
      (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]) ⟶
        of (𝟙 _) (Category.id_comp _)}
    (hε : (precomp (forgetTensor A) q (forgetTensor_comp A)).map (freeUnitHom A hq c hs) ≫
      (push (forgetTensor A) (forgetTensor_comp A) (π A)).map ε =
        𝟙 (of (forgetTensor A) (forgetTensor_comp A))) :
    (freeFunctor A hq c hs).HasExtensionProperty (a := of (self A ≫ forgetTensor A)
      (by rw [Category.assoc, forgetTensor_comp, self_π])) (b := of (self A) (self_π A))
        ((precomp (self A) (π A) (self_π A)).map ε) := by
  intro X' q' _ hq' T hT b' hb' φ'
  have hc' : CoCartesianFibration q' := SymmetricMonoidal.toCoCartesianFibration
  have hi' := hc'.toInnerFibration
  have hπ : CoCartesianFibration (π A) := coCartesianFibration_π A hq
  have hself : self A ≫ forgetTensor A = algebraSection A := self_forgetTensor A
  obtain ⟨J, hJ, rfl⟩ := exists_homClass_eq φ'
  obtain ⟨A', u, φ, hA', hu, hφ⟩ := exists_edge_commAlgebras J hJ (fun m n e he ↦ by
    refine (T.isCoCartesian_map _ (isCoCartesian_map_algebraSection A e he)).of_edge_eq ?_
    exact congrArg (fun F ↦ T.hom.app (op ⦋1⦌) (F.app (op ⦋1⦌) e.edge)) hself.symm)
    fun _ _ e _ ↦ hb' e
  obtain rfl : (T.mapAlgebras.app _ A) = A' := algebraSection_injective (by
    rw [CoCartesianFunctor.algebraSection_mapAlgebras, hA', ← hself]
    rfl)
  obtain ⟨G, L, hL, K, hK, hG, hLe, hGs, hKs, h⟩ := CoCartesianFunctor.exists_freeExtension
    hT hq hq' A c hs (fun m n e ↦ (hb' e).of_edge_eq
      (congrArg (fun F ↦ F.app (op ⦋1⦌) e.edge) hu).symm) φ
  refine ⟨G, homClass L hL, eqToHom (Subtype.ext (hGs.trans hu)), hG,
    isIso_homClass (a := of T.hom T.hom_comp) (b := of ((freeFunctor A hq c hs).hom ≫ G.hom)
      (by rw [Category.assoc, G.hom_comp, CoCartesianFunctor.hom_comp])) L hL hLe, ?_⟩
  let P := precomp (self A) q' (self_π A)
  let l : of (p := q') (r := q) T.hom T.hom_comp ⟶ of ((freeFunctor A hq c hs).hom ≫ G.hom)
    (by rw [Category.assoc, G.hom_comp, CoCartesianFunctor.hom_comp]) := homClass L hL
  have h₁ : (precomp (self A ≫ forgetTensor A) q'
      (by rw [Category.assoc, forgetTensor_comp, self_π])).map l =
        P.map ((precomp (forgetTensor A) q' (forgetTensor_comp A)).map l) :=
    (precomp_map_precomp_map (forgetTensor A) (forgetTensor_comp A) (self A) (self_π A) l).symm
  have h₂ : (push G.hom G.hom_comp (𝟙 _)).map ((precomp (self A) (π A) (self_π A)).map ε) =
      P.map ((push G.hom G.hom_comp (π A)).map ε) :=
    push_map_precomp_map G.hom G.hom_comp (self A) (self_π A) ε
  have h₃ := precomp_map_homClass (a := of (forgetTensor A ≫ T.hom)
    (by rw [Category.assoc, CoCartesianFunctor.hom_comp, forgetTensor_comp]))
      (b := of G.hom G.hom_comp) (self A) (self_π A) K hK
  refine (congrArg (· ≫ _) ((congrArg₂ (· ≫ ·) h₁ h₂).trans ((P.map_comp _ _).symm.trans
    ((congrArg P.map (h ε hε)).trans h₃)))).trans ?_
  refine (congrArg (· ≫ _) (homClass_eq_eqToHom_comp rfl (Subtype.ext (hGs.trans hu)).symm
    (H' := J) ((Homotopy.precomp_h _ _).trans (hKs.trans hφ)) _)).trans ?_
  exact (Category.assoc _ _ _).trans ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))

end modulesOver

end SSet
