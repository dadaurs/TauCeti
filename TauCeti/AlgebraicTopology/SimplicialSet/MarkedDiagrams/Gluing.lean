/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Postcomp
public import TauCeti.AlgebraicTopology.SimplicialSet.MarkedDiagrams.Family
import TauCeti.AlgebraicTopology.SimplicialSet.DiagramCore.Uniqueness
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Gluing diagrams from interpolations

Let `f : A ⟶ B` be a map of simplicial sets. Suppose that every simplex `x : Δ[n] ⟶ B` is the
diagonal of a diagram `S x ⊗ M x ⟶ B`, where `M x` is a weakly contractible space of choices
and `S x` is a simplicial set of parameters, and that on a simplicial subset of parameters
`X x ⟶ S x` this diagram lifts to `A`. If marked diagrams in quasicategories extend from
`X x` to `S x` in a homotopically unique way, then every diagram `v : A ⟶ Q` in a
quasicategory extends along `f`, up to equivalence, and the extension is compatible with
postcomposition.

The space of extensions of `v` over `x` is the fibre product of `M x` with the marked
diagrams on `S x` over those on `X x`. It is a trivial fibration over `M x`, hence weakly
contractible, and restriction to the diagonal maps it to the space of diagrams on `Δ[n]`.

## Main declarations

* `SSet.Interpolation f`: the interpolating data.
* `SSet.Interpolation.exists_extension`: extension of diagrams along `f`.
* `SSet.Interpolation.isEquivalence_hoFunctor_map_pre`: restriction along `f` induces an
  equivalence of homotopy categories of diagrams.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, Section 5.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

universe u

namespace SSet

/-- Diagrams over the simplices of `B`, depending on choices, which lift to `A` on a part of
their domain and have the given simplices as their diagonals. -/
structure Interpolation {A B : SSet.{u}} (f : A ⟶ B) where
  /-- The choices. -/
  M : B.Elements ⥤ SSet.{u}
  /-- The parameters. -/
  S : B.Elementsᵒᵖ ⥤ SSet.{u}
  /-- The parameters over which the diagrams lift. -/
  X : B.Elementsᵒᵖ ⥤ SSet.{u}
  /-- Inclusion of parameters. -/
  ι : X ⟶ S
  /-- The marked edges of parameters. -/
  W : ∀ x : B.Elements, Set ((S.obj (op x)) _⦋1⦌)
  map_mem : ∀ ⦃x y : B.Elements⦄ (g : x ⟶ y), ∀ w ∈ W y, (S.map g.op).app _ w ∈ W x
  /-- The lifted diagrams. -/
  φ : ∀ x : B.Elements, X.obj (op x) ⊗ M.obj x ⟶ A
  φ_naturality : ∀ ⦃x y : B.Elements⦄ (g : x ⟶ y),
    X.map g.op ▷ M.obj x ≫ φ x = X.obj (op y) ◁ M.map g ≫ φ y
  φ_mem : ∀ x, ∀ w : (X.obj (op x)) _⦋1⦌, (ι.app (op x)).app _ w ∈ W x →
    ∀ r, (Edge.mk' ((φ x).app _ (w, r))).IsEquivalence
  /-- The interpolating diagrams. -/
  ψ : ∀ x : B.Elements, S.obj (op x) ⊗ M.obj x ⟶ B
  ψ_naturality : ∀ ⦃x y : B.Elements⦄ (g : x ⟶ y),
    S.map g.op ▷ M.obj x ≫ ψ x = S.obj (op y) ◁ M.map g ≫ ψ y
  ψ_mem : ∀ x, ∀ w ∈ W x, ∀ r, (Edge.mk' ((ψ x).app _ (w, r))).IsEquivalence
  φ_comp : ∀ x, φ x ≫ f = ι.app (op x) ▷ M.obj x ≫ ψ x
  /-- The diagonals. -/
  d : ∀ x : B.Elements, stdSimplex.obj x.obj.unop ⟶ S.obj (op x)
  d_naturality : ∀ ⦃x y : B.Elements⦄ (g : x ⟶ y),
    d y ≫ S.map g.op = stdSimplex.map g.hom.unop ≫ d x
  d_mem : ∀ x (y : (stdSimplex.obj x.obj.unop : SSet.{u}) _⦋0⦌),
    (S.obj (op x)).σ 0 ((d x).app _ y) ∈ W x
  d_ψ : ∀ x, d x ▷ M.obj x ≫ ψ x = fst _ _ ≫ yonedaEquiv.symm x.val

namespace Interpolation

variable {A B : SSet.{u}} {f : A ⟶ B} (F : Interpolation f)

/-- Marked diagrams extend along the inclusion of parameters in a homotopically unique way. -/
@[expose]
def HasExtensions : Prop :=
  ∀ (x : B.Elements) (Q : SSet.{u}) [Q.Quasicategory],
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (markedDiagrams.pre (W := F.W x) (W' := {w | (F.ι.app (op x)).app _ w ∈ F.W x}) Q
        (F.ι.app (op x)) (fun _ h ↦ h))

/-- If the diagrams lift over all the parameters, there is nothing to extend. -/
lemma hasExtensions_of_isIso [IsIso F.ι] : F.HasExtensions := by
  intro x Q _
  have := markedDiagrams.isIso_pre (Q := Q) (W := F.W x)
    (W' := {w | (F.ι.app (op x)).app _ w ∈ F.W x}) (F.ι.app (op x)) (fun _ h ↦ h) (fun _ h ↦ h)
  exact MorphismProperty.rlp_of_isIso _ _

variable (Q : SSet.{u}) {Q' : SSet.{u}}

/-- Marked diagrams on all the parameters. -/
private abbrev total : B.Elements ⥤ SSet.{u} := markedDiagrams.functor F.map_mem Q

private lemma X_map_mem ⦃x y : B.Elements⦄ (g : x ⟶ y) (w : (F.X.obj (op y)) _⦋1⦌)
    (hw : (F.ι.app (op y)).app _ w ∈ F.W y) :
    (F.ι.app (op x)).app _ ((F.X.map g.op).app _ w) ∈ F.W x := by
  have := congrArg (fun a : F.X.obj (op y) ⟶ F.S.obj (op x) ↦ a.app _ w) (F.ι.naturality g.op)
  exact Set.mem_of_eq_of_mem this (F.map_mem g _ hw)

/-- Marked diagrams on the partial parameters. -/
private abbrev part : B.Elements ⥤ SSet.{u} :=
  markedDiagrams.functor (S := F.X)
    (W := fun x ↦ {w | (F.ι.app (op x)).app _ w ∈ F.W x}) F.X_map_mem Q

private abbrev res : F.total Q ⟶ F.part Q :=
  markedDiagrams.restrict F.ι (fun _ _ h ↦ h) Q

variable {Q}

/-- The partial diagrams determined by a diagram on `A`. -/
private abbrev partial' (v : A ⟶ Q) : F.M ⟶ F.part Q :=
  markedDiagrams.classify (fun x ↦ F.φ x ≫ v)
    (fun _ _ g ↦ by rw [← Category.assoc, F.φ_naturality, Category.assoc])
    (fun x w hw r ↦ (F.φ_mem x w hw r).mk'_app v)

/-- The diagrams determined by a diagram on `B`. -/
private abbrev strict (g : B ⟶ Q) : F.M ⟶ F.total Q :=
  markedDiagrams.classify (fun x ↦ F.ψ x ≫ g)
    (fun _ _ a ↦ by rw [← Category.assoc, F.ψ_naturality, Category.assoc])
    (fun x w hw r ↦ (F.ψ_mem x w hw r).mk'_app g)

private lemma strict_res (g : B ⟶ Q) : F.strict g ≫ F.res Q = F.partial' (f ≫ g) := by
  refine markedDiagrams.natTrans_ext fun x ↦ ?_
  change (markedDiagrams.lift _ _ ≫ markedDiagrams.pre _ _ _) ≫ _ = markedDiagrams.lift _ _ ≫ _
  rw [Category.assoc, markedDiagrams.pre_ι, markedDiagrams.lift_ι_assoc, markedDiagrams.lift_ι,
    curry_pre_app, ← Category.assoc, ← F.φ_comp, Category.assoc]

private lemma partial_postcomp (v : A ⟶ Q) (q : Q ⟶ Q') :
    F.partial' v ≫ markedDiagrams.postcomp q = F.partial' (v ≫ q) := by
  refine markedDiagrams.natTrans_ext fun x ↦ ?_
  change (markedDiagrams.lift _ _ ≫ markedDiagrams.post _ _) ≫ _ = markedDiagrams.lift _ _ ≫ _
  rw [Category.assoc, markedDiagrams.post_ι, markedDiagrams.lift_ι_assoc, markedDiagrams.lift_ι,
    ← curry_natural_right, Category.assoc]

/-- The space of extensions of a diagram. -/
private abbrev ext (v : A ⟶ Q) : B.Elements ⥤ SSet.{u} := pullback (F.partial' v) (F.res Q)

private lemma isWeaklyContractible_ext [Q.Quasicategory] (hF : F.HasExtensions)
    (hM : ∀ x, IsWeaklyContractible (F.M.obj x)) (v : A ⟶ Q) (x : B.Elements) :
    IsWeaklyContractible ((F.ext v).obj x) := by
  have sq := (IsPullback.of_hasPullback (F.partial' v) (F.res Q)).map ((evaluation _ _).obj x)
  have : IsWeakHomotopyEquivalence ((pullback.fst (F.partial' v) (F.res Q)).app x) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      (MorphismProperty.of_isPullback sq.flip (hF x Q))
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    ((pullback.fst (F.partial' v) (F.res Q)).app x)).mpr (hM x)

variable (Q) in
/-- Restriction to the diagonal. -/
private def diagonal [Q.Quasicategory] :
    F.total Q ⟶ Functor.Elements.π B ⋙ diagramCore Q where
  app x := markedDiagrams.toCore Q (F.d x) (F.d_mem x)
  naturality x y g := by
    refine (cancel_mono ((ihom (stdSimplex.obj y.obj.unop)).obj Q).core.ι).mp ?_
    change (markedDiagrams.pre Q (F.S.map g.op) _ ≫ markedDiagrams.toCore Q (F.d y) _) ≫ _ =
      (markedDiagrams.toCore Q (F.d x) _ ≫
        core.map ((MonoidalClosed.pre (stdSimplex.map g.hom.unop)).app Q)) ≫ _
    rw [Category.assoc, Category.assoc, markedDiagrams.toCore_ι, core.map_ι,
      markedDiagrams.pre_ι_assoc, markedDiagrams.toCore_ι_assoc, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← MonoidalClosed.pre_map, F.d_naturality]

private lemma diagonal_mapTarget [Q.Quasicategory] [Q'.Quasicategory] (q : Q ⟶ Q') :
    F.diagonal Q ≫ Functor.whiskerLeft (Functor.Elements.π B) (diagramCore.mapTarget q) =
      markedDiagrams.postcomp q ≫ F.diagonal Q' := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  refine (cancel_mono ((ihom (stdSimplex.obj x.obj.unop)).obj Q').core.ι).mp ?_
  change (markedDiagrams.toCore Q (F.d x) _ ≫
      core.map ((ihom (stdSimplex.obj x.obj.unop)).map q)) ≫ _ =
    (markedDiagrams.post _ q ≫ markedDiagrams.toCore Q' (F.d x) _) ≫ _
  rw [Category.assoc, Category.assoc, markedDiagrams.toCore_ι, core.map_ι,
    markedDiagrams.post_ι_assoc, markedDiagrams.toCore_ι_assoc, NatTrans.naturality]

/-- A family over the parameters which is constant on the diagonal gives a constant family
of simplices. -/
private lemma lift_diagonal [Q.Quasicategory] {R : SSet.{u}} (x : B.Elements)
    (θ : F.S.obj (op x) ⊗ R ⟶ Q)
    (hθ : ∀ w ∈ F.W x, ∀ r, (Edge.mk' (θ.app _ (w, r))).IsEquivalence)
    (a : stdSimplex.obj x.obj.unop ⟶ Q) (h : F.d x ▷ R ≫ θ = fst _ _ ≫ a) :
    markedDiagrams.lift θ hθ ≫ (F.diagonal Q).app x = stdSimplex.isTerminalObj₀.from _ ≫
      (yonedaEquiv.symm ⟨(ihomObj₀Equiv (stdSimplex.obj x.obj.unop) Q).symm a,
        mem_core_obj_zero _⟩ : Δ[0] ⟶ ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core) := by
  refine (cancel_mono ((ihom (stdSimplex.obj x.obj.unop)).obj Q).core.ι).mp ?_
  change (markedDiagrams.lift θ hθ ≫ markedDiagrams.toCore Q (F.d x) _) ≫ _ = _
  rw [Category.assoc, Category.assoc, markedDiagrams.toCore_ι, markedDiagrams.lift_ι_assoc,
    curry_pre_app, h, yonedaEquiv_symm_comp]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (yonedaEquiv_symm_ihomObj₀Equiv_symm a)).symm
  rw [← curry_natural_left, whiskerLeft_fst_assoc]

private lemma strict_diagonal [Q.Quasicategory] (g : B ⟶ Q) (x : B.Elements) :
    (F.strict g).app x ≫ (F.diagonal Q).app x =
      stdSimplex.isTerminalObj₀.from _ ≫ ((diagramCore.sectionsEquiv B Q).symm g).app x := by
  rw [diagramCore.sectionsEquiv_symm_app]
  exact F.lift_diagonal x _ _ _ (by rw [← Category.assoc, F.d_ψ, Category.assoc])

/-- **Extension by interpolation.** Suppose that the interpolating diagrams of `f` have weakly
contractible choices and that marked diagrams extend over the parameters. Let `j : A₀ ⟶ A`
be a map over which there are compatible choices such that the resulting diagrams lift to `A`
over all the parameters. Then every diagram `v` on `A` admits a diagram on `B` whose restriction
to `A₀` is equivalent to that of `v`. After any postcomposition the latter agrees up to
equivalence with every strict extension. -/
theorem exists_extension (hF : F.HasExtensions) (hM : ∀ x, IsWeaklyContractible (F.M.obj x))
    {A₀ : SSet.{u}} (j : A₀ ⟶ A)
    (m : (Functor.const A₀.Elements).obj Δ[0] ⟶ (j ≫ f).mapElements ⋙ F.M)
    (p : ∀ y : A₀.Elements, F.S.obj (op ((j ≫ f).mapElements.obj y)) ⟶ A)
    (p_naturality : ∀ ⦃y z : A₀.Elements⦄ (g : y ⟶ z),
      F.S.map ((j ≫ f).mapElements.map g).op ≫ p y = p z)
    (p_mem : ∀ y, ∀ w ∈ F.W ((j ≫ f).mapElements.obj y),
      (Edge.mk' ((p y).app _ w)).IsEquivalence)
    (ι_p : ∀ y, F.X.obj _ ◁ m.app y ≫ F.φ ((j ≫ f).mapElements.obj y) =
      fst _ _ ≫ F.ι.app _ ≫ p y)
    (d_p : ∀ y, F.d _ ≫ p y = yonedaEquiv.symm y.val ≫ j)
    (Q : SSet.{u}) [Q.Quasicategory] (v : A ⟶ Q) :
    ∃ l : B ⟶ Q, Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv A₀ Q).symm (j ≫ f ≫ l)) ≅
        HomotopyCategory.mk ((ihomObj₀Equiv A₀ Q).symm (j ≫ v))) ∧
      ∀ (U : SSet.{u}) [U.Quasicategory] (t : Q ⟶ U) (g : B ⟶ U), v ≫ t = f ≫ g →
        Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv B U).symm (l ≫ t)) ≅
          HomotopyCategory.mk ((ihomObj₀Equiv B U).symm g)) := by
  let H := (j ≫ f).mapElements
  let Φ (Q : SSet.{u}) [Q.Quasicategory] (v : A ⟶ Q) :
    F.ext v ⟶ Functor.Elements.π B ⋙ diagramCore Q :=
      pullback.snd (F.partial' v) (F.res Q) ≫ F.diagonal Q
  obtain ⟨s, G, h₀, h₁⟩ := diagramCore.exists_gluing_path
    (F.isWeaklyContractible_ext hF hM v) (Φ Q v)
  refine ⟨diagramCore.sectionsEquiv B Q s, ?_, fun U _ t g e ↦ ?_⟩
  · -- the choices over `A₀` give a section of the space of extensions of `v`
    let c : (Functor.const A₀.Elements).obj Δ[0] ⟶ H ⋙ F.total Q :=
      markedDiagrams.classify (S := H.op ⋙ F.S) (W := fun y ↦ F.W (H.obj y))
        (hW := fun _ _ g ↦ F.map_mem (H.map g)) (fun y ↦ fst _ _ ≫ p y ≫ v)
        (fun y z g ↦ by
          refine (whiskerRight_fst_assoc _ _ _).trans ?_
          rw [whiskerLeft_fst_assoc]
          exact congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans (p_naturality g =≫ v)))
        (fun y w hw _ ↦ (p_mem y w hw).mk'_app v)
    have hc : (m ≫ Functor.whiskerLeft H (F.partial' v)) = c ≫ Functor.whiskerLeft H (F.res Q) := by
      refine NatTrans.ext (funext fun y ↦ markedDiagrams.hom_ext ?_)
      change (m.app y ≫ markedDiagrams.lift _ _) ≫ _ =
        (markedDiagrams.lift _ _ ≫ markedDiagrams.pre _ _ _) ≫ _
      rw [Category.assoc, Category.assoc, markedDiagrams.pre_ι, markedDiagrams.lift_ι,
        markedDiagrams.lift_ι_assoc, curry_pre_app, ← curry_natural_left]
      refine congrArg curry ?_
      refine Eq.trans ?_ (whiskerRight_fst_assoc _ _ _).symm
      rw [← Category.assoc, ι_p, Category.assoc, Category.assoc]
    have sq := (IsPullback.of_hasPullback (F.partial' v) (F.res Q)).map
      ((Functor.whiskeringLeft _ _ _).obj H)
    let r : (Functor.const A₀.Elements).obj Δ[0] ⟶ H ⋙ F.ext v := sq.lift m c hc
    have hr (y : A₀.Elements) :
        r.app y ≫ (pullback.snd (F.partial' v) (F.res Q)).app (H.obj y) = c.app y :=
      congrArg (fun a ↦ a.app y) (sq.lift_snd m c hc)
    have := diagramCore.nonempty_iso_comp_sectionsEquiv_of_refinement G h₁ (j ≫ f) (𝟙 Q)
      (fun _ ↦ inferInstanceAs (IsWeaklyContractible Δ[0])) r
      ((diagramCore.sectionsEquiv A₀ Q).symm (j ≫ v)) (fun y ↦ by
        rw [reassoc_of% h₀, diagramCore.mapTarget_id, diagramCore.sectionsEquiv_symm_app]
        refine (congrArg (r.app y ≫ ·) (Category.comp_id _)).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (hr y =≫ (F.diagonal Q).app (H.obj y))).trans ?_
        exact F.lift_diagonal (H.obj y) _ _ _ (by
          rw [whiskerRight_fst_assoc, reassoc_of% (d_p y)]))
    rwa [Equiv.apply_symm_apply, Category.comp_id, Category.assoc] at this
  · -- compare both diagrams with a gluing of the extensions of `v ≫ t`
    obtain ⟨s', G', h₀', h₁'⟩ := diagramCore.exists_gluing_path
      (F.isWeaklyContractible_ext hF hM (v ≫ t)) (Φ U (v ≫ t))
    let a : F.ext v ⟶ F.ext (v ≫ t) :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ markedDiagrams.postcomp t) (by
        rw [Category.assoc, ← markedDiagrams.restrict_postcomp, ← pullback.condition_assoc,
          F.partial_postcomp])
    let b : F.M ⟶ F.ext (v ≫ t) :=
      pullback.lift (𝟙 _) (F.strict g) (by rw [Category.id_comp, F.strict_res, e])
    have ha : a ≫ Φ U (v ≫ t) =
        Φ Q v ≫ Functor.whiskerLeft (Functor.Elements.π B) (diagramCore.mapTarget t) := by
      rw [Category.assoc, F.diagonal_mapTarget, pullback.lift_snd_assoc, Category.assoc]
    have hb : b ≫ Φ U (v ≫ t) = F.strict g ≫ F.diagonal U := pullback.lift_snd_assoc _ _ _ _
    have i₁ := diagramCore.nonempty_iso_sectionsEquiv_of_paths
      (F.isWeaklyContractible_ext hF hM v)
      (s := s ≫ Functor.whiskerLeft (Functor.Elements.π B) (diagramCore.mapTarget t)) (t := s')
      (G ≫ Functor.whiskerLeft (Functor.Elements.π B) (diagramCore.mapTarget t))
      (Functor.whiskerRight a (tensorRight Δ[1]) ≫ G')
      (fun x ↦ by
        refine ((Category.assoc _ _ _).symm.trans (h₀ x =≫ _)).trans ?_
        refine (congrArg (fun a ↦ a.app x) ha).symm.trans ?_
        exact (congrArg (a.app x ≫ ·) (h₀' x)).symm.trans (ι₀_comp_assoc (a.app x) _).symm)
      (fun x ↦ (Category.assoc _ _ _).symm.trans ((h₁ x =≫ _).trans (Category.assoc _ _ _)))
      (fun x ↦ (ι₁_comp_assoc (a.app x) _).trans ((congrArg (a.app x ≫ ·) (h₁' x)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ s'.app x) (stdSimplex.isTerminalObj₀.hom_ext _ _)))))
    have i₂ := diagramCore.nonempty_iso_sectionsEquiv_of_restriction hM
      (s := (diagramCore.sectionsEquiv B U).symm g) (t := s')
      (Functor.whiskerRight b (tensorRight Δ[1]) ≫ G')
      (fun x ↦ (ι₀_comp_assoc (b.app x) _).trans ((congrArg (b.app x ≫ ·) (h₀' x)).trans
        ((congrArg (fun a ↦ a.app x) hb).trans (F.strict_diagonal g x))))
      (fun x ↦ (ι₁_comp_assoc (b.app x) _).trans ((congrArg (b.app x ≫ ·) (h₁' x)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ s'.app x) (stdSimplex.isTerminalObj₀.hom_ext _ _)))))
    rw [diagramCore.sectionsEquiv_mapTarget] at i₁
    rw [Equiv.apply_symm_apply] at i₂
    exact ⟨i₁.some ≪≫ i₂.some.symm⟩

/-- **Gluing by interpolation.** In the situation of `exists_extension`, if restriction along
`j` induces equivalences of homotopy categories of diagrams, so does restriction along `f`. -/
theorem isEquivalence_hoFunctor_map_pre (hF : F.HasExtensions)
    (hM : ∀ x, IsWeaklyContractible (F.M.obj x))
    {A₀ : SSet.{u}} (j : A₀ ⟶ A)
    (m : (Functor.const A₀.Elements).obj Δ[0] ⟶ (j ≫ f).mapElements ⋙ F.M)
    (p : ∀ y : A₀.Elements, F.S.obj (op ((j ≫ f).mapElements.obj y)) ⟶ A)
    (p_naturality : ∀ ⦃y z : A₀.Elements⦄ (g : y ⟶ z),
      F.S.map ((j ≫ f).mapElements.map g).op ≫ p y = p z)
    (p_mem : ∀ y, ∀ w ∈ F.W ((j ≫ f).mapElements.obj y),
      (Edge.mk' ((p y).app _ w)).IsEquivalence)
    (ι_p : ∀ y, F.X.obj _ ◁ m.app y ≫ F.φ ((j ≫ f).mapElements.obj y) =
      fst _ _ ≫ F.ι.app _ ≫ p y)
    (d_p : ∀ y, F.d _ ≫ p y = yonedaEquiv.symm y.val ≫ j)
    (hj : ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (hoFunctor.map ((MonoidalClosed.pre j).app Q)).toFunctor.IsEquivalence)
    (Q : SSet.{u}) [Q.Quasicategory] :
    (hoFunctor.map ((MonoidalClosed.pre f).app Q)).toFunctor.IsEquivalence := by
  refine isEquivalence_hoFunctor_map_pre_of_exists_extension f (fun T _ v ↦ ?_) Q
  obtain ⟨l, ⟨i⟩, hl⟩ := F.exists_extension hF hM j m p p_naturality p_mem ι_p d_p T v
  have := hj T
  refine ⟨l, ⟨(hoFunctor.map ((MonoidalClosed.pre j).app T)).toFunctor.preimageIso ?_⟩, hl⟩
  exact eqToIso (congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm _ _)) ≪≫ i ≪≫
    (eqToIso (congrArg HomotopyCategory.mk (pre_app_app_ihomObj₀Equiv_symm _ _))).symm

end Interpolation

end SSet
