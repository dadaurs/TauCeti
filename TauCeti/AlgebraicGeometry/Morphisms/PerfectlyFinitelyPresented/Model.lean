/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyFinitelyPresented.Limit
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Cofiltered
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.Retract
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Absolute
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Scheme.NatCastLocus
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Graph

/-!
# Finitely presented models of perfectly finitely presented morphisms

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated schemes with `X` perfect. We show
that if `f` is locally perfectly finitely presented, then it is the perfection of a finitely
presented morphism `X₀ ⟶ Y` (Bhatt–Scholze 2017, Proposition 3.13): the models that exist locally on
`X` by definition can be replaced by a global one. The proof shows more generally that a global
model exists as soon as `f` commutes with cofiltered limits of perfect schemes, which also proves
that this property characterizes perfectly finitely presented morphisms.

The scheme `Y` need not be perfect. The morphism `f` factors through the closed subscheme of `Y` on
which `p` vanishes, which is of finite presentation over `Y`, so we may assume that `Y` is a scheme
over `𝔽_p`.

The argument is as follows. Write `X` and `Y` as limits of schemes `D i` and `E j` of finite
presentation over `ℤ` with affine transition maps. Then `X` is the limit over `j` of the fibre
products `X ×_{E j} Y`, and each of these is the limit over `i` of the schemes `D i ×_{E j} Y`,
which are of finite presentation over `Y`. The perfection commutes with these limits. Hence the
identity of `X`, as a morphism over `Y` from a limit of perfect schemes, factors through the
perfection of some `D i ×_{E j} Y`, of which `X` is therefore a retract; and a retract of the
perfection of a finitely presented scheme has a finitely presented model
(`AlgebraicGeometry.Scheme.exists_model_of_retract`).

## Main results

* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.exists_model_of_qcqs`,
  `AlgebraicGeometry.PerfectlyFinitelyPresented.exists_model`: the existence of a global model.
* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.of_forall_exists_π_app_comp_eq`: a morphism
  that commutes with cofiltered limits of perfect schemes is locally perfectly finitely presented.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Propositions 3.11 and 3.13.
* The Stacks Project, [Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA), absolute Noetherian
  approximation.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}}

variable (p) in
/-- The existence half of the statement that `f : X ⟶ Y` commutes with cofiltered limits of perfect
schemes: a morphism over `Y` from the limit of such a system to `X` factors through a member. -/
private def LimitSurjective (f : X ⟶ Y) : Prop :=
  ∀ ⦃I : Type u⦄ [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] [∀ i, Scheme.IsPerfect (D.obj i) p]
    (c : Cone D) (_ : IsLimit c) (t : D ⟶ (Functor.const I).obj Y) (a : c.pt ⟶ X),
    (∀ i, a ≫ f = c.π.app i ≫ t.app i) →
      ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i

/-- The existence for the perfections of a system of schemes over `𝔽_p` which need not be perfect: a
morphism over `Y` from the perfection of the limit to `X` factors through the perfection of a
member. -/
private theorem LimitSurjective.exists_perfection_comp_eq {f : X ⟶ Y} (hf : LimitSurjective p f)
    {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] (hD : ∀ i, (p : Γ(D.obj i, ⊤)) = 0)
    (c : Cone D) (hc : IsLimit c) (hcp : (p : Γ(c.pt, ⊤)) = 0) (t : D ⟶ (Functor.const I).obj Y)
    (a : c.pt.perfection p hcp ⟶ X)
    (ha : ∀ i, a ≫ f = c.pt.fromPerfection p hcp ≫ c.π.app i ≫ t.app i) :
    ∃ (i : I) (g : (D.obj i).perfection p (hD i) ⟶ X),
      (c.π.app i).perfection p hcp (hD i) ≫ g = a ∧
        g ≫ f = (D.obj i).fromPerfection p (hD i) ≫ t.app i := by
  let P := Scheme.isQCQSCharP.{u} p
  have hP (i : I) : P (D.obj i) := Scheme.isQCQSCharP_iff.2 ⟨inferInstance, inferInstance, hD i⟩
  let D' : I ⥤ QCQSCharPScheme.{u} p := P.lift D hP
  have (i j : I) (f : i ⟶ j) : IsAffineHom (D'.map f).hom := inferInstanceAs (IsAffineHom (D.map f))
  have hcP : P c.pt := Scheme.isQCQSCharP_of_isLimit hc (IsCofiltered.nonempty (C := I)).some (hP _)
  let c' : Cone D' :=
    { pt := ⟨c.pt, hcP⟩
      π := { app i := P.homMk (c.π.app i)
             naturality i j f := by ext1; exact c.π.naturality f } }
  have hc' : IsLimit c' := isLimitOfReflects P.ι hc
  let D'' := D' ⋙ QCQSCharPScheme.perfection p
  have (i : I) : Scheme.IsPerfect (D''.obj i) p :=
    inferInstanceAs (Scheme.IsPerfect ((D.obj i).perfection p (hD i)) p)
  exact hf D'' ((QCQSCharPScheme.perfection p).mapCone c')
    (isLimitOfPreserves (QCQSCharPScheme.perfection p) hc')
    { app i := (D.obj i).fromPerfection p (hD i) ≫ t.app i
      naturality i j f := by
        refine (Scheme.Hom.perfection_fromPerfection_assoc (D.map f) p _ _ _).trans ?_
        rw [t.naturality]
        exact (Category.assoc _ _ _).symm }
    a fun i ↦ (ha i).trans
      (Scheme.Hom.perfection_fromPerfection_assoc (c.π.app i) p _ _ _).symm

/-- Let `c` be the limit of a system `E` and `f : X ⟶ c.pt`. Then `X` is the limit of the schemes
`X ×_{E j} c.pt`, so if `f` commutes with limits of perfect schemes, `X` is a retract over `c.pt` of
the perfection of one of them. -/
private theorem LimitSurjective.exists_graph_retraction [CompactSpace X]
    [QuasiSeparatedSpace X] {J : Type u} [Category.{u} J] [IsCofiltered J] {E : J ⥤ Scheme.{u}}
    [∀ {i j} (f : i ⟶ j), IsAffineHom (E.map f)] {c : Cone E} (hc : IsLimit c) {f : X ⟶ c.pt}
    (hf : LimitSurjective p f) (hX : (p : Γ(X, ⊤)) = 0) :
    ∃ (j : J) (hj : (p : Γ(pullback (f ≫ c.π.app j) (c.π.app j), ⊤)) = 0)
      (r : (pullback (f ≫ c.π.app j) (c.π.app j)).perfection p hj ⟶ X),
      (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ c.π.app j) (c.π.app j)).perfection p
        hX hj ≫ r = X.fromPerfection p hX ∧
      r ≫ f = Scheme.fromPerfection _ p hj ≫ pullback.snd _ _ := by
  have (j : J) : IsAffineHom (c.π.app j) := isAffineHom_π_app _ _ hc j
  have := IsCofiltered.isConnected J
  let G := c.graphDiagram f
  have hG {i j : J} (h : i ⟶ j) : IsAffineHom (G.map h) :=
    have : IsAffineHom (𝟙 c.pt) := (inferInstance : ∀ Z : Scheme.{u}, IsAffineHom (𝟙 Z)) _
    isAffineHom_of_isPullback (IsPullback.of_hasPullback (f ≫ c.π.app i) (c.π.app i))
      (IsPullback.of_hasPullback (f ≫ c.π.app j) (c.π.app j))
      (u := 𝟙 X) (v := 𝟙 c.pt) (w := E.map h) (by simp [G]) (by simp [G]) (by simp) (by simp)
  have (j : J) : CompactSpace (G.obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (f ≫ c.π.app j) (c.π.app j))
  have (j : J) : QuasiSeparatedSpace (G.obj j) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (f ≫ c.π.app j) (c.π.app j))
  have hGp (j : J) : (p : Γ(G.obj j, ⊤)) = 0 :=
    Scheme.natCast_eq_zero_of_hom (pullback.fst (f ≫ c.π.app j) (c.π.app j)) hX
  obtain ⟨j, r, hr, hr'⟩ := hf.exists_perfection_comp_eq G hGp (c.graphCone f)
    (c.isLimitGraphCone f hc) hX { app j := pullback.snd _ _ } (X.fromPerfection p hX) (by simp)
  exact ⟨j, hGp j, r, hr, hr'⟩

/-- Let `ρ : Y ⟶ S` be a morphism to a scheme of finite presentation over `ℤ` such that `X` is a
retract over `Y` of the perfection of `X ×_S Y`, and write `X` as a limit of schemes `D i` of finite
presentation over `ℤ`. Then `X ×_S Y` is the limit of the schemes `D i ×_S Y`, which are of finite
presentation over `Y`, so that `X` is a retract of the perfection of one of these and has a model.
-/
private theorem LimitSurjective.exists_model_of_pullback [X.IsPerfect p]
    (hY : (p : Γ(Y, ⊤)) = 0) {f : X ⟶ Y} (hf : LimitSurjective p f) {S : Scheme.{u}}
    [LocallyOfFinitePresentation (terminal.from S)] {ρ : Y ⟶ S} [QuasiCompact ρ] [QuasiSeparated ρ]
    (hX : (p : Γ(X, ⊤)) = 0) (hj : (p : Γ(pullback (f ≫ ρ) ρ, ⊤)) = 0)
    {r : (pullback (f ≫ ρ) ρ).perfection p hj ⟶ X}
    (hr : (pullback.lift (𝟙 X) f (by simp) : X ⟶ pullback (f ≫ ρ) ρ).perfection p hX hj ≫ r =
      X.fromPerfection p hX)
    (hrf : r ≫ f = Scheme.fromPerfection _ p hj ≫ pullback.snd _ _)
    {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ i, LocallyOfFinitePresentation (terminal.from (D.obj i))]
    {π : (Functor.const I).obj X ⟶ D} (hπ : IsLimit (Cone.mk X π)) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀),
      LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = f := by
  -- The morphism `X ⟶ S` factors through a member `D i`.
  obtain ⟨i, v, hv, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D
    { app i := terminal.from _ } (terminal.from S) _ hπ (f ≫ ρ)
    (NatTrans.ext (funext fun i ↦ terminal.hom_ext _ _))
  dsimp only at hv
  have hlfp {A B : Scheme.{u}} (g : A ⟶ B) [LocallyOfFinitePresentation (terminal.from A)]
      [LocallyOfFinitePresentation (terminal.from B)] : LocallyOfFinitePresentation g :=
    have : LocallyOfFinitePresentation (g ≫ terminal.from B) := by rwa [terminal.comp_from]
    locallyOfFinitePresentation_of_comp g (terminal.from B)
  have := hlfp v
  -- `T k` is the fibre product of `D k` and `Y` over `S`, for `k` over `i`.
  let q : pullback v ρ ⟶ D.obj i := pullback.fst v ρ
  let T := D.pullbackOver q
  let c : Cone D := ⟨X, π⟩
  let g (k : Over i) : T.obj k ⟶ Y := pullback.snd (D.map k.hom) q ≫ pullback.snd v ρ
  have (k : Over i) : LocallyOfFinitePresentation (D.map k.hom) := hlfp _
  let m : (c.pullbackOver q).pt ⟶ pullback (f ≫ ρ) ρ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [← hv, pullback.condition_assoc, Category.assoc]
      exact _ ≫= pullback.condition)
  let n : X ⟶ (c.pullbackOver q).pt :=
    pullback.lift (𝟙 X) (pullback.lift (π.app i) f hv) (by simp [q, c])
  have hnm : n ≫ m = pullback.lift (𝟙 X) f (by simp) := by
    apply pullback.hom_ext <;> simp [n, m]
  have hTp (k : Over i) : (p : Γ(T.obj k, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom (g k) hY
  have hcp : (p : Γ((c.pullbackOver q).pt, ⊤)) = 0 := Scheme.natCast_eq_zero_of_hom m hj
  have hT := hf.exists_perfection_comp_eq T hTp (c.pullbackOver q) (hπ.pullbackOver q) hcp
    { app k := g k
      naturality k l h := by simp [T, g] } (m.perfection p hcp hj ≫ r) fun k ↦ by
      rw [Category.assoc, hrf, Scheme.Hom.perfection_fromPerfection_assoc]
      simp [m, g]
  obtain ⟨k, r', hr', hr'f⟩ := hT
  refine Scheme.exists_model_of_retract f (g k) (hTp k) (inv (X.fromPerfection p hX) ≫
    n.perfection p hX hcp ≫ ((c.pullbackOver q).π.app k).perfection p hcp (hTp k)) r' ?_ hr'f
  rw [Category.assoc, Category.assoc, hr', ← reassoc_of% n.perfection_comp m p hX hj]
  simp only [hnm, hr, IsIso.inv_hom_id]

/-- The existence of a model of a morphism that commutes with limits of perfect schemes, in the case
that `p` vanishes on the target. Write `X` and `Y` as limits of schemes of finite presentation over
`ℤ` and apply the previous two steps. -/
private theorem LimitSurjective.exists_model_of_natCast_eq_zero [X.IsPerfect p]
    (hY : (p : Γ(Y, ⊤)) = 0) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] {f : X ⟶ Y} (hf : LimitSurjective p f) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀),
      LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = f := by
  have hX : (p : Γ(X, ⊤)) = 0 := Scheme.IsPerfect.natCast_eq_zero
  obtain ⟨J, _, _, E, ρ, ⟨hρ⟩, _, hE⟩ := Y.exists_isLimit_noetherian
  obtain ⟨I, _, _, D, π, ⟨hπ⟩, _, hD⟩ := X.exists_isLimit_noetherian
  have (j : J) : IsNoetherian (E.obj j) := (hE j).1
  have (i : I) : IsNoetherian (D.obj i) := (hD i).1
  have (j : J) : LocallyOfFinitePresentation (terminal.from (E.obj j)) := (hE j).2
  have (i : I) : LocallyOfFinitePresentation (terminal.from (D.obj i)) := (hD i).2
  obtain ⟨j, hj, r₁, hr₁, hr₁'⟩ := hf.exists_graph_retraction hρ hX
  dsimp only at hj r₁ hr₁ hr₁'
  have : IsAffineHom (ρ.app j) := isAffineHom_π_app _ _ hρ j
  exact hf.exists_model_of_pullback hY hX hj hr₁ hr₁' hπ

/-- **A morphism that commutes with limits of perfect schemes has a model.** The property passes to
the morphism from `X` to the closed subscheme of `Y` on which `p` vanishes, for which the previous
statement gives a model. -/
private theorem LimitSurjective.exists_model [X.IsPerfect p] [CompactSpace X]
    [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] {f : X ⟶ Y}
    (hf : LimitSurjective p f) :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀), (p : Γ(X₀, ⊤)) = 0 ∧
      LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = f := by
  obtain ⟨Y', i, _, _, hY', hi⟩ := Y.exists_isClosedImmersion_natCast_eq_zero p
  obtain ⟨f', rfl⟩ := hi f Scheme.IsPerfect.natCast_eq_zero
  have : CompactSpace Y' := QuasiCompact.compactSpace_of_compactSpace i
  have : QuasiSeparatedSpace Y' := quasiSeparatedSpace_of_quasiSeparated i
  have hf' : LimitSurjective p f' := fun I _ _ D _ _ _ _ c hc t a ha ↦ by
    obtain ⟨j, g, h₁, h₂⟩ := hf D c hc (t ≫ (Functor.const I).map i) a
      fun j ↦ by simp [reassoc_of% ha j]
    exact ⟨j, g, h₁, (cancel_mono i).1 (by simpa using h₂)⟩
  obtain ⟨X₀, f₀, π, _, _, rfl⟩ := hf'.exists_model_of_natCast_eq_zero hY'
  exact ⟨X₀, f₀ ≫ i, π, Scheme.natCast_eq_zero_of_hom f₀ hY', inferInstance, inferInstance,
    (Category.assoc _ _ _).symm⟩

/-- The result of the previous file in the form used here. -/
private theorem LocallyPerfectlyFinitelyPresented.limitSurjective (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Y) [LocallyPerfectlyFinitelyPresented p f] :
    LimitSurjective p f :=
  fun _ _ _ _ _ _ _ _ _ hc t _ ha ↦ exists_π_app_comp_eq hc t ha hX

/-- **A locally perfectly finitely presented morphism from a perfect scheme, with source and target
quasi-compact and quasi-separated, is given by the perfection of a finitely presented morphism.**
There are a morphism `f₀ : X₀ ⟶ Y` of finite presentation with `X₀` over `𝔽_p` and a universal
homeomorphism `X ⟶ X₀` over `Y`, which identifies `X` with the perfection of `X₀`. The target `Y`
need not be perfect. Bhatt–Scholze 2017, Proposition 3.13. -/
theorem LocallyPerfectlyFinitelyPresented.exists_model_of_qcqs [X.IsPerfect p]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] (f : X ⟶ Y)
    [LocallyPerfectlyFinitelyPresented p f] :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀), (p : Γ(X₀, ⊤)) = 0 ∧
      LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsUniversalHomeomorphism π ∧ π ≫ f₀ = f := by
  obtain ⟨X₀, f₀, π, hX₀, h₁, h₂, h⟩ :=
    (limitSurjective (p := p) Scheme.IsPerfect.natCast_eq_zero f).exists_model
  have : CompactSpace X₀ := π.surjective.compactSpace π.continuous
  have : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_surjective π
  exact ⟨X₀, f₀, π, hX₀, h₁, inferInstance, inferInstance, h₂, h⟩

/-- **A perfectly finitely presented morphism from a perfect scheme to a quasi-compact
quasi-separated scheme is given by the perfection of a finitely presented morphism.** There are a
morphism `f₀ : X₀ ⟶ Y` of finite presentation with `X₀` over `𝔽_p`, a *model* of `f`, and a
universal homeomorphism `X ⟶ X₀` over `Y`, which identifies `X` with the perfection of `X₀`.
Bhatt–Scholze 2017, Proposition 3.13. -/
theorem PerfectlyFinitelyPresented.exists_model [X.IsPerfect p] [CompactSpace Y]
    [QuasiSeparatedSpace Y] (f : X ⟶ Y) [PerfectlyFinitelyPresented p f] :
    ∃ (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y) (π : X ⟶ X₀), (p : Γ(X₀, ⊤)) = 0 ∧
      LocallyOfFinitePresentation f₀ ∧ QuasiCompact f₀ ∧ QuasiSeparated f₀ ∧
        IsUniversalHomeomorphism π ∧ π ≫ f₀ = f :=
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  LocallyPerfectlyFinitelyPresented.exists_model_of_qcqs f

/-- **A morphism that commutes with cofiltered limits of perfect schemes is locally perfectly
finitely presented.** Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated schemes with
`X` perfect, such that every morphism over `Y` to `X` from the limit of a cofiltered system of
perfect quasi-compact quasi-separated schemes with affine transition maps factors through a member.
Then `f` is locally perfectly finitely presented. Uniqueness of the factorization is not assumed.
Bhatt–Scholze 2017, Proposition 3.11, (iii) implies (i). -/
theorem LocallyPerfectlyFinitelyPresented.of_forall_exists_π_app_comp_eq [X.IsPerfect p]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Y] {f : X ⟶ Y}
    (h : ∀ ⦃I : Type u⦄ [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
      [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
      [∀ i, QuasiSeparatedSpace (D.obj i)] [∀ i, Scheme.IsPerfect (D.obj i) p]
      (c : Cone D) (_ : IsLimit c) (t : D ⟶ (Functor.const I).obj Y) (a : c.pt ⟶ X),
      (∀ i, a ≫ f = c.π.app i ≫ t.app i) →
        ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i) :
    LocallyPerfectlyFinitelyPresented p f := by
  obtain ⟨X₀, f₀, π, -, _, _, rfl⟩ := LimitSurjective.exists_model h
  exact of_model Scheme.IsPerfect.natCast_eq_zero π f₀

end AlgebraicGeometry
