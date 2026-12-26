/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfect.PointModule.DescentDatum

import TauCeti.AlgebraicGeometry.Descent.Perfection.VStack.Gluing
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.ModulesPullHom
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Gluing
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.PullHom
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Pullback
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.VectorBundle
import TauCeti.AlgebraicGeometry.Morphisms.VSurjective.Pi

/-!
# Descent of vector bundles along v-locally surjective maps of functors

Let `η : F ⟶ G` be a map of functors from perfect rings in which `p = 0` to types, such that every
point of `G` lifts to `F` on a finite family of perfect rings which is jointly a v-cover
(`TauCeti.IsVLocallySurjective`). Then a vector bundle `M` on `F` with a descent datum relative to
`η`, that is, with compatible identifications of its values at points with the same image in `G`,
comes from a vector bundle on `G` (`TauCeti.IsVLocallySurjective.exists_pullback_iso`). In this way
vector bundles on functors such as the Witt vector affine Grassmannian are constructed from vector
bundles on functors which parametrize additional data, for example filtrations.

By `TauCeti.PointModule.DescentDatum.exists_pullback_iso_of_localDescent` the descent problem can be
solved over each point `x ∈ G(A)` separately. Let `A ⟶ R k` be a finite v-covering family and let
`y k ∈ F(R k)` be points over the images of `x`. The pullbacks of `M` along the points `y k` are
given by vector bundles on the perfect schemes `Spec (R k)`, and the descent datum gives gluing
morphisms between them, on every perfect scheme over `Spec A` which maps to two of the schemes
`Spec (R k)`. By the v-descent of vector bundles on perfect schemes they come from a vector bundle
on `Spec A`.

## Main declarations

* `TauCeti.IsVLocallySurjective`: maps of functors which are surjective locally for the v-topology.
* `TauCeti.IsVLocallySurjective.exists_pullback_iso`: descent of vector bundles along such maps.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (v-descent for vector bundles on perfect schemes) and Section 8.
-/

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Descent

universe u

public section

namespace TauCeti

/-- A map of functors `η : F ⟶ G` is *v-locally surjective*, if every point `x ∈ G(A)` lifts to `F`
locally for the v-topology: there is a finite family of maps `f k : A ⟶ B k` of perfect rings, which
is jointly a v-cover, such that the image of `x` in each `G(B k)` is the image of a point of
`F(B k)`. -/
def IsVLocallySurjective {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} (η : F ⟶ G) : Prop :=
  ∀ (A : PerfAlg.{u} p) (x : G.obj A), ∃ (κ : Type) (_ : Finite κ) (B : κ → PerfAlg.{u} p)
    (f : ∀ k, A ⟶ B k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
      ∀ k, ∃ y : F.obj (B k), η.app (B k) y = G.map (f k) x

/-- Unfolds `TauCeti.IsVLocallySurjective`. -/
theorem isVLocallySurjective_iff {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} :
    IsVLocallySurjective η ↔
      ∀ (A : PerfAlg.{u} p) (x : G.obj A), ∃ (κ : Type) (_ : Finite κ) (B : κ → PerfAlg.{u} p)
        (f : ∀ k, A ⟶ B k), (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover ∧
          ∀ k, ∃ y : F.obj (B k), η.app (B k) y = G.map (f k) x :=
  Iff.rfl

end TauCeti

end

namespace TauCeti.PointModule

/-! ### Gluing vector bundles through their values at points -/

/-- Identifications of the values of vector bundles `E k` on the members of a family of schemes
`f k : X k ⟶ S`, at points `α : Spec A ⟶ X k` and `β : Spec A ⟶ X l` which agree in `S`. They
commute with the transition maps and satisfy the cocycle condition. -/
private structure GluingData {p : ℕ} {κ : Type*} {S : Scheme.{u}} {X : κ → Scheme.{u}}
    (f : ∀ k, X k ⟶ S) (E : ∀ k, FiniteLocallyFreeSheaf (X k)) where
  /-- The map from the value of `E k` at `α` to the value of `E l` at `β`. -/
  hom {k l : κ} {A : PerfAlg.{u} p} (α : Spec A.obj ⟶ X k) (β : Spec A.obj ⟶ X l)
    (h : α ≫ f k = β ≫ f l) :
    ((pointModuleFunctor p _).obj (E k).obj).value α →ₗ[A.obj]
      ((pointModuleFunctor p _).obj (E l).obj).value β
  /-- The maps commute with the transition maps. -/
  hom_restrict {k l : κ} {A B : PerfAlg.{u} p} (c : A ⟶ B) {α : Spec A.obj ⟶ X k}
    {β : Spec A.obj ⟶ X l} (h : α ≫ f k = β ≫ f l) {α' : Spec B.obj ⟶ X k} {β' : Spec B.obj ⟶ X l}
    (h' : α' ≫ f k = β' ≫ f l) (hα : Spec.map c.hom ≫ α = α') (hβ : Spec.map c.hom ≫ β = β')
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) :
    hom α' β' h' (((pointModuleFunctor p _).obj (E k).obj).restrict c hα m) =
      ((pointModuleFunctor p _).obj (E l).obj).restrict c hβ (hom α β h m)
  /-- The map from a value to itself is the identity. -/
  hom_self {k : κ} {A : PerfAlg.{u} p} (α : Spec A.obj ⟶ X k)
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) : hom α α rfl m = m
  /-- The cocycle condition. -/
  hom_hom {k l j : κ} {A : PerfAlg.{u} p} (α : Spec A.obj ⟶ X k) (β : Spec A.obj ⟶ X l)
    (γ : Spec A.obj ⟶ X j) (h : α ≫ f k = β ≫ f l) (h' : β ≫ f l = γ ≫ f j)
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) :
    hom β γ h' (hom α β h m) = hom α γ (h.trans h') m

/-- The transition map along the identity between the values at equal points `x` and `y` is the
identification `x^* N = y^* N`. -/
private theorem restrict_id_pointModuleValue {p : ℕ} {T : Scheme.{u}} (N : T.Modules)
    {A : PerfAlg.{u} p} {x y : Spec A.obj ⟶ T} (h : x = y)
    (h' : Spec.map (𝟙 A : A ⟶ A).hom ≫ x = y) (s : Γ((Scheme.Modules.pullback x).obj N, ⊤)) :
    ((pointModuleFunctor p T).obj N).restrict (𝟙 A) h' (N.pointModuleValue x s) =
      N.pointModuleValue y (((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤ s) := by
  subst h
  exact restrict_id _ _ _ _

namespace GluingData

variable {p : ℕ} [Fact p.Prime] {κ : Type*} {S : Scheme.{u}} {X : κ → Scheme.{u}}
  {f : ∀ k, X k ⟶ S} {E : ∀ k, FiniteLocallyFreeSheaf (X k)} {T T' : Scheme.{u}} [T.IsPerfect p]
  [T'.IsPerfect p] {A : PerfAlg.{u} p}

/-- On a perfect scheme `T`, identifications of values give a morphism `a^* E k ⟶ b^* E l`. -/
private theorem exists_sheafHom (t : GluingData (p := p) f E) {k l : κ} (a : T ⟶ X k) (b : T ⟶ X l)
    (h : a ≫ f k = b ≫ f l) :
    ∃ φ : (Scheme.Modules.pullback a).obj (E k).obj ⟶ (Scheme.Modules.pullback b).obj (E l).obj,
      ∀ (A : PerfAlg.{u} p) (z : Spec A.obj ⟶ T) (h' : (z ≫ a) ≫ f k = (z ≫ b) ≫ f l)
        (s : Γ((Scheme.Modules.pullback (z ≫ a)).obj (E k).obj, ⊤)),
        (E l).obj.pointModuleValue (z ≫ b) ((modulesPullHom φ z (z ≫ a) (z ≫ b) rfl rfl).app ⊤ s) =
          t.hom (z ≫ a) (z ≫ b) h' ((E k).obj.pointModuleValue (z ≫ a) s) := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_modulesPullHom_app_eq (p := p)
    (fun _ z ↦ t.hom (z ≫ a) (z ≫ b) (by rw [Category.assoc, h, Category.assoc]))
    fun _ _ c _ _ h₁ h₂ _ m ↦ t.hom_restrict c _ _ h₁ h₂ m
  exact ⟨φ, fun A z _ s ↦ hφ A z s⟩

/-- The morphism `a^* E k ⟶ b^* E l` on a perfect scheme `T` given by identifications of values. -/
private noncomputable def sheafHom (t : GluingData (p := p) f E) {k l : κ} (a : T ⟶ X k)
    (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) :
    (Scheme.Modules.pullback a).obj (E k).obj ⟶ (Scheme.Modules.pullback b).obj (E l).obj :=
  (t.exists_sheafHom a b h).choose

/-- The restriction of `sheafHom a b` to a point `z : Spec A ⟶ T` is given by the identification of
the values at `z ≫ a` and at `z ≫ b`. -/
private theorem pointModuleValue_modulesPullHom_sheafHom (t : GluingData (p := p) f E) {k l : κ}
    (a : T ⟶ X k) (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) (z : Spec A.obj ⟶ T)
    {α : Spec A.obj ⟶ X k} {β : Spec A.obj ⟶ X l} (hα : z ≫ a = α) (hβ : z ≫ b = β)
    (h' : α ≫ f k = β ≫ f l) (s : Γ((Scheme.Modules.pullback α).obj (E k).obj, ⊤)) :
    (E l).obj.pointModuleValue β ((modulesPullHom (t.sheafHom a b h) z α β hα hβ).app ⊤ s) =
      t.hom α β h' ((E k).obj.pointModuleValue α s) := by
  subst hα hβ
  exact (t.exists_sheafHom a b h).choose_spec A z h' s

/-- The morphisms `sheafHom` are compatible with pullback. -/
private theorem modulesPullHom_sheafHom (t : GluingData (p := p) f E) {k l : κ} (a : T ⟶ X k)
    (b : T ⟶ X l) (h : a ≫ f k = b ≫ f l) (g : T' ⟶ T) (a' : T' ⟶ X k) (b' : T' ⟶ X l)
    (ha : g ≫ a = a') (hb : g ≫ b = b') (h' : a' ≫ f k = b' ≫ f l) :
    modulesPullHom (t.sheafHom a b h) g a' b' ha hb = t.sheafHom a' b' h' := by
  refine hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
    ((E l).obj.pointModuleValue (p := p) (A := A) (z ≫ b')).injective ?_
  have hz : (z ≫ a') ≫ f k = (z ≫ b') ≫ f l := by rw [Category.assoc, h', Category.assoc]
  rw [t.pointModuleValue_modulesPullHom_sheafHom a' b' h' z rfl rfl hz,
    modulesPullHom_modulesPullHom, t.pointModuleValue_modulesPullHom_sheafHom a b h (z ≫ g) _ _ hz]

/-- The morphism `sheafHom a a` is the identity. -/
private theorem sheafHom_self (t : GluingData (p := p) f E) {k : κ} (a : T ⟶ X k) :
    t.sheafHom a a rfl = 𝟙 _ := by
  refine hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
    ((E k).obj.pointModuleValue (p := p) (A := A) (z ≫ a)).injective ?_
  rw [t.pointModuleValue_modulesPullHom_sheafHom a a rfl z rfl rfl rfl, t.hom_self,
    modulesPullHom_id_self, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]

/-- The morphisms `sheafHom` satisfy the cocycle condition. -/
private theorem sheafHom_comp (t : GluingData (p := p) f E) {k l j : κ} (a : T ⟶ X k) (b : T ⟶ X l)
    (c : T ⟶ X j) (h : a ≫ f k = b ≫ f l) (h' : b ≫ f l = c ≫ f j) :
    t.sheafHom a b h ≫ t.sheafHom b c h' = t.sheafHom a c (h.trans h') := by
  refine hom_ext_of_modulesPullHom_app (p := p) fun A z s ↦
    ((E j).obj.pointModuleValue (p := p) (A := A) (z ≫ c)).injective ?_
  have h₁ : (z ≫ a) ≫ f k = (z ≫ b) ≫ f l := by rw [Category.assoc, h, Category.assoc]
  have h₂ : (z ≫ b) ≫ f l = (z ≫ c) ≫ f j := by rw [Category.assoc, h', Category.assoc]
  rw [t.pointModuleValue_modulesPullHom_sheafHom a c _ z rfl rfl (h₁.trans h₂),
    ← t.hom_hom _ _ _ h₁ h₂, ← t.pointModuleValue_modulesPullHom_sheafHom a b h z rfl rfl h₁,
    ← t.pointModuleValue_modulesPullHom_sheafHom b c h' z rfl rfl h₂,
    modulesPullHom_comp _ _ z rfl rfl rfl, Scheme.Modules.Hom.comp_app,
    CategoryTheory.comp_apply]

/-- The identifications of values are given by the morphisms `sheafHom` on global sections. -/
private theorem hom_pointModuleValue (t : GluingData (p := p) f E) {k l : κ} (α : Spec A.obj ⟶ X k)
    (β : Spec A.obj ⟶ X l) (h : α ≫ f k = β ≫ f l)
    (s : Γ((Scheme.Modules.pullback α).obj (E k).obj, ⊤)) :
    t.hom α β h ((E k).obj.pointModuleValue α s) =
      (E l).obj.pointModuleValue β ((t.sheafHom α β h).app ⊤ s) := by
  rw [← t.pointModuleValue_modulesPullHom_sheafHom α β h (𝟙 _) (Category.id_comp _)
    (Category.id_comp _) h, modulesPullHom_id]

/-- **Gluing of vector bundles through their values.** Let `f k : X k ⟶ S` be a finite v-surjective
family of perfect quasi-compact quasi-separated schemes. Vector bundles `E k` on the schemes `X k`,
with identifications of their values at the points over the same point of `S`, come from a vector
bundle `N` on `S`. If the `E k` have rank `r`, then so has `N`. -/
private theorem exists_pullback_iso [Finite κ] [QuasiSeparatedSpace S] [S.IsPerfect p]
    [∀ k, CompactSpace (X k)] [∀ k, QuasiSeparatedSpace (X k)] [∀ k, (X k).IsPerfect p]
    (t : GluingData (p := p) f E) (hf : IsVSurjective f) {r : ℕ}
    (hE : ∀ k z, (E k).rank z = r) :
    ∃ (N : FiniteLocallyFreeSheaf S) (_ : ∀ z, N.rank z = r)
      (θ : ∀ k, (PointModule.pullback (perfectPointsMap p (f k))).obj
        ((pointModuleFunctor p _).obj N.obj) ≅ (pointModuleFunctor p _).obj (E k).obj),
      ∀ (k l : κ) (A : PerfAlg.{u} p) (α : Spec A.obj ⟶ X k) (β : Spec A.obj ⟶ X l)
        (h : α ≫ f k = β ≫ f l) (h' : Spec.map (𝟙 A : A ⟶ A).hom ≫ α ≫ f k = β ≫ f l)
        (m : ((pointModuleFunctor p _).obj N.obj).value (α ≫ f k)),
        appAt (θ l).hom β (((pointModuleFunctor p _).obj N.obj).restrict (𝟙 A) h' m) =
          t.hom α β h (appAt (θ k).hom α m) := by
  obtain ⟨N, χ, hχ⟩ := hf.exists_finiteLocallyFreeSheaf_pullback_iso (p := p) (E := E)
    (fun _ _ _ _ _ _ a b h ↦ t.sheafHom a b h)
    (fun _ _ _ _ _ _ _ _ _ _ a b h g a' b' ha hb h' ↦
      t.modulesPullHom_sheafHom a b h g a' b' ha hb h')
    (fun _ _ _ _ _ a ↦ t.sheafHom_self a) fun _ _ _ _ _ _ _ a b c h h' ↦ t.sheafHom_comp a b c h h'
  let θ (k : κ) := (pointModuleFunctorPullbackIso p (f k)).app N.obj ≪≫
    (pointModuleFunctor p _).mapIso (χ k)
  have hθ {A : PerfAlg.{u} p} (k : κ) (α : Spec A.obj ⟶ X k)
      (s : Γ((Scheme.Modules.pullback (α ≫ f k)).obj N.obj, ⊤)) :
      appAt (θ k).hom α (N.obj.pointModuleValue (α ≫ f k) s) =
        (E k).obj.pointModuleValue α (((Scheme.Modules.pullbackComp α (f k)).inv.app N.obj ≫
          (Scheme.Modules.pullback α).map (χ k).hom).app ⊤ s) :=
    (congrArg _ ((f k).appAt_pointModuleFunctorPullbackIso_hom N.obj α s)).trans
      ((χ k).hom.appAt_pointModuleFunctor_map α _)
  refine ⟨N, fun z ↦ ?_, θ, fun k l A α β h h' m ↦ ?_⟩
  · obtain ⟨k, y, rfl⟩ := hf.exists_mem_range z
    rw [← N.rank_mk_pullback_obj_apply (f k)
      (Scheme.Modules.isFiniteLocallyFree_pullback (f k) N.property) y, ← hE k y]
    exact congr($(FiniteLocallyFreeSheaf.rank_eq_of_iso (E := ⟨_, _⟩) (χ k)) y)
  · obtain ⟨s, rfl⟩ := (N.obj.pointModuleValue (α ≫ f k)).surjective m
    have key : ((Scheme.Modules.pullbackComp α (f k)).inv.app N.obj ≫
        (Scheme.Modules.pullback α).map (χ k).hom) ≫ t.sheafHom α β h =
          (Scheme.Modules.pullbackCongr h).hom.app N.obj ≫
            (Scheme.Modules.pullbackComp β (f l)).inv.app N.obj ≫
              (Scheme.Modules.pullback β).map (χ l).hom := by
      rw [Category.assoc, hχ (Spec A.obj) k l α β h,
        Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
      simp
    rw [restrict_id_pointModuleValue _ h h']
    refine (hθ l β _).trans (Eq.trans ?_ (congrArg _ (hθ k α s)).symm)
    exact congr((E l).obj.pointModuleValue β (($key).app ⊤ s)).symm.trans
      (t.hom_pointModuleValue α β h _).symm

end GluingData

/-! ### Points of `F` as maps from spectra -/

section Local

variable {p : ℕ} {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} {M : PointModule F}
  {A B C : PerfAlg.{u} p}

/-- The map from the functor of points of `Spec B` to `F` given by a point `y ∈ F(B)`: it sends the
point given by `b : B ⟶ C` to `F(b) y`. -/
private noncomputable def pointMap (y : F.obj B) : perfectPoints p (Spec B.obj) ⟶ F where
  app C := ↾fun z : Spec C.obj ⟶ Spec B.obj ↦ F.map (ObjectProperty.homMk (Spec.preimage z)) y
  naturality C C' c := by
    ext z
    have h : ObjectProperty.homMk (Spec.preimage (Spec.map c.hom ≫ z)) =
        (ObjectProperty.homMk (Spec.preimage z) : B ⟶ C) ≫ c :=
      ObjectProperty.hom_ext _ (Spec.map_injective (by simp))
    exact (congrArg (fun a ↦ F.map a y) h).trans (by simp)

/-- The definition of `pointMap`. -/
private theorem pointMap_app (y : F.obj B) (z : Spec C.obj ⟶ Spec B.obj) :
    (pointMap y).app C z = F.map (ObjectProperty.homMk (Spec.preimage z)) y :=
  rfl

/-- The value of `pointMap y` at the point given by `b : B ⟶ C` is `F(b) y`. -/
private theorem pointMap_app_specMap (y : F.obj B) (b : B ⟶ C) :
    (pointMap y).app C (Spec.map b.hom) = F.map b y :=
  congrArg (fun a ↦ F.map a y) (ObjectProperty.hom_ext _ (Spec.preimage_map b.hom))

/-- The map `pointMap y` is natural. -/
private theorem map_pointMap_app (y : F.obj B) (c : A ⟶ C) {α : Spec A.obj ⟶ Spec B.obj}
    {α' : Spec C.obj ⟶ Spec B.obj} (h : Spec.map c.hom ≫ α = α') :
    F.map c ((pointMap y).app A α) = (pointMap y).app C α' :=
  ((pointMap y).naturality_apply c α).symm.trans (congrArg _ h)

/-- Let `y k ∈ F(R k)` be points over the images of `x ∈ G(A)`. The images of `y k` and `y l` at
points of `Spec (R k)` and `Spec (R l)` over the same point of `Spec A` agree in `G`. -/
private theorem app_pointMap_app_eq {κ : Type*} {R : κ → PerfAlg.{u} p} {x : G.obj A}
    (f : ∀ k, A ⟶ R k) (y : ∀ k, F.obj (R k)) (hy : ∀ k, G.map (f k) x = η.app _ (y k)) {k l : κ}
    {α : Spec C.obj ⟶ Spec (R k).obj} {β : Spec C.obj ⟶ Spec (R l).obj}
    (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom) :
    η.app C ((pointMap (y k)).app C α) = η.app C ((pointMap (y l)).app C β) := by
  have H (k : κ) (α : Spec C.obj ⟶ Spec (R k).obj) : η.app C ((pointMap (y k)).app C α) =
      G.map (ObjectProperty.homMk (Spec.preimage (α ≫ Spec.map (f k).hom))) x := by
    rw [pointMap_app, η.naturality_apply, ← hy, ← G.map_comp_apply]
    refine congrArg (fun a ↦ G.map a x) (ObjectProperty.hom_ext _ (Spec.map_injective ?_))
    simp
  rw [H, H, h]

/-- An isomorphism `i` of a module `N` on the functor of points of `Spec B` with the pullback of `M`
along a point `y ∈ F(B)`, on the value at `α`. -/
private noncomputable def pointEquiv {y : F.obj B} {N : PointModule (perfectPoints p (Spec B.obj))}
    (i : N ≅ (PointModule.pullback (pointMap y)).obj M) (α : Spec C.obj ⟶ Spec B.obj) :
    N.value α ≃ₗ[C.obj] M.value ((pointMap y).app C α) :=
  appEquiv i α

/-- The equivalences `pointEquiv` commute with the transition maps. -/
private theorem pointEquiv_restrict {y : F.obj B} {N : PointModule (perfectPoints p (Spec B.obj))}
    (i : N ≅ (PointModule.pullback (pointMap y)).obj M) (c : A ⟶ C) {α : Spec A.obj ⟶ Spec B.obj}
    {α' : Spec C.obj ⟶ Spec B.obj} (h : Spec.map c.hom ≫ α = α')
    (h' : F.map c ((pointMap y).app A α) = (pointMap y).app C α') (m : N.value α) :
    pointEquiv i α' (N.restrict c h m) = M.restrict c h' (pointEquiv i α m) :=
  (appAt_restrict i.hom c h m).trans (restrict_pullback (pointMap y) M c h _)

/-! ### Gluing data from a descent datum -/

variable (D : DescentDatum η M) {κ : Type} {R : κ → PerfAlg.{u} p} {x : G.obj A} {f : ∀ k, A ⟶ R k}
  {y : ∀ k, F.obj (R k)} (hy : ∀ k, G.map (f k) x = η.app _ (y k))
  {E : ∀ k, FiniteLocallyFreeSheaf (Spec (R k).obj)}
  (i : ∀ k, (pointModuleFunctor p _).obj (E k).obj ≅ (PointModule.pullback (pointMap (y k))).obj M)

/-- The map from the value of `E k` at `α` to the value of `E l` at `β` given by the descent datum,
where the `E k` are the vector bundles given by the pullbacks of `M` along the points `y k`. -/
private noncomputable def gluingHom {k l : κ} (α : Spec C.obj ⟶ Spec (R k).obj)
    (β : Spec C.obj ⟶ Spec (R l).obj) (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom) :
    ((pointModuleFunctor p _).obj (E k).obj).value α →ₗ[C.obj]
      ((pointModuleFunctor p _).obj (E l).obj).value β :=
  (pointEquiv (i l) β).symm.toLinearMap ∘ₗ (D.hom _ _ (app_pointMap_app_eq f y hy h)).hom ∘ₗ
    (pointEquiv (i k) α).toLinearMap

/-- The map `gluingHom` is the map of the descent datum on the values of `M`. -/
private theorem pointEquiv_gluingHom {k l : κ} (α : Spec C.obj ⟶ Spec (R k).obj)
    (β : Spec C.obj ⟶ Spec (R l).obj) (h : α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom)
    (m : ((pointModuleFunctor p _).obj (E k).obj).value α) :
    pointEquiv (i l) β (gluingHom D hy i α β h m) =
      D.hom _ _ (app_pointMap_app_eq f y hy h) (pointEquiv (i k) α m) :=
  (pointEquiv (i l) β).apply_symm_apply _

/-- The gluing data on the vector bundles `E k` given by the descent datum. -/
private noncomputable def gluingData : GluingData (p := p) (fun k ↦ Spec.map (f k).hom) E where
  hom α β h := gluingHom D hy i α β h
  hom_restrict {k l _ _} c α β h α' β' h' hα hβ m := by
    refine (pointEquiv (i l) β').injective ((pointEquiv_gluingHom D hy i α' β' h' _).trans ?_)
    refine (congrArg _ (pointEquiv_restrict (i k) c hα (map_pointMap_app _ c hα) m)).trans ?_
    refine (D.hom_restrict c _ (map_pointMap_app _ c hβ) (app_pointMap_app_eq f y hy h) _ _)
      |>.trans ?_
    refine Eq.trans ?_ (pointEquiv_restrict (i l) c hβ (map_pointMap_app _ c hβ) _).symm
    exact congrArg _ (pointEquiv_gluingHom D hy i α β h m).symm
  hom_self {k _} α m := (pointEquiv (i k) α).injective <|
    (pointEquiv_gluingHom D hy i α α rfl m).trans (D.hom_self _ _)
  hom_hom {k l j _} α β γ h h' m := (pointEquiv (i j) γ).injective <| by
    refine (pointEquiv_gluingHom D hy i β γ h' _).trans
      (Eq.trans ?_ (pointEquiv_gluingHom D hy i α γ _ m).symm)
    exact (congrArg _ (pointEquiv_gluingHom D hy i α β h m)).trans (D.hom_hom _ _ _ _ _ _)

/-! ### Local solutions -/

include hy in
/-- The descent problem over a point `x ∈ G(A)` has a solution, in the form of a vector bundle on
the functor of points of `Spec A`. -/
private theorem exists_pullback_specMap_iso [Fact p.Prime] [Finite κ]
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) {r : ℕ} (hM : M.IsVectorBundle r) :
    ∃ (N : PointModule (perfectPoints p (Spec A.obj))) (_ : N.IsVectorBundle r)
      (j : ∀ k, (PointModule.pullback (perfectPointsMap p (Spec.map (f k).hom))).obj N ≅
        (PointModule.pullback (pointMap (y k))).obj M),
      ∀ (k l : κ) (B C : PerfAlg.{u} p) (c : B ⟶ C) (α : Spec B.obj ⟶ Spec (R k).obj)
        (β : Spec C.obj ⟶ Spec (R l).obj)
        (h : Spec.map c.hom ≫ α ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom)
        (h' : G.map c (η.app B ((pointMap (y k)).app B α)) = η.app C ((pointMap (y l)).app C β))
        (m : N.value (α ≫ Spec.map (f k).hom)),
        pointEquiv (j l) β (N.restrict c h m) = D.restrict c h' (pointEquiv (j k) α m) := by
  choose E hE i using fun k ↦ exists_pointModuleFunctor_iso _ (hM.pullback (pointMap (y k)))
  let i (k) := (i k).some
  obtain ⟨N, hN, θ, hθ⟩ := (gluingData D hy i).exists_pullback_iso
    ((isVSurjective_specMap_iff_isVCover_pi fun k ↦ (f k).hom).mpr hf) hE
  let N' := (pointModuleFunctor p (Spec A.obj)).obj N.obj
  refine ⟨N', isVectorBundle_pointModuleFunctor N hN, fun k ↦ θ k ≪≫ i k,
    fun k l B C c α β h h' m ↦ ?_⟩
  -- Restrict to the point `α'` of `Spec (R k)` over `C` first, and compare with `β` over `C`.
  let α' := Spec.map c.hom ≫ α
  have h₁ : α' ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom := (Category.assoc _ _ _).trans h
  have h₂ : Spec.map c.hom ≫ α ≫ Spec.map (f k).hom = α' ≫ Spec.map (f k).hom :=
    (Category.assoc _ _ _).symm
  have h₃ : Spec.map (𝟙 C : C ⟶ C).hom ≫ α' ≫ Spec.map (f k).hom = β ≫ Spec.map (f l).hom :=
    ((perfectPoints p (Spec A.obj)).map_id_apply _ _).trans h₁
  refine (congrArg _ (N'.restrict_restrict_of_comp_eq (Category.comp_id c) h₂ h₃ h m).symm).trans ?_
  refine (congrArg (pointEquiv (i l) β) (hθ k l C α' β h₁ h₃ _)).trans ?_
  refine (pointEquiv_gluingHom D hy i α' β h₁ _).trans (Eq.trans (congrArg _ ?_)
    (D.restrict_eq_hom_restrict c (map_pointMap_app (y k) c rfl) h' _ _).symm)
  exact (congrArg _ (restrict_pullback (perfectPointsMap p (Spec.map (f k).hom)) N' c rfl m).symm)
    |>.trans (pointEquiv_restrict (θ k ≪≫ i k) c rfl _ m)

/-- The transition maps along identities commute with the transition maps of a descent datum. -/
private theorem restrictIdEquiv_descentDatum_restrict (c : A ⟶ B) {v v' : F.obj A} {w w' : F.obj B}
    (hv : F.map (𝟙 A) v = v') (hw : F.map (𝟙 B) w = w') (h : G.map c (η.app A v) = η.app B w)
    (h' : G.map c (η.app A v') = η.app B w') (m : M.value v) :
    M.restrictIdEquiv hw (D.restrict c h m) = D.restrict c h' (M.restrictIdEquiv hv m) := by
  obtain rfl : v = v' := by simpa using hv
  obtain rfl : w = w' := by simpa using hw
  simp only [restrictIdEquiv_apply, restrict_id]

/-- The map from the functor represented by `A` to the functor of points of `Spec A`. -/
private noncomputable def coyonedaToPerfectPoints (A : PerfAlg.{u} p) :
    coyoneda.obj (op A) ⟶ perfectPoints p (Spec A.obj) where
  app C := ↾fun q : A ⟶ C ↦ Spec.map q.hom
  naturality C C' c := by
    ext q
    exact Spec.map_comp _ _

include hy in
/-- The descent problem has a solution over every point `x ∈ G(A)` which lifts to `F` on a finite
v-covering family. -/
private theorem nonempty_localDescent [Fact p.Prime] [Finite κ]
    (hf : (RingHom.pi fun k ↦ (f k).hom.hom).IsVCover) {r : ℕ} (hM : M.IsVectorBundle r) :
    Nonempty (D.LocalDescent x r) := by
  obtain ⟨N, hN, j, hj⟩ := exists_pullback_specMap_iso D hy hf hM
  have hq {B C : PerfAlg.{u} p} {b : A ⟶ B} {c : B ⟶ C} {q : A ⟶ C} (h : b ≫ c = q) :
      Spec.map c.hom ≫ Spec.map b.hom = Spec.map q.hom := by
    rw [← h, ObjectProperty.FullSubcategory.comp_hom, Spec.map_comp]
  -- The equalities of points, in the form needed for the transition maps along identities.
  have hq' {k : κ} {C : PerfAlg.{u} p} {b : R k ⟶ C} {q : A ⟶ C} (h : f k ≫ b = q) :
      (perfectPoints p (Spec A.obj)).map (𝟙 C) (Spec.map q.hom) =
        Spec.map b.hom ≫ Spec.map (f k).hom := (Functor.map_id_apply _ _ _).trans (hq h).symm
  have hy' (k : κ) {C : PerfAlg.{u} p} (b : R k ⟶ C) :
      F.map (𝟙 C) ((pointMap (y k)).app C (Spec.map b.hom)) = F.map b (y k) :=
    (F.map_id_apply _ _).trans (pointMap_app_specMap (y k) b)
  refine ⟨⟨κ, R, f, hf, y, hy, (PointModule.pullback (coyonedaToPerfectPoints A)).obj N,
    hN.pullback _, fun k C b q h ↦ (N.restrictIdEquiv (hq' h)).trans
      ((pointEquiv (j k) (Spec.map b.hom)).trans (M.restrictIdEquiv (hy' k b))),
    fun {k l B C b b' q q'} h h' c hc hG m ↦ ?_⟩⟩
  have h₂ : Spec.map c.hom ≫ Spec.map b.hom ≫ Spec.map (f k).hom =
      Spec.map b'.hom ≫ Spec.map (f l).hom := by rw [hq h, hq h', hq hc]
  have h₃ : G.map c (η.app B ((pointMap (y k)).app B (Spec.map b.hom))) =
      η.app C ((pointMap (y l)).app C (Spec.map b'.hom)) := by
    rwa [pointMap_app_specMap, pointMap_app_specMap]
  have key : M.restrictIdEquiv (hy' l b') (pointEquiv (j l) (Spec.map b'.hom)
      (N.restrictIdEquiv (hq' h') (N.restrict c (hq hc) m))) =
      D.restrict c hG (M.restrictIdEquiv (hy' k b)
        (pointEquiv (j k) (Spec.map b.hom) (N.restrictIdEquiv (hq' h) m))) := by
    refine Eq.trans (congrArg _ ?_) (restrictIdEquiv_descentDatum_restrict D c _ _ h₃ hG _)
    have hN' : N.restrictIdEquiv (hq' h') (N.restrict c (hq hc) m) =
        N.restrict c h₂ (N.restrictIdEquiv (hq' h) m) :=
      (N.restrictIdEquiv_apply (hq' h') _).trans
        ((N.restrict_restrict_eq_of_comp_eq (by simp) (hq hc) (hq' h') (hq' h) h₂ m).trans
          (congrArg (N.restrict c h₂) (N.restrictIdEquiv_apply (hq' h) m)).symm)
    exact (congrArg _ hN').trans (hj k l B C c (Spec.map b.hom) (Spec.map b'.hom) h₂ h₃ _)
  exact (congrArg _ (restrict_pullback (coyonedaToPerfectPoints A) N c hc m)).trans key

end Local

end TauCeti.PointModule

/-! ### Descent along v-locally surjective maps -/

public section

/-- **Descent of vector bundles along v-locally surjective maps of functors.** Let `η : F ⟶ G` be a
v-locally surjective map of functors from perfect rings in which `p = 0` to types, and let `M` be a
vector bundle of rank `r` on `F` with a descent datum `D` relative to `η`. Then there is a vector
bundle `N` of rank `r` on `G` with an isomorphism `θ` of its pullback to `F` with `M`, such that the
map `M_y → M_{y'}` of `D`, for points `y` and `y'` with the same image in `G`, is the identification
of the values of `N` at this image. -/
theorem TauCeti.IsVLocallySurjective.exists_pullback_iso {p : ℕ} [Fact p.Prime]
    {F G : PerfAlg.{u} p ⥤ Type u} {η : F ⟶ G} (hη : IsVLocallySurjective η) {M : PointModule F}
    {r : ℕ} (hM : M.IsVectorBundle r) (D : PointModule.DescentDatum η M) :
    ∃ (N : PointModule G) (_ : N.IsVectorBundle r) (θ : (PointModule.pullback η).obj N ≅ M),
      ∀ {A : PerfAlg.{u} p} (y y' : F.obj A) (h : η.app A y = η.app A y')
        (h' : G.map (𝟙 A) (η.app A y) = η.app A y') (m : N.value (η.app A y)),
        PointModule.appAt θ.hom y' (N.restrict (𝟙 A) h' m) =
          D.hom y y' h (PointModule.appAt θ.hom y m) := by
  obtain ⟨N, hN, θ, hθ⟩ := D.exists_pullback_iso_of_localDescent hM fun A x ↦ by
    obtain ⟨κ, _, B, f, hf, hy⟩ := isVLocallySurjective_iff.mp hη A x
    choose y hy using hy
    exact PointModule.nonempty_localDescent D (y := y) (fun k ↦ (hy k).symm) hf hM
  exact ⟨N, hN, θ, fun y y' h h' m ↦ (hθ (𝟙 _) y y' h' m).trans (D.restrict_id_eq_hom h h' _)⟩

end
