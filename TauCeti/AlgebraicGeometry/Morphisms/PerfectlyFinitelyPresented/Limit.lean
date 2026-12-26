/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.AlgebraicGeometry.Morphisms.PerfectlyFinitelyPresented.Basic
import TauCeti.AlgebraicGeometry.Cover.GlueMorphisms
import TauCeti.AlgebraicGeometry.Frobenius.Perfect.Limit
import TauCeti.AlgebraicGeometry.Frobenius.Perfection.UniversalProperty

/-!
# Perfectly finitely presented morphisms and cofiltered limits

Let `f : X ⟶ Y` be a locally perfectly finitely presented morphism with `X` over `𝔽_p`, and let `D`
be a cofiltered system of perfect quasi-compact quasi-separated schemes over `Y` with affine
transition maps. We prove that every `Y`-morphism from the limit of `D` to `X` factors through a
member of `D`, uniquely up to passing to a later stage, that is

`colim Hom_Y (D i, X) = Hom_Y (lim D i, X)`

(Bhatt–Scholze 2017, Proposition 3.11, (i) implies (iii)).

If `X` has a model `X₀` over `Y`, morphisms from perfect schemes to `X` and to `X₀` are the same,
and the statement is Mathlib's for the scheme `X₀` locally of finite presentation over `Y`. In
general `X` is covered by opens with models. Both halves are proved on the members of a finite cover
of a stage by quasi-compact opens which map into such opens of `X`; the morphisms on the members of
the cover glue at a later stage by the uniqueness.

## Main results

* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.exists_π_app_comp_eq`: a morphism from the
  limit factors through a member.
* `AlgebraicGeometry.LocallyPerfectlyFinitelyPresented.exists_map_comp_eq`: the factorization is
  unique up to passing to a later stage.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math. 209
  (2017), Proposition 3.11.
* The Stacks Project, [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC), the corresponding
  characterization of morphisms locally of finite presentation.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime] {X Y : Scheme.{u}}

variable (p) in
/-- The uniqueness half of the statement that `f : X ⟶ Y` commutes with cofiltered limits of perfect
schemes: two morphisms over `Y` from a member of such a system to `X` that agree on the limit agree
at a later stage. -/
private def LimitInjective (f : X ⟶ Y) : Prop :=
  ∀ ⦃I : Type u⦄ [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
    [∀ i, Scheme.IsPerfect (D.obj i) p] (c : Cone D) (_ : IsLimit c)
    (t : D ⟶ (Functor.const I).obj Y) ⦃i : I⦄ (a b : D.obj i ⟶ X), a ≫ f = t.app i →
    b ≫ f = t.app i → c.π.app i ≫ a = c.π.app i ≫ b →
    ∃ (j : I) (h : j ⟶ i), D.map h ≫ a = D.map h ≫ b

/-- The uniqueness for a morphism with a global model, from Mathlib's result for the model. -/
private theorem LimitInjective.of_model {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Y} {π : X ⟶ X₀}
    [LocallyOfFinitePresentation f₀] [IsUniversalHomeomorphism π] :
    LimitInjective p (π ≫ f₀) := by
  intro I _ _ D _ _ _ c hc t i a b ha hb hab
  obtain ⟨j, h, e⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType D t f₀ c hc
    (a ≫ π) (b ≫ π) (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])
    (by rw [reassoc_of% hab])
  exact ⟨j, h, (Scheme.IsPerfect.bijective_comp_of_isUniversalHomeomorphism p π).1
    (by simpa using e)⟩

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  {D : I ⥤ Scheme.{u}} [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)]
  [hD : ∀ i, Scheme.IsPerfect (D.obj i) p] {c : Cone D} (hc : IsLimit c)

omit [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [IsCofiltered I] in
/-- The inverse images of an open of a member in a system of perfect schemes are perfect. -/
private theorem isPerfect_opensDiagram_obj (i : I) (W : (D.obj i).Opens) (j : Over i) :
    Scheme.IsPerfect ((opensDiagram D i W).obj j) p :=
  inferInstanceAs (Scheme.IsPerfect (D.map j.hom ⁻¹ᵁ W).toScheme p)

omit [∀ i, CompactSpace (D.obj i)] hD [IsCofiltered I] in
/-- The inverse images of a quasi-compact open of a member are quasi-compact. -/
private theorem compactSpace_opensDiagram_obj {i : I} {W : (D.obj i).Opens}
    (hW : IsCompact (W : Set (D.obj i))) (j : Over i) :
    CompactSpace ((opensDiagram D i W).obj j) :=
  isCompact_iff_compactSpace.1 ((D.map j.hom).isCompact_preimage hW)

include hc in
omit [∀ i, CompactSpace (D.obj i)] in
/-- The uniqueness for morphisms defined on a quasi-compact open `W` of a member, whose inverse
images in the later stages form a system with limit the inverse image of `W`. -/
private theorem LimitInjective.exists_morphismRestrict_comp_eq {f : X ⟶ Y}
    (hf : LimitInjective p f) (t : D ⟶ (Functor.const I).obj Y)
    {i : I} {W : (D.obj i).Opens} (hW : IsCompact (W : Set (D.obj i))) (a b : W.toScheme ⟶ X)
    (ha : a ≫ f = W.ι ≫ t.app i) (hb : b ≫ f = W.ι ≫ t.app i)
    (hab : c.π.app i ∣_ W ≫ a = c.π.app i ∣_ W ≫ b) :
    ∃ (j : I) (h : j ⟶ i), D.map h ∣_ W ≫ a = D.map h ∣_ W ≫ b := by
  have := compactSpace_opensDiagram_obj hW
  have := isPerfect_opensDiagram_obj (p := p) i W
  -- `r` identifies the open `W` with the first member of the diagram of its inverse images.
  let o : Over i := .mk (𝟙 i)
  let r : (opensDiagram D i W).obj o ⟶ W := (D.obj i).homOfLE (by simp [o])
  have hr : r ≫ W.ι = (opensDiagramι D i W).app o := Scheme.homOfLE_ι _ _
  have hcr : (opensCone D c i W).π.app o ≫ r = c.π.app i ∣_ W :=
    (Scheme.Hom.resLE_map _ _ _).trans (Scheme.Hom.resLE_eq_morphismRestrict _)
  obtain ⟨j, h, e⟩ := hf (opensDiagram D i W) _ (isLimitOpensCone D c hc i W)
    (opensDiagramι D i W ≫ (Over.forget i).whiskerLeft t) (i := o) (r ≫ a) (r ≫ b)
    (by rw [Category.assoc, ha, reassoc_of% hr]; rfl)
    (by rw [Category.assoc, hb, reassoc_of% hr]; rfl)
    (by rw [reassoc_of% hcr, reassoc_of% hcr]; exact hab)
  have hh : h.left = j.hom := by simpa [o] using h.w
  have hjr : (opensDiagram D i W).map h ≫ r = D.map j.hom ∣_ W :=
    (Scheme.Hom.resLE_map _ _ _).trans (by simp only [hh, Scheme.Hom.resLE_eq_morphismRestrict])
  exact ⟨j.left, j.hom, by rwa [reassoc_of% hjr, reassoc_of% hjr] at e⟩

omit [IsCofiltered I] [∀ i, CompactSpace (D.obj i)] hD
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] in
/-- Morphisms on an open of the stage `i` that agree at the stage `j` agree at every later stage. -/
private theorem morphismRestrict_comp_eq_of_hom {i j l : I} {W : (D.obj i).Opens}
    {a b : W.toScheme ⟶ X} {h : j ⟶ i} (H : D.map h ∣_ W ≫ a = D.map h ∣_ W ≫ b)
    (e : l ⟶ j) {g : l ⟶ i} (hg : e ≫ h = g) : D.map g ∣_ W ≫ a = D.map g ∣_ W ≫ b := by
  subst hg
  have hle : D.map (e ≫ h) ⁻¹ᵁ W ≤ D.map e ⁻¹ᵁ (D.map h ⁻¹ᵁ W) := by
    rw [Functor.map_comp, Scheme.Hom.comp_preimage]
  have he : (D.map e).resLE _ _ hle ≫ D.map h ∣_ W = D.map (e ≫ h) ∣_ W := by
    rw [← cancel_mono W.ι]
    simp
  rw [← he, Category.assoc, Category.assoc, H]

include hc in
omit [∀ i, CompactSpace (D.obj i)] in
/-- Two morphisms over `Y` from a member `D i` to `X` that agree on the limit agree at a later stage
on some open neighbourhood of the image of any given point of the limit. -/
private theorem exists_mem_morphismRestrict_comp_eq (hX : (p : Γ(X, ⊤)) = 0)
    (t : D ⟶ (Functor.const I).obj Y) (f : X ⟶ Y) [LocallyPerfectlyFinitelyPresented p f] {i : I}
    {a b : D.obj i ⟶ X} (ha : a ≫ f = t.app i) (hb : b ≫ f = t.app i)
    (hab : c.π.app i ≫ a = c.π.app i ≫ b) (y : c.pt) :
    ∃ W : (D.obj i).Opens, c.π.app i y ∈ W ∧ ∃ (j : I) (h : j ⟶ i),
      D.map h ∣_ W ≫ W.ι ≫ a = D.map h ∣_ W ≫ W.ι ≫ b := by
  obtain ⟨V, hxV, -, X₀, f₀, π, _, _, hπ⟩ :=
    LocallyPerfectlyFinitelyPresented.exists_model (f := f) hX (Opens.mem_top (a (c.π.app i y)))
  have hbV : b (c.π.app i y) ∈ V := by
    have e : (c.π.app i ≫ a) y = (c.π.app i ≫ b) y := by rw [hab]
    exact e ▸ hxV
  -- An affine open around the image of `y` which both `a` and `b` map into `V`.
  obtain ⟨W, hW, hyW, hWV⟩ := exists_isAffineOpen_mem_and_subset
    (show c.π.app i y ∈ a ⁻¹ᵁ V ⊓ b ⁻¹ᵁ V from ⟨hxV, hbV⟩)
  have hWa : W ≤ a ⁻¹ᵁ V := fun _ h ↦ (hWV h).1
  have hWb : W ≤ b ⁻¹ᵁ V := fun _ h ↦ (hWV h).2
  obtain ⟨j, h, e⟩ := (LimitInjective.of_model (p := p) (f₀ := f₀)
    (π := π)).exists_morphismRestrict_comp_eq hc t hW.isCompact (a.resLE V W hWa) (b.resLE V W hWb)
    (by rw [hπ, Scheme.Hom.resLE_comp_ι_assoc, ha])
    (by rw [hπ, Scheme.Hom.resLE_comp_ι_assoc, hb])
    (by simp [← cancel_mono V.ι, hab])
  exact ⟨W, hyW, j, h, by simpa using congr($e ≫ V.ι)⟩

/-- The uniqueness, by covering a later stage with finitely many opens on which the two morphisms
agree. -/
private theorem LocallyPerfectlyFinitelyPresented.limitInjective (hX : (p : Γ(X, ⊤)) = 0)
    (f : X ⟶ Y) [LocallyPerfectlyFinitelyPresented p f] :
    LimitInjective p f := by
  intro I _ _ D _ _ _ c hc t i a b ha hb hab
  choose W hyW j h H using exists_mem_morphismRestrict_comp_eq hc hX t f ha hb hab
  -- Finitely many of these opens cover a later stage.
  obtain ⟨j₀, h₀, htop⟩ := exists_map_eq_top D c hc (⨆ y, W y)
    (top_le_iff.1 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hyW y⟩)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y ↦ (↑(D.map h₀ ⁻¹ᵁ W y) : Set (D.obj j₀))) (fun y ↦ (D.map h₀ ⁻¹ᵁ W y).isOpen)
    fun x _ ↦ by
      have hx : x ∈ D.map h₀ ⁻¹ᵁ (⨆ y, W y) := htop ▸ trivial
      rw [Scheme.Hom.preimage_iSup] at hx
      exact Set.mem_iUnion.2 (Opens.mem_iSup.1 hx)
  obtain ⟨l₁, g₁, e₁, he₁⟩ := IsCofiltered.wideCospan fun y : s ↦ h y
  obtain ⟨l, e₂, e₀, he⟩ := IsCofiltered.cospan g₁ h₀
  refine ⟨l, e₂ ≫ g₁, ?_⟩
  have hcov : IsOpenCover fun y : s ↦ D.map (e₂ ≫ g₁) ⁻¹ᵁ W y := by
    refine top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (D.map e₀ x)))
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [he, Functor.map_comp, Scheme.Hom.comp_preimage]
    exact hxy
  refine Scheme.hom_ext_of_isOpenCover hcov fun y ↦ ?_
  have e := morphismRestrict_comp_eq_of_hom (H y) (e₂ ≫ e₁ y) (by rw [Category.assoc, he₁])
  rwa [morphismRestrict_ι_assoc, morphismRestrict_ι_assoc] at e

include hc in
/-- **Uniqueness of the descent of a morphism.** Let `f : X ⟶ Y` be locally perfectly finitely
presented with `X` over `𝔽_p`, and let `D` be a cofiltered system of perfect quasi-compact schemes
over `Y` with affine transition maps. Two morphisms `D i ⟶ X` over `Y` that agree on the limit of
`D` agree at a later stage. Bhatt–Scholze 2017, Proposition 3.11 (iii), injectivity. -/
theorem LocallyPerfectlyFinitelyPresented.exists_map_comp_eq (hX : (p : Γ(X, ⊤)) = 0)
    (t : D ⟶ (Functor.const I).obj Y)
    (f : X ⟶ Y) [LocallyPerfectlyFinitelyPresented p f] {i : I}
    (a b : D.obj i ⟶ X) (ha : a ≫ f = t.app i) (hb : b ≫ f = t.app i)
    (hab : c.π.app i ≫ a = c.π.app i ≫ b) : ∃ (j : I) (h : j ⟶ i), D.map h ≫ a = D.map h ≫ b :=
  limitInjective hX f D c hc t a b ha hb hab

section Existence

variable [∀ i, QuasiSeparatedSpace (D.obj i)]
  (t : D ⟶ (Functor.const I).obj Y) {f : X ⟶ Y} {a : c.pt ⟶ X}
  (ha : ∀ i, a ≫ f = c.π.app i ≫ t.app i)

include hc ha hD

/-- The existence for a morphism with a global model, from Mathlib's result for the model. -/
private theorem exists_π_app_comp_eq_of_model {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Y}
    {π : X ⟶ X₀} [LocallyOfFinitePresentation f₀] [IsUniversalHomeomorphism π]
    (hπ : π ≫ f₀ = f) :
    ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i := by
  have := IsCofiltered.nonempty (C := I)
  have : Scheme.IsPerfect c.pt p := Scheme.isPerfect_of_isLimit hc hD
  obtain ⟨i, g₀, h₁, h₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t f₀ c hc
    (a ≫ π) (NatTrans.ext (funext fun i ↦ by simp [hπ, ha i]))
  obtain ⟨g, rfl⟩ := (Scheme.IsPerfect.bijective_comp_of_isUniversalHomeomorphism p
    (T := D.obj i) π).2 g₀
  refine ⟨i, g,
    (Scheme.IsPerfect.bijective_comp_of_isUniversalHomeomorphism p (T := c.pt) π).1
      (by simpa using h₁), ?_⟩
  rw [← hπ, ← h₂, Category.assoc]

omit [∀ i, CompactSpace (D.obj i)] in
/-- The existence for the restriction of `a` to the inverse image of a quasi-compact open `W` of a
member, if `a` maps it into an open of `X` that has a model. -/
private theorem exists_morphismRestrict_comp_eq_of_model {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Y}
    {V : X.Opens} {π : V.toScheme ⟶ X₀} [LocallyOfFinitePresentation f₀]
    [IsUniversalHomeomorphism π] (hπ : π ≫ f₀ = V.ι ≫ f) {i : I} {W : (D.obj i).Opens}
    (hW : IsCompact (W : Set (D.obj i))) (hWa : c.π.app i ⁻¹ᵁ W ≤ a ⁻¹ᵁ V) :
    ∃ (j : I) (h : j ⟶ i) (g : (D.map h ⁻¹ᵁ W).toScheme ⟶ X),
      g ≫ f = (D.map h ⁻¹ᵁ W).ι ≫ t.app j ∧
        c.π.app j ∣_ (D.map h ⁻¹ᵁ W) ≫ g = (c.π.app j ⁻¹ᵁ D.map h ⁻¹ᵁ W).ι ≫ a := by
  have := compactSpace_opensDiagram_obj hW
  have := isPerfect_opensDiagram_obj (p := p) i W
  have (j : Over i) : QuasiSeparatedSpace ((opensDiagram D i W).obj j) :=
    .of_isOpenEmbedding (D.map j.hom ⁻¹ᵁ W).ι.isOpenEmbedding
  obtain ⟨j, g, h₁, h₂⟩ := exists_π_app_comp_eq_of_model (p := p) (isLimitOpensCone D c hc i W)
    (opensDiagramι D i W ≫ (Over.forget i).whiskerLeft t) (f := V.ι ≫ f) (a := a.resLE V _ hWa)
    (fun j ↦ (Scheme.Hom.resLE_comp_ι_assoc _ _ _).trans
      ((_ ≫= ha j.left).trans (Scheme.Hom.resLE_comp_ι_assoc _ _ _).symm)) hπ
  have hle : c.π.app j.left ⁻¹ᵁ D.map j.hom ⁻¹ᵁ W ≤ c.π.app i ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, c.w]
  have hr : c.pt.homOfLE hle ≫ (opensCone D c i W).π.app j =
      c.π.app j.left ∣_ (D.map j.hom ⁻¹ᵁ W) :=
    (Scheme.Hom.map_resLE _ _ _).trans (Scheme.Hom.resLE_eq_morphismRestrict _)
  refine ⟨j.left, j.hom, g ≫ V.ι, (Category.assoc _ _ _).trans h₂, ?_⟩
  have e := congr(c.pt.homOfLE hle ≫ $h₁ ≫ V.ι)
  rw [Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc] at e
  exact (hr.symm =≫ (g ≫ V.ι)).trans ((Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm).trans e))

omit [∀ i, CompactSpace (D.obj i)] ha in
/-- Morphisms on two quasi-compact opens of a member that induce the given morphism `a` on the
limit agree on the intersection at a later stage. -/
private theorem exists_resLE_inf_comp_eq (hX : (p : Γ(X, ⊤)) = 0)
    [LocallyPerfectlyFinitelyPresented p f] {i : I} {W₁ W₂ : (D.obj i).Opens}
    (hW₁ : IsCompact (W₁ : Set (D.obj i))) (hW₂ : IsCompact (W₂ : Set (D.obj i)))
    (g₁ : W₁.toScheme ⟶ X) (g₂ : W₂.toScheme ⟶ X) (h₁ : g₁ ≫ f = W₁.ι ≫ t.app i)
    (h₂ : g₂ ≫ f = W₂.ι ≫ t.app i)
    (ha₁ : c.π.app i ∣_ W₁ ≫ g₁ = (c.π.app i ⁻¹ᵁ W₁).ι ≫ a)
    (ha₂ : c.π.app i ∣_ W₂ ≫ g₂ = (c.π.app i ⁻¹ᵁ W₂).ι ≫ a) :
    ∃ (j : I) (h : j ⟶ i),
      D.map h ∣_ (W₁ ⊓ W₂) ≫ (D.obj i).homOfLE inf_le_left ≫ g₁ =
        D.map h ∣_ (W₁ ⊓ W₂) ≫ (D.obj i).homOfLE inf_le_right ≫ g₂ := by
  have hW : IsCompact ((W₁ ⊓ W₂ : (D.obj i).Opens) : Set (D.obj i)) :=
    hW₁.inter_of_isOpen hW₂ W₁.isOpen W₂.isOpen
  have key {W : (D.obj i).Opens} (hle : W₁ ⊓ W₂ ≤ W) {g : W.toScheme ⟶ X}
      (hg : c.π.app i ∣_ W ≫ g = (c.π.app i ⁻¹ᵁ W).ι ≫ a) :
      c.π.app i ∣_ (W₁ ⊓ W₂) ≫ (D.obj i).homOfLE hle ≫ g =
        (c.π.app i ⁻¹ᵁ (W₁ ⊓ W₂)).ι ≫ a := by
    rw [morphismRestrict_homOfLE_assoc]
    exact (_ ≫= hg).trans (Scheme.homOfLE_ι_assoc _ _ _)
  have hf : LimitInjective p f := LocallyPerfectlyFinitelyPresented.limitInjective hX f
  exact hf.exists_morphismRestrict_comp_eq hc t hW _ _
    (by rw [Category.assoc, h₁, Scheme.homOfLE_ι_assoc])
    (by rw [Category.assoc, h₂, Scheme.homOfLE_ι_assoc])
    ((key inf_le_left ha₁).trans (key inf_le_right ha₂).symm)

omit [∀ i, CompactSpace (D.obj i)] ha in
/-- Morphisms to `X` on the members of a finite cover of `D i` by quasi-compact opens which induce
the given morphism `a` on the limit glue to a morphism at a later stage. -/
private theorem exists_π_app_comp_eq_of_isOpenCover (hX : (p : Γ(X, ⊤)) = 0)
    [LocallyPerfectlyFinitelyPresented p f] {K : Type*} [Finite K] {i : I} (W : K → (D.obj i).Opens)
    (hcov : IsOpenCover W) (hW : ∀ k, IsCompact (W k : Set (D.obj i)))
    (g : ∀ k, (W k).toScheme ⟶ X) (hg : ∀ k, g k ≫ f = (W k).ι ≫ t.app i)
    (hga : ∀ k, c.π.app i ∣_ W k ≫ g k = (c.π.app i ⁻¹ᵁ W k).ι ≫ a) :
    ∃ (j : I) (G : D.obj j ⟶ X), c.π.app j ≫ G = a ∧ G ≫ f = t.app j := by
  -- The morphisms `g k` agree on the overlaps at some later stage `l`.
  choose j h H using fun k : K × K ↦ exists_resLE_inf_comp_eq hc t hX (hW k.1) (hW k.2)
    (g k.1) (g k.2) (hg _) (hg _) (hga _) (hga _)
  obtain ⟨l, q, e, he⟩ := IsCofiltered.wideCospan h
  have hq : IsOpenCover fun k ↦ D.map q ⁻¹ᵁ W k := hcov.comap (D.map q).base.hom
  obtain ⟨G, hG, -⟩ := Scheme.existsUnique_ι_comp_eq_of_isOpenCover hq
    (fun k ↦ D.map q ∣_ W k ≫ g k) fun k m ↦ by
      have e := morphismRestrict_comp_eq_of_hom (H (k, m)) (e (k, m)) (he _)
      exact (morphismRestrict_homOfLE_assoc (D.map q) _ _ inf_le_left _).symm.trans
        (e.trans (morphismRestrict_homOfLE_assoc (D.map q) _ _ inf_le_right _))
  refine ⟨l, G, Scheme.hom_ext_of_isOpenCover (hq.comap (c.π.app l).base.hom) fun k ↦ ?_,
    Scheme.hom_ext_of_isOpenCover hq fun k ↦ ?_⟩
  · have hle : c.π.app l ⁻¹ᵁ D.map q ⁻¹ᵁ W k ≤ c.π.app i ⁻¹ᵁ W k := by
      rw [← Scheme.Hom.comp_preimage, c.w]
    have e : c.π.app l ∣_ (D.map q ⁻¹ᵁ W k) ≫ D.map q ∣_ W k =
        c.pt.homOfLE hle ≫ c.π.app i ∣_ W k := by
      simp [← cancel_mono (W k).ι]
    have e' := (c.π.app l ∣_ (D.map q ⁻¹ᵁ W k)) ≫= hG k
    rw [reassoc_of% e, hga k, Scheme.homOfLE_ι_assoc, morphismRestrict_ι_assoc] at e'
    exact e'
  · rw [reassoc_of% hG k, hg k, morphismRestrict_ι_assoc, t.naturality]
    simp

omit [Fact p.Prime] [IsCofiltered I] [∀ i, CompactSpace (D.obj i)] hc ha hD
  [∀ i, QuasiSeparatedSpace (D.obj i)]
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] in
/-- A morphism on an open of the stage `j` inducing `a` on the limit restricts to one at every later
stage. -/
private theorem exists_morphismRestrict_comp_eq_of_hom {i j l : I} {W : (D.obj i).Opens}
    {h : j ⟶ i} {g : (D.map h ⁻¹ᵁ W).toScheme ⟶ X} (hg : g ≫ f = (D.map h ⁻¹ᵁ W).ι ≫ t.app j)
    (hga : c.π.app j ∣_ (D.map h ⁻¹ᵁ W) ≫ g = (c.π.app j ⁻¹ᵁ D.map h ⁻¹ᵁ W).ι ≫ a)
    (e : l ⟶ j) {q : l ⟶ i} (hq : e ≫ h = q) :
    ∃ g' : (D.map q ⁻¹ᵁ W).toScheme ⟶ X, g' ≫ f = (D.map q ⁻¹ᵁ W).ι ≫ t.app l ∧
      c.π.app l ∣_ (D.map q ⁻¹ᵁ W) ≫ g' = (c.π.app l ⁻¹ᵁ D.map q ⁻¹ᵁ W).ι ≫ a := by
  subst hq
  have hle : D.map (e ≫ h) ⁻¹ᵁ W ≤ D.map e ⁻¹ᵁ (D.map h ⁻¹ᵁ W) := by
    rw [Functor.map_comp, Scheme.Hom.comp_preimage]
  have hle' : c.π.app l ⁻¹ᵁ D.map (e ≫ h) ⁻¹ᵁ W ≤ c.π.app j ⁻¹ᵁ D.map h ⁻¹ᵁ W := by
    simp only [← Scheme.Hom.comp_preimage, c.w, le_refl]
  refine ⟨(D.map e).resLE _ _ hle ≫ g, ?_, ?_⟩
  · rw [Category.assoc, hg, Scheme.Hom.resLE_comp_ι_assoc, t.naturality]
    simp
  · have hr : c.π.app l ∣_ (D.map (e ≫ h) ⁻¹ᵁ W) ≫ (D.map e).resLE _ _ hle =
        c.pt.homOfLE hle' ≫ c.π.app j ∣_ (D.map h ⁻¹ᵁ W) := by
      simp [← cancel_mono (D.map h ⁻¹ᵁ W).ι]
    rw [reassoc_of% hr, hga, Scheme.homOfLE_ι_assoc]

/-- **Existence of the descent of a morphism.** Let `f : X ⟶ Y` be locally perfectly finitely
presented with `X` over `𝔽_p`, and let `D` be a cofiltered system of perfect quasi-compact
quasi-separated schemes over `Y` with affine transition maps. Every morphism over `Y` from the limit
of `D` to `X` factors through a member of `D`. Bhatt–Scholze 2017, Proposition 3.11 (iii),
surjectivity. -/
theorem LocallyPerfectlyFinitelyPresented.exists_π_app_comp_eq (hX : (p : Γ(X, ⊤)) = 0)
    [LocallyPerfectlyFinitelyPresented p f] :
    ∃ (i : I) (g : D.obj i ⟶ X), c.π.app i ≫ g = a ∧ g ≫ f = t.app i := by
  -- Around every point, `a` maps an affine open of the limit into an open of `X` with a model.
  have hloc (y : c.pt) : ∃ (U : c.pt.Opens) (V : X.Opens) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Y)
      (π : V.toScheme ⟶ X₀), y ∈ U ∧ IsAffineOpen U ∧ U ≤ a ⁻¹ᵁ V ∧
        LocallyOfFinitePresentation f₀ ∧ IsUniversalHomeomorphism π ∧ π ≫ f₀ = V.ι ≫ f := by
    obtain ⟨V, hxV, -, X₀, f₀, π, h₁, h₂, hπ⟩ :=
      exists_model (f := f) hX (Opens.mem_top (a y))
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ a ⁻¹ᵁ V from hxV)
    exact ⟨U, V, X₀, f₀, π, hyU, hU, hUV, h₁, h₂, hπ⟩
  choose U V X₀ f₀ π hyU hU hUV _ _ hπ using hloc
  -- Finitely many of these affine opens come from an affine open cover `W` of a stage.
  obtain ⟨i, s, W, hW, hWU⟩ := Scheme.exists_isOpenCover_and_isAffine D c hc U
    (top_le_iff.1 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hyU y⟩) hU
  -- On each of them `a` extends to a later stage, which may be chosen independent of the open.
  choose j h g hg hga using fun k : s ↦ exists_morphismRestrict_comp_eq_of_model
    (p := p) hc t ha
    (hπ k) (hWU k).1.isCompact ((hWU k).2.symm.trans_le (hUV k))
  obtain ⟨l, q, e, he⟩ := IsCofiltered.wideCospan h
  choose g' hg' hga' using fun k : s ↦
    exists_morphismRestrict_comp_eq_of_hom t (hg k) (hga k) (e k) (he k)
  exact exists_π_app_comp_eq_of_isOpenCover hc t hX _ (hW.comap (D.map q).base.hom)
    (fun k ↦ ((hWU k).1.preimage (D.map q)).isCompact) g' hg' hga'

end Existence

end AlgebraicGeometry
