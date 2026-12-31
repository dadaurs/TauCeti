/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Tower.Basic
import TauCeti.CategoryTheory.Bicategory.Adjunction.Transport

/-!
# Transport of universal properties of towers

Let `j : X ⟶ Y` be a 1-morphism in a bicategory, and let `Q` and `Q'` be classes of 1-morphisms from
`X` to `M` and from `Y` to `M`. We say that `j` is *`M`-universal* if composition with `j` is an
equivalence from the category of 1-morphisms `Y ⟶ M` in `Q'` to the category of 1-morphisms
`X ⟶ M` in `Q`. An example is the inclusion of the compact objects into a compactly generated
category, for left adjoint functors and functors that preserve finite colimits.

We show that universal properties of cocones over sequences and of cones over towers can be
transported along such 1-morphisms.

## Main definitions and results

* `CategoryTheory.Bicategory.IsPrecompEquivalence`: composition with a 1-morphism is an equivalence.
* `CategoryTheory.Bicategory.TowerCocone.IsWeakColimitAt.of_isPrecompEquivalence`: transport for
  cocones.
* `CategoryTheory.Bicategory.TowerCone.IsWeakLimitAt.of_isPrecompEquivalence`: transport for cones.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- Composition with `j : X ⟶ Y` is an equivalence from the category of 1-morphisms `Y ⟶ M`
satisfying `Q'` to the category of 1-morphisms `X ⟶ M` satisfying `Q`. -/
structure IsPrecompEquivalence {X Y M : B} (j : X ⟶ Y) (Q' : (Y ⟶ M) → Prop) (Q : (X ⟶ M) → Prop) :
    Prop where
  comp (f : Y ⟶ M) (hf : Q' f) : Q (j ≫ f)
  exists_iso (g : X ⟶ M) (hg : Q g) : ∃ f, Q' f ∧ Nonempty (j ≫ f ≅ g)
  bijective {f g : Y ⟶ M} (hf : Q' f) (hg : Q' g) :
    Function.Bijective fun η : f ⟶ g ↦ j ◁ η

private def conjCounit {X Y M : B} {p : X ⟶ Y} {q : Y ⟶ X} (c : q ≫ p ≅ 𝟙 Y) {f g : Y ⟶ M}
    (ξ : q ≫ p ≫ f ⟶ q ≫ p ≫ g) : f ⟶ g :=
  ((λ_ f).inv ≫ c.inv ▷ f ≫ (α_ _ _ _).hom) ≫ ξ ≫ (α_ _ _ _).inv ≫ c.hom ▷ g ≫ (λ_ g).hom

private lemma conjCounit_injective {X Y M : B} {p : X ⟶ Y} {q : Y ⟶ X} (c : q ≫ p ≅ 𝟙 Y)
    {f g : Y ⟶ M} : Function.Injective (conjCounit c (f := f) (g := g)) := fun _ _ h ↦
  (cancel_mono _).1 ((cancel_epi _).1 h)

private lemma conjCounit_whiskerLeft {X Y M : B} {p : X ⟶ Y} {q : Y ⟶ X} (c : q ≫ p ≅ 𝟙 Y)
    {f g : Y ⟶ M} (η : f ⟶ g) : conjCounit c (q ◁ p ◁ η) = η := by
  simp only [conjCounit, Category.assoc]
  rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
  simp

private lemma whiskerLeft_injective {X Y M : B} {p : X ⟶ Y} {q : Y ⟶ X} (c : q ≫ p ≅ 𝟙 Y)
    {f g : Y ⟶ M} : Function.Injective fun η : f ⟶ g ↦ p ◁ η := fun a b h ↦ by
  rw [← conjCounit_whiskerLeft c a, ← conjCounit_whiskerLeft c b]
  exact congrArg (fun d ↦ conjCounit c (q ◁ d)) h

/-- Composition with an equivalence. -/
lemma Equivalence.isPrecompEquivalence {X Y M : B} (e : X ≌ Y) {Q' : (Y ⟶ M) → Prop}
    {Q : (X ⟶ M) → Prop} (hQ' : ∀ f, Q' f ↔ Q (e.hom ≫ f))
    (hQ : ∀ {f g : X ⟶ M}, (f ≅ g) → Q f → Q g) : IsPrecompEquivalence e.hom Q' Q where
  comp f hf := (hQ' f).1 hf
  exists_iso g hg := by
    let i : e.hom ≫ e.inv ≫ g ≅ g := (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm g ≪≫ λ_ g
    exact ⟨e.inv ≫ g, (hQ' _).2 (hQ i.symm hg), ⟨i⟩⟩
  bijective {f g} _ _ := ⟨whiskerLeft_injective e.counit, fun ζ ↦
    ⟨conjCounit e.counit (e.inv ◁ ζ), whiskerLeft_injective e.unit.symm
      (conjCounit_injective e.counit (conjCounit_whiskerLeft e.counit _))⟩⟩

/-- Composition with an equivalence preserves and reflects left adjoints. -/
theorem Equivalence.isLeftAdjoint_comp_iff {X Y Z : B} (e : X ≌ Y) (f : Y ⟶ Z) :
    IsLeftAdjoint (e.hom ≫ f) ↔ IsLeftAdjoint f :=
  ⟨fun _ ↦ (isLeftAdjoint_iff_of_iso ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit f ≪≫ λ_ f)).1
    (.mk (e.symm.adj.comp (Adjunction.ofIsLeftAdjoint (e.hom ≫ f)))),
    fun _ ↦ .mk (e.adj.comp (Adjunction.ofIsLeftAdjoint f))⟩

/-- Composition with an equivalence, for 1-morphisms with a right adjoint. -/
lemma Equivalence.isPrecompEquivalence_isLeftAdjoint {X Y M : B} (e : X ≌ Y) :
    IsPrecompEquivalence e.hom (fun f : Y ⟶ M ↦ IsLeftAdjoint f) fun f ↦ IsLeftAdjoint f :=
  e.isPrecompEquivalence (fun f ↦ (e.isLeftAdjoint_comp_iff f).symm)
    fun i ↦ (isLeftAdjoint_iff_of_iso i).1

namespace IsPrecompEquivalence

/-- Composition of 1-morphisms with this property. -/
lemma trans {X Y Z M : B} {j : X ⟶ Y} {k : Y ⟶ Z} {Q'' : (Z ⟶ M) → Prop} {Q' : (Y ⟶ M) → Prop}
    {Q : (X ⟶ M) → Prop} (h : IsPrecompEquivalence j Q' Q) (h' : IsPrecompEquivalence k Q'' Q')
    (hQ : ∀ {f g : X ⟶ M}, (f ≅ g) → Q f → Q g) : IsPrecompEquivalence (j ≫ k) Q'' Q where
  comp f hf := hQ (α_ _ _ _).symm (h.comp _ (h'.comp f hf))
  exists_iso g hg := by
    obtain ⟨g', hg', ⟨e⟩⟩ := h.exists_iso g hg
    obtain ⟨f, hf, ⟨e'⟩⟩ := h'.exists_iso g' hg'
    exact ⟨f, hf, ⟨α_ _ _ _ ≪≫ whiskerLeftIso j e' ≪≫ e⟩⟩
  bijective {f g} hf hg := by
    have : (fun η : f ⟶ g ↦ (j ≫ k) ◁ η) = (fun η : j ≫ k ≫ f ⟶ j ≫ k ≫ g ↦
        (α_ _ _ _).hom ≫ η ≫ (α_ _ _ _).inv) ∘ (fun η ↦ j ◁ η) ∘ fun η ↦ k ◁ η := by
      ext η
      simp
    rw [this]
    refine .comp ⟨fun a b h ↦ ?_, fun a ↦ ⟨(α_ _ _ _).inv ≫ a ≫ (α_ _ _ _).hom, by simp⟩⟩
      ((h.bijective (h'.comp f hf) (h'.comp g hg)).comp (h'.bijective hf hg))
    simpa using h

variable {X Y M : B} {j : X ⟶ Y} {Q' : (Y ⟶ M) → Prop} {Q : (X ⟶ M) → Prop}

lemma exists_iso_eq (h : IsPrecompEquivalence j Q' Q) {f g : Y ⟶ M} (hf : Q' f) (hg : Q' g)
    (e : j ≫ f ≅ j ≫ g) : ∃ e' : f ≅ g, j ◁ e'.hom = e.hom := by
  obtain ⟨a, ha⟩ := (h.bijective hf hg).2 e.hom
  obtain ⟨b, hb⟩ := (h.bijective hg hf).2 e.inv
  dsimp only at ha hb
  exact ⟨⟨a, b, (h.bijective hf hf).1 (by simp [ha, hb]),
    (h.bijective hg hg).1 (by simp [ha, hb])⟩, ha⟩

end IsPrecompEquivalence

variable {C : ℕ → B}

namespace TowerCocone

variable {A : ℕ → B} {ℓ : ∀ n, A n ⟶ A (n + 1)} {L : ∀ n, C n ⟶ C (n + 1)} {j : ∀ n, A n ⟶ C n}
  (s : ∀ n, ℓ n ≫ j (n + 1) ≅ j n ≫ L n) {D P M : B}

/-- Restriction of a cocone along a morphism of sequences. -/
@[expose, simps]
def restrict (c : TowerCocone L M) : TowerCocone ℓ M where
  ι n := j n ≫ c.ι n
  iso n := (α_ _ _ _).symm ≪≫ whiskerRightIso (s n) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso (j n) (c.iso n)

lemma restrict_postcomp_equivalent (c : TowerCocone L P) (f : P ⟶ M) :
    ((c.postcomp f).restrict s).Equivalent ((c.restrict s).postcomp f) :=
  ⟨fun n ↦ (α_ _ _ _).symm, fun n ↦ by simp [postcomp, restrict]⟩

variable {Q : ∀ ⦃X : B⦄, (X ⟶ M) → Prop} {Q' : ∀ ⦃X : B⦄, (X ⟶ M) → Prop}

lemma equivalent_of_restrict (hj : ∀ n, IsPrecompEquivalence (j n) (Q' (X := C n)) (Q (X := A n)))
    {c d : TowerCocone L M} (hc : ∀ n, Q' (c.ι n)) (hd : ∀ n, Q' (d.ι n))
    (h : (c.restrict s).Equivalent (d.restrict s)) : c.Equivalent d := by
  obtain ⟨θ, hθ⟩ := h
  choose θ' hθ' using fun n ↦ (hj n).exists_iso_eq (hc n) (hd n) (θ n)
  refine ⟨θ', fun n ↦ (Iso.inv_comp_eq _).1 (((hj n).bijective (hc n) (hd n)).1 ?_)⟩
  have h := hθ n
  rw [← hθ', ← hθ'] at h
  change ℓ n ◁ j (n + 1) ◁ (θ' (n + 1)).hom ≫ (α_ _ _ _).inv ≫ (s n).hom ▷ d.ι (n + 1) ≫
    (α_ _ _ _).hom ≫ j n ◁ (d.iso n).hom = ((α_ _ _ _).inv ≫ (s n).hom ▷ c.ι (n + 1) ≫
    (α_ _ _ _).hom ≫ j n ◁ (c.iso n).hom) ≫ j n ◁ (θ' n).hom at h
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc] at h
  simp only [Category.assoc, cancel_epi] at h
  simp [h]

lemma exists_restrict_equivalent
    (hj : ∀ n, IsPrecompEquivalence (j n) (Q' (X := C n)) (Q (X := A n)))
    (hL : ∀ n (f : C (n + 1) ⟶ M), Q' f → Q' (L n ≫ f))
    (c : TowerCocone ℓ M) (hc : ∀ n, Q (c.ι n)) :
    ∃ d : TowerCocone L M, (∀ n, Q' (d.ι n)) ∧ (d.restrict s).Equivalent c := by
  choose i hi t using fun n ↦ (hj n).exists_iso _ (hc n)
  replace t n := (t n).some
  choose σ hσ using fun n ↦ (hj n).exists_iso_eq (hL n _ (hi (n + 1))) (hi n)
    ((α_ _ _ _).symm ≪≫ whiskerRightIso (s n).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (ℓ n) (t (n + 1)) ≪≫ c.iso n ≪≫ (t n).symm)
  exact ⟨⟨i, σ⟩, hi, t, fun n ↦ by simp [restrict, hσ]⟩

/-- **Transport of weak colimits.** Let `j n : A n ⟶ C n` be a morphism of sequences, `c` a cocone
over the sequence `A` with point `D`, and `k : D ⟶ P`. Suppose that composition with the `j n` and
with `k` are equivalences for 1-morphisms with target `M` and `P`. Let `d` be a cocone over the
sequence `C` with point `P` whose restriction to `A` is the composite of `c` with `k`. If `c` is a
weak colimit at `M`, then so is `d`. -/
theorem IsWeakColimitAt.of_isPrecompEquivalence {c : TowerCocone ℓ D} (hc : c.IsWeakColimitAt Q)
    (hj : ∀ n, IsPrecompEquivalence (j n) (Q' (X := C n)) (Q (X := A n)))
    {k : D ⟶ P} (hk : IsPrecompEquivalence k (Q' (X := P)) (Q (X := D)))
    {d : TowerCocone L P} (hd : (d.restrict s).Equivalent (c.postcomp k))
    (hd' : ∀ n (f : P ⟶ M), Q' f → Q' (d.ι n ≫ f)) : d.IsWeakColimitAt Q' := by
  have key (f : P ⟶ M) : ((d.postcomp f).restrict s).Equivalent (c.postcomp (k ≫ f)) :=
    (d.restrict_postcomp_equivalent s f).trans
      ((hd.postcomp f).trans (c.postcomp_comp_equivalent k f).symm)
  constructor
  · intro e he
    obtain ⟨g, hg, hge⟩ := hc.exists_desc (e.restrict s) fun n ↦ (hj n).comp _ (he n)
    obtain ⟨f, hf, ⟨φ⟩⟩ := hk.exists_iso g hg
    exact ⟨f, hf, equivalent_of_restrict s hj (fun n ↦ hd' n f hf) he
      ((key f).trans ((c.postcomp_equivalent_of_iso φ).trans hge))⟩
  · rintro f g hf hg ⟨θ, hθ⟩
    have h : ((d.postcomp f).restrict s).Equivalent ((d.postcomp g).restrict s) :=
      ⟨fun n ↦ whiskerLeftIso (j n) (θ n), fun n ↦ by
        have := congrArg (j n ◁ ·) (hθ n)
        simp only [whiskerLeft_comp] at this
        change ℓ n ◁ j (n + 1) ◁ (θ (n + 1)).hom ≫ (α_ _ _ _).inv ≫
          (s n).hom ▷ (d.postcomp g).ι (n + 1) ≫ (α_ _ _ _).hom ≫ j n ◁ ((d.postcomp g).iso n).hom =
          ((α_ _ _ _).inv ≫ (s n).hom ▷ (d.postcomp f).ι (n + 1) ≫ (α_ _ _ _).hom ≫
            j n ◁ ((d.postcomp f).iso n).hom) ≫ j n ◁ (θ n).hom
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, this]
        simp⟩
    obtain ⟨φ⟩ := hc.nonempty_iso (k ≫ f) (k ≫ g) (hk.comp f hf) (hk.comp g hg)
      ((key f).symm.trans (h.trans (key g)))
    obtain ⟨ψ, -⟩ := hk.exists_iso_eq hf hg φ
    exact ⟨ψ⟩

/-- **Weak colimits and equivalences.** Let `k` be a 1-morphism out of the point of a weak colimit,
such that composition with `k` is an equivalence. Then composition with `k` gives a weak colimit. -/
theorem IsWeakColimitAt.postcomp {L : ∀ n, C n ⟶ C (n + 1)} {P P' : B}
    {Q : ∀ ⦃X : B⦄, (X ⟶ M) → Prop} {c : TowerCocone L P} (hc : c.IsWeakColimitAt Q) {k : P ⟶ P'}
    (hk : IsPrecompEquivalence k (Q (X := P')) (Q (X := P))) {c' : TowerCocone L P'}
    (h : (c.postcomp k).Equivalent c') : c'.IsWeakColimitAt Q := by
  have key (f : P' ⟶ M) : (c.postcomp (k ≫ f)).Equivalent (c'.postcomp f) :=
    (c.postcomp_comp_equivalent k f).trans (h.postcomp f)
  refine ⟨fun d hd ↦ ?_, fun f g hf hg h' ↦ ?_⟩
  · obtain ⟨f, hf, hfd⟩ := hc.exists_desc d hd
    obtain ⟨g, hg, ⟨φ⟩⟩ := hk.exists_iso f hf
    exact ⟨g, hg, (key g).symm.trans ((c.postcomp_equivalent_of_iso φ).trans hfd)⟩
  · obtain ⟨φ⟩ := hc.nonempty_iso _ _ (hk.comp f hf) (hk.comp g hg)
      ((key f).trans (h'.trans (key g).symm))
    obtain ⟨ψ, -⟩ := hk.exists_iso_eq hf hg φ
    exact ⟨ψ⟩

/-- Let `c` be a cocone of 1-morphisms with right adjoints, and `e` an equivalence out of its point.
If the restriction of a cone `d` along `e` is the cone of right adjoints of `c`, then `c.ι n ≫ e` is
left adjoint to `d.π n`, compatibly with the 2-morphisms of the cones. -/
theorem exists_postcomp_equivalent_comate {L : ∀ n, C n ⟶ C (n + 1)} {R : ∀ n, C (n + 1) ⟶ C n}
    (adj : ∀ n, L n ⊣ R n) {P P' : B} {c : TowerCocone L P} {p : ∀ n, P ⟶ C n}
    (a : ∀ n, c.ι n ⊣ p n) (e : P ≌ P') {d : TowerCone R P'}
    (hd : (d.precomp e.hom).Equivalent (c.mate adj a)) :
    ∃ b : ∀ n, c.ι n ≫ e.hom ⊣ d.π n, (c.postcomp e.hom).Equivalent (comate adj d b) := by
  obtain ⟨θ, -⟩ := id hd
  let b (n : ℕ) : c.ι n ≫ e.hom ⊣ d.π n := ((a n).comp e.adj).ofIsoRight
    (whiskerLeftIso e.inv (θ n).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit _ ≪≫ λ_ _)
  refine ⟨b, (equivalent_mate_iff adj (c := c.postcomp e.hom) (d := comate adj d b)
    (fun n ↦ (a n).comp e.adj) b).1 ?_⟩
  rw [comate_mate, mate_postcomp]
  exact (hd.symm.precomp e.inv).trans ((d.precomp_comp_equivalent _ _).symm.trans
    ((d.precomp_equivalent_of_iso e.counit).trans
      ⟨fun n ↦ λ_ _, fun n ↦ by simp [TowerCone.precomp]⟩))

end TowerCocone

namespace TowerCone

variable {R : ∀ n, C (n + 1) ⟶ C n} {P K K' : B} {Q : ∀ ⦃X : B⦄, (K ⟶ X) → Prop}
  {Q' : ∀ ⦃X : B⦄, (K' ⟶ X) → Prop}

lemma equivalent_of_precomp {y : K ⟶ K'}
    (hy : ∀ n, IsPrecompEquivalence y (Q' (X := C n)) (Q (X := C n)))
    {c d : TowerCone R K'} (hc : ∀ n, Q' (c.π n)) (hd : ∀ n, Q' (d.π n))
    (h : (c.precomp y).Equivalent (d.precomp y)) : c.Equivalent d := by
  obtain ⟨θ, hθ⟩ := h
  choose θ' hθ' using fun n ↦ (hy n).exists_iso_eq (hc n) (hd n) (θ n)
  refine ⟨θ', fun n ↦ (Iso.inv_comp_eq _).1 (((hy n).bijective (hc n) (hd n)).1 ?_)⟩
  have h := hθ n
  rw [← hθ', ← hθ'] at h
  change (y ◁ (θ' (n + 1)).hom) ▷ R n ≫ (α_ _ _ _).hom ≫ y ◁ (d.iso n).hom =
    ((α_ _ _ _).hom ≫ y ◁ (c.iso n).hom) ≫ y ◁ (θ' n).hom at h
  rw [associator_naturality_middle_assoc] at h
  simp only [Category.assoc, cancel_epi] at h
  simp [h]

/-- **Transport of weak limits.** Let `y : K ⟶ K'` be a 1-morphism such that composition with `y` is
an equivalence for 1-morphisms with target the objects of the tower and the point of the cone `c`.
If `c` is a weak limit at `K'`, then it is a weak limit at `K`. -/
theorem IsWeakLimitAt.of_isPrecompEquivalence {c : TowerCone R P} (hc : c.IsWeakLimitAt Q')
    {y : K ⟶ K'} (hy : ∀ n, IsPrecompEquivalence y (Q' (X := C n)) (Q (X := C n)))
    (hy' : IsPrecompEquivalence y (Q' (X := P)) (Q (X := P)))
    (hR : ∀ n (f : K' ⟶ C (n + 1)), Q' f → Q' (f ≫ R n))
    (hc' : ∀ n (f : K' ⟶ P), Q' f → Q' (f ≫ c.π n)) : c.IsWeakLimitAt Q := by
  constructor
  · intro d hd
    choose i hi t using fun n ↦ (hy n).exists_iso _ (hd n)
    replace t n := (t n).some
    choose σ hσ using fun n ↦ (hy n).exists_iso_eq (hR n _ (hi (n + 1))) (hi n)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (t (n + 1)) _ ≪≫ d.iso n ≪≫ (t n).symm)
    obtain ⟨f, hf, h⟩ := hc.exists_lift ⟨i, σ⟩ hi
    exact ⟨y ≫ f, hy'.comp f hf, (c.precomp_comp_equivalent y f).trans ((h.precomp y).trans
      ⟨t, fun n ↦ by simp [precomp, hσ]⟩)⟩
  · intro f g hf hg h
    obtain ⟨f', hf', ⟨a⟩⟩ := hy'.exists_iso f hf
    obtain ⟨g', hg', ⟨b⟩⟩ := hy'.exists_iso g hg
    have h' : ((c.precomp f').precomp y).Equivalent ((c.precomp g').precomp y) :=
      (c.precomp_comp_equivalent y f').symm.trans ((c.precomp_equivalent_of_iso a).trans
        (h.trans ((c.precomp_equivalent_of_iso b).symm.trans (c.precomp_comp_equivalent y g'))))
    obtain ⟨e⟩ := hc.nonempty_iso f' g' hf' hg'
      (equivalent_of_precomp hy (fun n ↦ hc' n _ hf') (fun n ↦ hc' n _ hg') h')
    exact ⟨a.symm ≪≫ whiskerLeftIso y e ≪≫ b⟩

end TowerCone

end CategoryTheory.Bicategory

end
