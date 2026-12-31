/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Towers in a bicategory

Let `R n : C (n + 1) ⟶ C n` be a tower of 1-morphisms in a bicategory. A cone over the tower with
point `K` consists of 1-morphisms `K ⟶ C n` which are compatible up to specified 2-isomorphisms. We
say that a cone with point `P` is a *weak limit at `K`* if every cone with point `K` is equivalent
to the restriction of the given one along a 1-morphism `K ⟶ P`, and if this 1-morphism is unique up
to isomorphism. The notion is relative to a class of 1-morphisms. Dually, there are cocones over a
sequence `L n : C n ⟶ C (n + 1)`.

The main result is that passage to adjoints exchanges both notions: if `P` is a cocone over the
sequence `L n` whose 1-morphisms are left adjoints, and if it has the universal property with
respect to cocones of left adjoints with point `M`, then the right adjoints form a cone over the
sequence of right adjoints of the `L n`, which has the universal property with respect to cones of
right adjoints with point `M`.

In the homotopy bicategory of quasicategories, the coherent limit of a tower is a weak limit at
every object.

## Main definitions and results

* `CategoryTheory.Bicategory.TowerCone`, `CategoryTheory.Bicategory.TowerCocone`: cones over a tower
  and cocones over a sequence.
* `CategoryTheory.Bicategory.TowerCone.Equivalent`: equivalence of cones with the same point.
* `CategoryTheory.Bicategory.TowerCone.IsWeakLimitAt`,
  `CategoryTheory.Bicategory.TowerCocone.IsWeakColimitAt`: the universal properties at an object.
* `CategoryTheory.Bicategory.TowerCocone.mate`: the cone of right adjoints.
* `CategoryTheory.Bicategory.TowerCocone.IsWeakColimitAt.mate`: universal properties are exchanged.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {C : ℕ → B}

/-- A cone over a tower of 1-morphisms, commuting up to specified 2-isomorphisms. -/
structure TowerCone (R : ∀ n, C (n + 1) ⟶ C n) (K : B) where
  /-- The projections. -/
  π (n : ℕ) : K ⟶ C n
  /-- The compatibility of the projections with the tower. -/
  iso (n : ℕ) : π (n + 1) ≫ R n ≅ π n

/-- A cocone over a sequence of 1-morphisms, commuting up to specified 2-isomorphisms. -/
structure TowerCocone (L : ∀ n, C n ⟶ C (n + 1)) (M : B) where
  /-- The inclusions. -/
  ι (n : ℕ) : C n ⟶ M
  /-- The compatibility of the inclusions with the sequence. -/
  iso (n : ℕ) : L n ≫ ι (n + 1) ≅ ι n

namespace TowerCone

variable {R : ∀ n, C (n + 1) ⟶ C n} {K P : B}

/-- Two cones with the same point are equivalent if their projections are isomorphic, compatibly
with the tower. -/
@[expose]
def Equivalent (c d : TowerCone R K) : Prop :=
  ∃ θ : ∀ n, c.π n ≅ d.π n,
    ∀ n, (θ (n + 1)).hom ▷ R n ≫ (d.iso n).hom = (c.iso n).hom ≫ (θ n).hom

lemma Equivalent.refl (c : TowerCone R K) : c.Equivalent c :=
  ⟨fun _ ↦ Iso.refl _, fun _ ↦ by simp⟩

lemma Equivalent.symm {c d : TowerCone R K} (h : c.Equivalent d) : d.Equivalent c := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun n ↦ (θ n).symm, fun n ↦ ?_⟩
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi ((θ (n + 1)).hom ▷ R n), ← Category.assoc,
    ← Category.assoc, hθ, ← comp_whiskerRight]
  simp

lemma Equivalent.trans {c d e : TowerCone R K} (h : c.Equivalent d) (h' : d.Equivalent e) :
    c.Equivalent e := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨fun n ↦ θ n ≪≫ θ' n, fun n ↦ by simp [hθ', reassoc_of% (hθ n)]⟩

/-- Restriction of a cone along a 1-morphism. -/
@[expose, simps]
def precomp (c : TowerCone R P) (f : K ⟶ P) : TowerCone R K where
  π n := f ≫ c.π n
  iso n := α_ _ _ _ ≪≫ whiskerLeftIso f (c.iso n)

lemma Equivalent.precomp {c d : TowerCone R P} (h : c.Equivalent d) (f : K ⟶ P) :
    (c.precomp f).Equivalent (d.precomp f) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun n ↦ whiskerLeftIso f (θ n), fun n ↦ ?_⟩
  have := congrArg (f ◁ ·) (hθ n)
  simp only [whiskerLeft_comp] at this
  change (f ◁ (θ (n + 1)).hom) ▷ R n ≫ (α_ f (d.π (n + 1)) (R n)).hom ≫ f ◁ (d.iso n).hom =
    ((α_ f (c.π (n + 1)) (R n)).hom ≫ f ◁ (c.iso n).hom) ≫ f ◁ (θ n).hom
  rw [associator_naturality_middle_assoc, this, Category.assoc]

lemma precomp_equivalent_of_iso (c : TowerCone R P) {f g : K ⟶ P} (e : f ≅ g) :
    (c.precomp f).Equivalent (c.precomp g) :=
  ⟨fun n ↦ whiskerRightIso e (c.π n), fun n ↦ by
    change e.hom ▷ c.π (n + 1) ▷ R n ≫ (α_ g (c.π (n + 1)) (R n)).hom ≫ g ◁ (c.iso n).hom =
      ((α_ f (c.π (n + 1)) (R n)).hom ≫ f ◁ (c.iso n).hom) ≫ e.hom ▷ c.π n
    rw [associator_naturality_left_assoc, Category.assoc, whisker_exchange]⟩

lemma precomp_comp_equivalent {K' : B} (c : TowerCone R P) (f : K' ⟶ K) (g : K ⟶ P) :
    (c.precomp (f ≫ g)).Equivalent ((c.precomp g).precomp f) :=
  ⟨fun n ↦ α_ _ _ _, fun n ↦ by simp [precomp]⟩

/-- Let `Q` be a class of 1-morphisms out of `K`. A cone is a weak limit at `K` with respect to `Q`
if every cone with point `K` whose projections are in `Q` is a restriction of the given one along a
1-morphism in `Q`, which is unique up to isomorphism. -/
structure IsWeakLimitAt (c : TowerCone R P) (Q : ∀ ⦃X : B⦄, (K ⟶ X) → Prop) : Prop where
  exists_lift (d : TowerCone R K) (hd : ∀ n, Q (d.π n)) :
    ∃ f : K ⟶ P, Q f ∧ (c.precomp f).Equivalent d
  nonempty_iso (f g : K ⟶ P) (hf : Q f) (hg : Q g)
    (h : (c.precomp f).Equivalent (c.precomp g)) : Nonempty (f ≅ g)

/-- Let `c` and `d` be weak limits at `K`, and let `f` be a comparison of `c` with `d`. Then `f`
induces a bijection on isomorphism classes of 1-morphisms out of `K`. -/
theorem IsWeakLimitAt.exists_iso_comp {Q : B} {c : TowerCone R P} {d : TowerCone R Q}
    (hc : c.IsWeakLimitAt fun X (_ : K ⟶ X) ↦ True) (hd : d.IsWeakLimitAt fun X (_ : K ⟶ X) ↦ True)
    {f : P ⟶ Q} (hf : (d.precomp f).Equivalent c) (g : K ⟶ Q) :
    ∃ h : K ⟶ P, Nonempty (h ≫ f ≅ g) := by
  obtain ⟨h, -, hh⟩ := hc.exists_lift (d.precomp g) fun _ ↦ trivial
  exact ⟨h, hd.nonempty_iso _ _ trivial trivial
    ((d.precomp_comp_equivalent h f).trans ((hf.precomp h).trans hh))⟩

/-- A comparison of two weak limits at `K` is injective on isomorphism classes of 1-morphisms out of
`K`. -/
theorem IsWeakLimitAt.nonempty_iso_of_comp {Q : B} {c : TowerCone R P} {d : TowerCone R Q}
    (hc : c.IsWeakLimitAt fun X (_ : K ⟶ X) ↦ True) {f : P ⟶ Q}
    (hf : (d.precomp f).Equivalent c) {g h : K ⟶ P}
    (e : g ≫ f ≅ h ≫ f) : Nonempty (g ≅ h) :=
  hc.nonempty_iso _ _ trivial trivial
    (((hf.precomp g).symm.trans (d.precomp_comp_equivalent g f).symm).trans
    ((d.precomp_equivalent_of_iso e).trans
      ((d.precomp_comp_equivalent h f).trans (hf.precomp h))))

end TowerCone

namespace TowerCocone

variable {L : ∀ n, C n ⟶ C (n + 1)} {M P : B}

/-- Two cocones with the same point are equivalent if their inclusions are isomorphic, compatibly
with the sequence. -/
@[expose]
def Equivalent (c d : TowerCocone L M) : Prop :=
  ∃ θ : ∀ n, c.ι n ≅ d.ι n,
    ∀ n, L n ◁ (θ (n + 1)).hom ≫ (d.iso n).hom = (c.iso n).hom ≫ (θ n).hom

/-- Composition of a cocone with a 1-morphism. -/
@[expose, simps]
def postcomp (c : TowerCocone L P) (f : P ⟶ M) : TowerCocone L M where
  ι n := c.ι n ≫ f
  iso n := (α_ _ _ _).symm ≪≫ whiskerRightIso (c.iso n) f

lemma Equivalent.symm {c d : TowerCocone L M} (h : c.Equivalent d) : d.Equivalent c := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun n ↦ (θ n).symm, fun n ↦ ?_⟩
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi (L n ◁ (θ (n + 1)).hom), ← Category.assoc,
    ← Category.assoc, hθ, ← whiskerLeft_comp]
  simp

lemma Equivalent.trans {c d e : TowerCocone L M} (h : c.Equivalent d) (h' : d.Equivalent e) :
    c.Equivalent e := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  exact ⟨fun n ↦ θ n ≪≫ θ' n, fun n ↦ by simp [hθ', reassoc_of% (hθ n)]⟩

lemma Equivalent.postcomp {c d : TowerCocone L P} (h : c.Equivalent d) (f : P ⟶ M) :
    (c.postcomp f).Equivalent (d.postcomp f) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun n ↦ whiskerRightIso (θ n) f, fun n ↦ ?_⟩
  have := congrArg (· ▷ f) (hθ n)
  simp only [comp_whiskerRight] at this
  change L n ◁ (θ (n + 1)).hom ▷ f ≫ (α_ _ _ f).inv ≫ (d.iso n).hom ▷ f =
    ((α_ _ _ f).inv ≫ (c.iso n).hom ▷ f) ≫ (θ n).hom ▷ f
  rw [associator_inv_naturality_middle_assoc, this, Category.assoc]

lemma postcomp_equivalent_of_iso (c : TowerCocone L P) {f g : P ⟶ M} (e : f ≅ g) :
    (c.postcomp f).Equivalent (c.postcomp g) :=
  ⟨fun n ↦ whiskerLeftIso (c.ι n) e, fun n ↦ by
    change L n ◁ c.ι (n + 1) ◁ e.hom ≫ (α_ _ _ g).inv ≫ (c.iso n).hom ▷ g =
      ((α_ _ _ f).inv ≫ (c.iso n).hom ▷ f) ≫ c.ι n ◁ e.hom
    rw [associator_inv_naturality_right_assoc, Category.assoc, whisker_exchange]⟩

lemma postcomp_comp_equivalent {M' : B} (c : TowerCocone L P) (f : P ⟶ M) (g : M ⟶ M') :
    (c.postcomp (f ≫ g)).Equivalent ((c.postcomp f).postcomp g) :=
  ⟨fun n ↦ (α_ _ _ _).symm, fun n ↦ by simp [postcomp]⟩

/-- Let `Q` be a class of 1-morphisms to `M`. A cocone is a weak colimit at `M` with respect to `Q`
if every cocone with point `M` whose inclusions are in `Q` is the composite of the given one with a
1-morphism in `Q`, which is unique up to isomorphism. -/
structure IsWeakColimitAt (c : TowerCocone L P) (Q : ∀ ⦃X : B⦄, (X ⟶ M) → Prop) : Prop where
  exists_desc (d : TowerCocone L M) (hd : ∀ n, Q (d.ι n)) :
    ∃ f : P ⟶ M, Q f ∧ (c.postcomp f).Equivalent d
  nonempty_iso (f g : P ⟶ M) (hf : Q f) (hg : Q g)
    (h : (c.postcomp f).Equivalent (c.postcomp g)) : Nonempty (f ≅ g)

variable {R : ∀ n, C (n + 1) ⟶ C n} (adj : ∀ n, L n ⊣ R n)

/-- The right adjoints of the 1-morphisms of a cocone form a cone. -/
@[expose, simps]
def mate (c : TowerCocone L M) {p : ∀ n, M ⟶ C n} (a : ∀ n, c.ι n ⊣ p n) : TowerCone R M where
  π := p
  iso n := conjugateIsoEquiv ((adj n).comp (a (n + 1))) (a n) (c.iso n).symm

/-- The left adjoints of the 1-morphisms of a cone form a cocone. -/
@[expose, simps]
def comate (d : TowerCone R M) {l : ∀ n, C n ⟶ M} (b : ∀ n, l n ⊣ d.π n) : TowerCocone L M where
  ι := l
  iso n := ((conjugateIsoEquiv ((adj n).comp (b (n + 1))) (b n)).symm (d.iso n)).symm

lemma comate_mate (d : TowerCone R M) {l : ∀ n, C n ⟶ M} (b : ∀ n, l n ⊣ d.π n) :
    (comate adj d b).mate adj b = d :=
  congrArg (TowerCone.mk _) (funext fun n ↦
    (conjugateIsoEquiv ((adj n).comp (b (n + 1))) (b n)).apply_symm_apply (d.iso n))

/-- Equivalent cocones have equivalent cones of right adjoints, and conversely. -/
theorem equivalent_mate_iff {c d : TowerCocone L M} {p q : ∀ n, M ⟶ C n}
    (a : ∀ n, c.ι n ⊣ p n) (b : ∀ n, d.ι n ⊣ q n) :
    (c.mate adj a).Equivalent (d.mate adj b) ↔ c.Equivalent d := by
  have key (n : ℕ) (s : c.ι n ≅ d.ι n) (t : c.ι (n + 1) ≅ d.ι (n + 1)) {s' t'}
      (hs : conjugateIsoEquiv (a n) (b n) s.symm = s')
      (ht : conjugateIsoEquiv (a (n + 1)) (b (n + 1)) t.symm = t') :
      t'.hom ▷ R n ≫
          (conjugateIsoEquiv ((adj n).comp (b (n + 1))) (b n) (d.iso n).symm).hom =
        (conjugateIsoEquiv ((adj n).comp (a (n + 1))) (a n) (c.iso n).symm).hom ≫ s'.hom ↔
      L n ◁ t.hom ≫ (d.iso n).hom = (c.iso n).hom ≫ s.hom := by
    subst hs ht
    simp only [conjugateIsoEquiv_apply_hom, Iso.symm_hom]
    rw [← conjugateEquiv_whiskerLeft _ _ (b (n + 1)), conjugateEquiv_comp, conjugateEquiv_comp,
      (conjugateEquiv _ _).injective.eq_iff, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← cancel_mono s.inv, Category.assoc, ← h, ← whiskerLeft_comp_assoc]
      simp
    · rw [← cancel_mono s.hom, Category.assoc, Category.assoc, ← h, ← whiskerLeft_comp_assoc]
      simp
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨fun n ↦ ((conjugateIsoEquiv (a n) (b n)).symm (θ n)).symm, fun n ↦ ?_⟩,
    fun ⟨θ, hθ⟩ ↦ ⟨fun n ↦ conjugateIsoEquiv (a n) (b n) (θ n).symm,
      fun n ↦ (key n _ _ rfl rfl).2 (hθ n)⟩⟩
  exact (key n _ _ (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)).1 (hθ n)

/-- The cone of right adjoints of a composite cocone is a restriction. -/
lemma mate_postcomp (c : TowerCocone L P) {p : ∀ n, P ⟶ C n} (a : ∀ n, c.ι n ⊣ p n) {f : P ⟶ M}
    {g : M ⟶ P} (b : f ⊣ g) :
    (c.postcomp f).mate adj (fun n ↦ (a n).comp b) = (c.mate adj a).precomp g := by
  refine congrArg (TowerCone.mk _) (funext fun n ↦ Iso.ext ?_)
  have h : ((α_ (L n) (c.ι (n + 1)) f).symm ≪≫ whiskerRightIso (c.iso n) f).symm.hom =
      (c.iso n).symm.hom ▷ f ≫ (α_ _ _ _).hom := by simp
  refine (congrArg (conjugateEquiv ((adj n).comp ((a (n + 1)).comp b)) ((a n).comp b)) h).trans ?_
  rw [← conjugateEquiv_comp _ (((adj n).comp (a (n + 1))).comp b), conjugateEquiv_associator_hom,
    conjugateEquiv_whiskerRight]
  rfl

/-- **Passage to adjoints for towers.** If a cocone of left adjoints is a weak colimit at `M` with
respect to left adjoints, then the cone of right adjoints is a weak limit at `M` with respect to
right adjoints. -/
theorem IsWeakColimitAt.mate {c : TowerCocone L P}
    (hc : c.IsWeakColimitAt fun X (f : X ⟶ M) ↦ IsLeftAdjoint f)
    {p : ∀ n, P ⟶ C n} (a : ∀ n, c.ι n ⊣ p n) :
    (c.mate adj a).IsWeakLimitAt fun X (f : M ⟶ X) ↦ IsRightAdjoint f where
  exists_lift d hd := by
    obtain ⟨l, ⟨b⟩⟩ : ∃ l : ∀ n, C n ⟶ M, Nonempty (∀ n, l n ⊣ d.π n) :=
      ⟨fun n ↦ (hd n).nonempty.some.left, ⟨fun n ↦ (hd n).nonempty.some.adj⟩⟩
    obtain ⟨f, ⟨⟨g, bf⟩⟩, h⟩ := hc.exists_desc (comate adj d b) fun n ↦ .mk (b n)
    refine ⟨g, .mk bf, ?_⟩
    have h' := (equivalent_mate_iff adj (fun n ↦ (a n).comp bf) b).2 h
    exact (congrArg₂ TowerCone.Equivalent (mate_postcomp adj c a bf) (comate_mate adj d b)).mp h'
  nonempty_iso f g hf hg h := by
    obtain ⟨f', bf⟩ := hf.nonempty.some
    obtain ⟨g', bg⟩ := hg.nonempty.some
    have h' := (congrArg₂ TowerCone.Equivalent (mate_postcomp adj c a bf)
      (mate_postcomp adj c a bg)).mpr h
    obtain ⟨e⟩ := hc.nonempty_iso f' g' (.mk bf) (.mk bg) ((equivalent_mate_iff adj _ _).1 h')
    exact ⟨conjugateIsoEquiv bf bg e.symm⟩

end TowerCocone

end CategoryTheory.Bicategory

end
