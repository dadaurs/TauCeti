/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Preadditive

/-!
# Squares on the double of a retract in a stable quasicategory

Let `A` be a retract of an object `B` of a stable quasicategory, with inclusion `s` and retraction
`r`, and let `N` be the fibre of `r`, so that `B = A ⊕ N`. Suppose that `B` is also the pullback
`B ×_A B` along `r`, that is, that there is a pullback square
```
B --e--> B
|o       |r
v        v
B --r--> A
```
Let `σ` be an endomorphism of `B` under and over `A`, and let `f, g : B ⟶ B` be morphisms with
`e f = 1`, `o f = 1`, `e g = 1` and `o g = σ`. We show that a square
```
A --s--> B
|s       |f
v        v
B --g--> B
```
is a pullback square if and only if `1 - σ` is invertible on `N`
(`SSet.HomotopyCategory.isPullbackSquare_iff_isIso_id_sub`).

In terms of elements, `f` and `g` send `x` and `y` to the pairs `(x, x)` and `(y, σ y)` in
`B ×_A B`. So the cofibre of `g` is `N`, with projection `(x, y) ↦ y - σ x`, and the square is a
pullback square if and only if the map `x ↦ x - σ x` from the cofibre `N` of `s` to the cofibre of
`g` is invertible.

This is used for the condition that defines solid spectra.
-/

public section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory

namespace SSet.HomotopyCategory

variable {C : SSet.{u}} [C.Quasicategory] [C.IsStable]
  {A B X Y Z V K L N O O' P : C.HomotopyCategory}

namespace IsBicartesian

/-- **The splitting lemma for sections.** Let `ι : L ⟶ V` be the fibre of `u : V ⟶ Y`, and let `i`
be a section of `u`. Then `ι` and `i` form a bicartesian square under a zero object, so they exhibit
`V` as the coproduct of `L` and `Y`. -/
theorem of_section {ι : L ⟶ V} {t : L ⟶ O} {u : V ⟶ Y} {z : O ⟶ Y} (h : IsBicartesian ι t u z)
    (hO : IsZero O) {i : Y ⟶ V} (hi : i ≫ u = 𝟙 Y) :
    ∃ (Z : C.HomotopyCategory) (a : Z ⟶ L) (b : Z ⟶ Y), IsZero Z ∧ IsBicartesian a b ι i := by
  obtain ⟨Z, a, b, h'⟩ := exists_of_cospan ι i
  have hp := h'.paste_horiz h.flip
  rw [hi] at hp
  have := hp.isIso_of_isIso
  exact ⟨Z, a, b, hO.of_iso (asIso (a ≫ t)), h'⟩

/-- The fibre of a split epimorphism is a monomorphism. -/
lemma mono_of_section {ι : L ⟶ V} {t : L ⟶ O} {u : V ⟶ Y} {z : O ⟶ Y}
    (h : IsBicartesian ι t u z) (hO : IsZero O) {i : Y ⟶ V} (hi : i ≫ u = 𝟙 Y) : Mono ι := by
  obtain ⟨Z, a, b, hZ, h'⟩ := h.of_section hO hi
  obtain ⟨s, hs, -⟩ := h'.exists_desc (p := 𝟙 L) (q := 0) (hZ.eq_of_src _ _)
  exact ⟨fun x y hxy ↦ by simpa [hs] using congrArg (· ≫ s) hxy⟩

/-- Let `i : Y ⟶ V` have a retraction `u`. The composite of the fibre of `u` and the cofibre of `i`
is an isomorphism. -/
lemma isIso_comp_of_retraction {i : Y ⟶ V} {t : Y ⟶ O} {κ : V ⟶ K} {z : O ⟶ K}
    (h : IsBicartesian i t κ z) (hO : IsZero O) {u : V ⟶ Y} (hu : i ≫ u = 𝟙 Y) {ι : L ⟶ V}
    {t' : L ⟶ O'} {z' : O' ⟶ Y} (h' : IsBicartesian ι t' u z') (hO' : IsZero O') :
    IsIso (ι ≫ κ) := by
  obtain ⟨Z, f, g, hZ, hκ⟩ := h.of_retraction hO hu
  have hp := h'.paste_horiz hκ
  have : IsIso (z' ≫ g) := hO'.isIso hZ _
  exact hp.isIso_of_isIso

/-- Fibres of the same split epimorphism are isomorphic. -/
lemma exists_iso_of_section {ι : L ⟶ V} {t : L ⟶ O} {u : V ⟶ Y} {z : O ⟶ Y}
    (h : IsBicartesian ι t u z) (hO : IsZero O) {ι' : N ⟶ V} {t' : N ⟶ O'} {z' : O' ⟶ Y}
    (h' : IsBicartesian ι' t' u z') (hO' : IsZero O') {i : Y ⟶ V} (hi : i ≫ u = 𝟙 Y) :
    ∃ m : L ≅ N, m.hom ≫ ι' = ι := by
  have := h.mono_of_section hO hi
  have := h'.mono_of_section hO' hi
  have hz : ι ≫ u = 0 := by rw [h.w, hO.eq_of_tgt t 0, zero_comp]
  have hz' : ι' ≫ u = 0 := by rw [h'.w, hO'.eq_of_tgt t' 0, zero_comp]
  obtain ⟨m, hm, -⟩ := h'.exists_lift (p := ι) (q := 0) (by rw [hz, zero_comp])
  obtain ⟨n, hn, -⟩ := h.exists_lift (p := ι') (q := 0) (by rw [hz', zero_comp])
  exact ⟨⟨m, n, by rw [← cancel_mono ι, Category.assoc, hn, hm, Category.id_comp],
    by rw [← cancel_mono ι', Category.assoc, hm, hn, Category.id_comp]⟩, hm⟩

/-- Cofibres of the same split monomorphism are isomorphic. -/
lemma exists_iso_of_retraction {i : Y ⟶ V} {t : Y ⟶ O} {κ : V ⟶ K} {z : O ⟶ K}
    (h : IsBicartesian i t κ z) (hO : IsZero O) {κ' : V ⟶ N} {t' : Y ⟶ O'} {z' : O' ⟶ N}
    (h' : IsBicartesian i t' κ' z') (hO' : IsZero O') {u : V ⟶ Y} (hu : i ≫ u = 𝟙 Y) :
    ∃ m : K ≅ N, κ ≫ m.hom = κ' := by
  have := h.epi_of_retraction hO hu
  have := h'.epi_of_retraction hO' hu
  have hz : i ≫ κ = 0 := by rw [h.w, hO.eq_of_tgt t 0, zero_comp]
  have hz' : i ≫ κ' = 0 := by rw [h'.w, hO'.eq_of_tgt t' 0, zero_comp]
  obtain ⟨m, hm, -⟩ := h.exists_desc (p := κ') (q := 0) (by rw [hz', comp_zero])
  obtain ⟨n, hn, -⟩ := h'.exists_desc (p := κ) (q := 0) (by rw [hz, comp_zero])
  exact ⟨⟨m, n, by rw [← cancel_epi κ, reassoc_of% hm, hn, Category.comp_id],
    by rw [← cancel_epi κ', reassoc_of% hn, hm, Category.comp_id]⟩, hm⟩

end IsBicartesian

open IsBicartesian

/-- **The criterion for the square on the double of a retract**, in the homotopy category. See the
introduction to this module: let `P` be the pullback of `f` and `g`, and let `l : A ⟶ P` be a
morphism with components `s` and `s`. Then `l` is an isomorphism if and only if the endomorphism
`1 - σ` of the fibre `N` of the retraction `r` is invertible. -/
theorem isIso_iff_isIso_id_sub {s : A ⟶ B} {f g : B ⟶ X} {p q : P ⟶ B} {l : A ⟶ P}
    (hP : IsBicartesian p q f g) (hlp : l ≫ p = s) (hlq : l ≫ q = s) {r : B ⟶ A} {e o : X ⟶ B}
    {σ : B ⟶ B} (hsr : s ≫ r = 𝟙 _) (hfe : f ≫ e = 𝟙 _) (hfo : f ≫ o = 𝟙 _) (hge : g ≫ e = 𝟙 _)
    (hgo : g ≫ o = σ) (h : IsBicartesian e o r r) {ι : N ⟶ B} {t : N ⟶ O} {z : O ⟶ A}
    (hN : IsBicartesian ι t r z) (hO : IsZero O) {ν : N ⟶ N} (hν : ν ≫ ι = ι ≫ σ) :
    IsIso l ↔ IsIso (𝟙 N - ν) := by
  -- The cofibres of `s` and of `g`.
  obtain ⟨H, π, zH, hH⟩ := IsBicartesian.exists_of_span s (0 : A ⟶ O)
  obtain ⟨K, κ, zK, hK⟩ := IsBicartesian.exists_of_span g (0 : B ⟶ O)
  have hgκ : g ≫ κ = 0 := by rw [hK.w, zero_comp]
  have hsf : s ≫ f = s ≫ g := by
    simpa only [reassoc_of% hlp, reassoc_of% hlq] using congrArg (l ≫ ·) hP.w
  have := hH.epi_of_retraction hO hsr
  -- The map `c` between them.
  obtain ⟨c, hc, -⟩ := hH.exists_desc (p := f ≫ κ) (q := 0)
    (by rw [reassoc_of% hsf, hgκ, comp_zero, zero_comp])
  have hP' := (hP.flip.paste_horiz hK.flip).flip
  have key : IsIso l ↔ IsIso c := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · have hA : IsBicartesian s (l ≫ q ≫ 0) (f ≫ κ) zK :=
        hP'.of_iso (asIso l).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← hlp])
          (by simp) (by simp) (by simp)
      obtain ⟨m, hm⟩ := hH.exists_iso_of_retraction hO hA hO hsr
      obtain rfl : c = m.hom := by rw [← cancel_epi π, hc, hm]
      infer_instance
    · have hA : IsBicartesian s (0 : A ⟶ O) (f ≫ κ) (zH ≫ c) :=
        hH.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso c) (by simp) (by simp)
          (by simp [hc]) (by simp)
      obtain ⟨Z, f', g', hZ, hπ⟩ := hH.of_retraction hO hsr
      obtain ⟨v, hv, -⟩ := hπ.exists_lift (p := inv c) (q := 0) (hZ.eq_of_tgt _ _)
      have hv' : v ≫ f ≫ κ = 𝟙 K := by rw [← hc, reassoc_of% hv, IsIso.inv_hom_id]
      obtain ⟨m, hm⟩ := hA.exists_iso_of_section hO hP' hO hv'
      have := hP'.mono_of_section hO hv'
      obtain rfl : l = m.hom := by rw [← cancel_mono p, hlp, hm]
      infer_instance
  rw [key]
  -- The isomorphism `d` from the cofibre of `g` to the cofibre of `s`.
  obtain ⟨d, hd, -⟩ := hK.exists_desc (p := o ≫ π - e ≫ σ ≫ π) (q := 0) (by
    rw [Preadditive.comp_sub, reassoc_of% hgo, reassoc_of% hge, sub_self, zero_comp])
  have hdi : IsIso d := by
    obtain ⟨L, ιL, tL, hL⟩ := IsBicartesian.exists_of_cospan e (0 : O ⟶ B)
    obtain ⟨m, hm⟩ := (hL.paste_horiz h.flip).exists_iso_of_section hO hN hO hsr
    have h₁ := hK.isIso_comp_of_retraction hO hge hL hO
    have h₂ := hH.isIso_comp_of_retraction hO hsr hN hO
    have h₃ : (ιL ≫ κ) ≫ d = m.hom ≫ ι ≫ π := by
      rw [Category.assoc, hd, Preadditive.comp_sub, reassoc_of% hL.w, zero_comp, comp_zero,
        sub_zero, reassoc_of% hm]
    rw [← isIso_comp_left_iff (ιL ≫ κ), h₃]
    infer_instance
  have hι := hH.isIso_comp_of_retraction hO hsr hN hO
  have hcd : (ι ≫ π) ≫ c ≫ d = (𝟙 N - ν) ≫ ι ≫ π := by
    rw [Category.assoc, reassoc_of% hc, hd, Preadditive.comp_sub, reassoc_of% hfo,
      reassoc_of% hfe, Preadditive.sub_comp, Category.id_comp, reassoc_of% hν,
      Preadditive.comp_sub]
  rw [← isIso_comp_right_iff c d, ← isIso_comp_left_iff (ι ≫ π), hcd, isIso_comp_right_iff]

/-- **The criterion for the square on the double of a retract.** A square of `C` whose image in the
homotopy category is isomorphic to a square with edges `s`, `s`, `f` and `g` as in the introduction
to this module is a pullback square if and only if the endomorphism `1 - σ` of the fibre `N` of the
retraction `r` is invertible. -/
theorem isPullbackSquare_iff_isIso_id_sub {w x y v : C _⦋0⦌} {a' : C.Edge w x} {b' : C.Edge w y}
    {f' : C.Edge x v} {g' : C.Edge y v} {τ : Δ[1] ⊗ Δ[1] ⟶ C} (hτ : square.HasEdges τ a' b' f' g')
    {s : A ⟶ B} {f g : B ⟶ X} (iw : mk w ≅ A) (ix : mk x ≅ B) (iy : mk y ≅ B) (iv : mk v ≅ X)
    (ha : homMk a' ≫ ix.hom = iw.hom ≫ s) (hb : homMk b' ≫ iy.hom = iw.hom ≫ s)
    (hf : homMk f' ≫ iv.hom = ix.hom ≫ f) (hg : homMk g' ≫ iv.hom = iy.hom ≫ g) {r : B ⟶ A}
    {e o : X ⟶ B} {σ : B ⟶ B} (hsr : s ≫ r = 𝟙 _) (hfe : f ≫ e = 𝟙 _) (hfo : f ≫ o = 𝟙 _)
    (hge : g ≫ e = 𝟙 _) (hgo : g ≫ o = σ) (h : IsBicartesian e o r r) {ι : N ⟶ B} {t : N ⟶ O}
    {z : O ⟶ A} (hN : IsBicartesian ι t r z) (hO : IsZero O) {ν : N ⟶ N} (hν : ν ≫ ι = ι ≫ σ) :
    IsPullbackSquare τ ↔ IsIso (𝟙 N - ν) := by
  obtain ⟨P, p, q, l, hP, hlp, hlq, hl⟩ := exists_isBicartesian_isPullbackSquare_iff hτ
  have hP' : IsBicartesian (p ≫ ix.hom) (q ≫ iy.hom) f g :=
    hP.of_iso (Iso.refl _) ix iy iv (by simp) (by simp) hf hg
  rw [hl, ← isIso_comp_left_iff iw.inv l]
  refine isIso_iff_isIso_id_sub hP' ?_ ?_ hsr hfe hfo hge hgo h hN hO hν
  · rw [Category.assoc, reassoc_of% hlp, ha, Iso.inv_hom_id_assoc]
  · rw [Category.assoc, reassoc_of% hlq, hb, Iso.inv_hom_id_assoc]

end SSet.HomotopyCategory
