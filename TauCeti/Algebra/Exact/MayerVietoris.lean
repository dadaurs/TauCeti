/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Prod

/-!
# The Mayer–Vietoris sequence of a ladder

Consider a commutative ladder of additive groups

```text
Aₙ --f--> Bₙ --g--> Cₙ --δ--> Aₙ₊₁ --f--> Bₙ₊₁ --g--> Cₙ₊₁
|α        |β        |γ        |α          |β          |γ
A'ₙ -f'-> B'ₙ -g'-> C'ₙ -δ'-> A'ₙ₊₁ -f'-> B'ₙ₊₁ -g'-> C'ₙ₊₁
```

with exact rows in which every map `α` is an isomorphism. Then the sequence

`Bₙ --(β, g)--> B'ₙ × Cₙ --g' - γ--> C'ₙ --f ∘ α⁻¹ ∘ δ'--> Bₙ₊₁ --(β, g)--> B'ₙ₊₁ × Cₙ₊₁`

is exact. This is how the Mayer–Vietoris sequence of a square is deduced from excision, the
statement that the relative terms `A` and `A'` agree. This file proves exactness at the three kinds
of terms, each from the part of the ladder that it needs:

* `Function.Exact.prod_coprod_neg_of_ladder`, at `B' × C`;
* `Function.Exact.coprod_neg_comp_symm_of_ladder`, at `C'`;
* `Function.Exact.comp_symm_prod_of_ladder`, at `B`.

## References

* M. G. Barratt and J. H. C. Whitehead, *The first nonvanishing group of an `(n + 1)`-ad*,
  Proc. London Math. Soc. (3) 6 (1956), Lemma 7.4.
* A. Hatcher, *Algebraic Topology*, Section 2.2, Exercise 38.
-/

public section

namespace Function.Exact

variable {A B C A' B' C' A₁ B₁ A₁' : Type*}

/-- **Exactness of the Mayer–Vietoris sequence of a ladder at `B' × C`.** -/
theorem prod_coprod_neg_of_ladder [AddZeroClass A] [AddGroup B] [AddGroup C]
    [AddZeroClass A'] [AddGroup B'] [AddCommGroup C'] [AddZeroClass A₁] [AddZeroClass A₁']
    {f : A →+ B} {g : B →+ C} {δ : C →+ A₁} {f' : A' →+ B'} {g' : B' →+ C'} {δ' : C' →+ A₁'}
    {α : A →+ A'} {β : B →+ B'} {γ : C →+ C'} {α₁ : A₁ →+ A₁'}
    (hfg : ∀ a, g (f a) = 0) (hgδ : Exact g δ) (hfg' : Exact f' g') (hgδ' : ∀ b, δ' (g' b) = 0)
    (hα : Surjective α) (hα₁ : Injective α₁) (hαβ : ∀ a, β (f a) = f' (α a))
    (hβγ : ∀ b, γ (g b) = g' (β b)) (hγα : ∀ c, α₁ (δ c) = δ' (γ c)) :
    Exact (β.prod g) (g'.coprod (-γ)) := by
  rintro ⟨b', c⟩
  simp only [AddMonoidHom.coprod_apply, neg_apply, ← sub_eq_add_neg, sub_eq_zero,
    Set.mem_range, AddMonoidHom.prod_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ?_, fun ⟨b, hb, hc⟩ ↦ hb ▸ hc ▸ (hβγ b).symm⟩
  obtain ⟨b, rfl⟩ := (hgδ c).1 (hα₁ (by rw [hγα, ← h, hgδ', map_zero]))
  obtain ⟨a', ha'⟩ := (hfg' (-b' + β b)).1 (by rw [map_add, map_neg, ← hβγ, h, neg_add_cancel])
  obtain ⟨a, rfl⟩ := hα a'
  exact ⟨b - f a, by simp [hαβ, ha', sub_eq_add_neg, ← add_assoc], by rw [map_sub, hfg, sub_zero]⟩

/-- **Exactness of the Mayer–Vietoris sequence of a ladder at `C'`.** -/
theorem coprod_neg_comp_symm_of_ladder [AddGroup C] [AddZeroClass B'] [AddCommGroup C']
    [AddGroup A₁] [AddZeroClass B₁] [AddGroup A₁']
    {δ : C →+ A₁} {f₁ : A₁ →+ B₁} {g' : B' →+ C'} {δ' : C' →+ A₁'} {γ : C →+ C'} {α₁ : A₁ ≃+ A₁'}
    (hδf : Exact δ f₁) (hgδ' : Exact g' δ') (hγα : ∀ c, α₁ (δ c) = δ' (γ c)) :
    Exact (g'.coprod (-γ)) (f₁.comp (α₁.symm.toAddMonoidHom.comp δ')) := by
  intro c'
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, Set.mem_range, Prod.exists,
    AddMonoidHom.coprod_apply, neg_apply, ← sub_eq_add_neg]
  refine (hδf _).trans ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨b', c, h⟩ ↦ ⟨-c, ?_⟩⟩
  · obtain ⟨b', hb'⟩ := (hgδ' (c' - γ c)).1 (by rw [map_sub, ← hγα, hc,
      AddEquiv.apply_symm_apply, sub_self])
    exact ⟨b', -c, by rw [map_neg, hb', sub_neg_eq_add, sub_add_cancel]⟩
  · rw [AddEquiv.eq_symm_apply, hγα, ← h, map_neg, map_neg, map_sub, hgδ'.apply_apply_eq_zero,
      zero_sub]

/-- **Exactness of the Mayer–Vietoris sequence of a ladder at the next `B`.** -/
theorem comp_symm_prod_of_ladder [AddZeroClass C'] [AddZeroClass A₁] [AddZeroClass B₁]
    [AddZeroClass A₁'] {B₁' C₁ : Type*} [AddZeroClass B₁'] [AddZeroClass C₁]
    {f₁ : A₁ →+ B₁} {g₁ : B₁ →+ C₁} {δ' : C' →+ A₁'} {f₁' : A₁' →+ B₁'} {α₁ : A₁ ≃+ A₁'}
    {β₁ : B₁ →+ B₁'} (hfg : Exact f₁ g₁) (hδf' : Exact δ' f₁') (hαβ : ∀ a, β₁ (f₁ a) = f₁' (α₁ a)) :
    Exact (f₁.comp (α₁.symm.toAddMonoidHom.comp δ')) (β₁.prod g₁) := by
  intro b
  simp only [AddMonoidHom.prod_apply, Prod.mk_eq_zero, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, Set.mem_range]
  constructor
  · rintro ⟨hβ, hg⟩
    obtain ⟨a, rfl⟩ := (hfg b).1 hg
    obtain ⟨c', hc'⟩ := (hδf' (α₁ a)).1 (by rw [← hαβ, hβ])
    exact ⟨c', by rw [hc', AddEquiv.symm_apply_apply]⟩
  · rintro ⟨c', rfl⟩
    exact ⟨by rw [hαβ, AddEquiv.apply_symm_apply, hδf'.apply_apply_eq_zero],
      hfg.apply_apply_eq_zero _⟩

end Function.Exact
