module

public import Mathlib.RingTheory.Flat.Basic

public section

open TensorProduct

namespace Module.Flat

variable {A M L L' L'' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module.Flat A M] [AddCommGroup L] [Module A L] [AddCommGroup L'] [Module A L']
  [AddCommGroup L''] [Module A L'']

theorem exists_lTensor_eq_of_mem_range {d : L →ₗ[A] L'} {d' : L' →ₗ[A] L''}
    (hd : ∀ y, d' (d y) = 0) {J : Submodule A L} {J' : Submodule A L'}
    (h : ∀ x ∈ J', d' x = 0 → ∃ y ∈ J, d y = x) {t : M ⊗[A] L'}
    (ht : t ∈ LinearMap.range (J'.subtype.lTensor M)) (hdt : d'.lTensor M t = 0) :
    ∃ s ∈ LinearMap.range (J.subtype.lTensor M), d.lTensor M s = t := by
  let J₀ := J ⊓ J'.comap d
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : J₀ →ₗ[A] J', J'.subtype.comp d₀ = d.comp J₀.subtype :=
    ⟨(d.comp J₀.subtype).codRestrict J' fun y ↦ y.2.2, LinearMap.subtype_comp_codRestrict ..⟩
  have hd₀' (y : J₀) : (d₀ y : L') = d y := LinearMap.congr_fun hd₀ y
  have hex : Function.Exact d₀ (d'.comp J'.subtype) := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := h x x.2 hx
      exact ⟨⟨y, hy, by simp [hyx]⟩, Subtype.ext ((hd₀' _).trans hyx)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg d' (hd₀' y)).trans (hd y)
  obtain ⟨t, rfl⟩ := ht
  rw [← LinearMap.lTensor_comp_apply] at hdt
  obtain ⟨s, rfl⟩ := (lTensor_exact M hex t).1 hdt
  refine ⟨J₀.subtype.lTensor M s, ⟨(Submodule.inclusion inf_le_left).lTensor M s, ?_⟩, ?_⟩
  · rw [← LinearMap.lTensor_comp_apply, Submodule.subtype_comp_inclusion]
  · rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply, hd₀]

end Module.Flat
