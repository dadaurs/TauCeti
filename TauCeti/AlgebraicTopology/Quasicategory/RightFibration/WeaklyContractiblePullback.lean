/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.TerminalVertex
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.SimplicialSet.WeaklyContractible
import TauCeti.AlgebraicTopology.Quasicategory.InitialVertex
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.KanComplex
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback

/-!
# Weak homotopy equivalences and pullbacks of path spaces

A map `f : W ⟶ M` to a Kan complex is a weak homotopy equivalence exactly when its homotopy fibres
are contractible. The homotopy fibre of `f` at a vertex `m` can be computed as the pullback of `f`
along any Kan fibration `E ⟶ M` with `E` weakly contractible whose image contains `m`. We record
the two implications in this form (`SSet.isWeaklyContractible_pullback_of_kanComplex`,
`SSet.isWeakHomotopyEquivalence_of_forall_exists_kanComplex`).

We then replace the Kan complex by the total space `G` of a left fibration `G ⟶ B` over a
simplicial set with a terminal vertex `b`. Such a `G` retracts by a homotopy onto its fibre over
`b`, which is a Kan complex, and the homotopy lets us move pullbacks along Kan fibrations over `G`
into this fibre. The results are `SSet.LeftFibration.isWeaklyContractible_pullback` and
`SSet.LeftFibration.isWeakHomotopyEquivalence_of_forall_exists`.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Section II.8.
* J. Lurie, *Higher Topos Theory*, §2.1.2 and Proposition 2.2.4.1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HomotopicalAlgebra Simplicial
  MorphismProperty

universe u

namespace SSet

open modelCategoryQuillen

variable {W G B M E : SSet.{u}}

/-- The base change of a weak homotopy equivalence to a Kan complex along a Kan fibration with
weakly contractible total space is weakly contractible. -/
theorem isWeaklyContractible_pullback_of_kanComplex [KanComplex M] [IsWeaklyContractible E]
    (φ : E ⟶ M) [Fibration φ] (f : W ⟶ M) [IsWeakHomotopyEquivalence f] :
    IsWeaklyContractible (pullback φ f) :=
  have := isWeakHomotopyEquivalence_fst_of_isPullback (IsPullback.of_hasPullback φ f)
  (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (pullback.fst φ f)).2 ‹_›

/-- A map `f : W ⟶ M` to a Kan complex is a weak homotopy equivalence if every vertex of `M` lies in
the image of a Kan fibration with weakly contractible total space along which the base change of
`f` is weakly contractible. -/
theorem isWeakHomotopyEquivalence_of_forall_exists_kanComplex [KanComplex M] (f : W ⟶ M)
    (h : ∀ m : M _⦋0⦌, ∃ (E : SSet.{u}) (φ : E ⟶ M) (e : E _⦋0⦌), Fibration φ ∧
      IsWeaklyContractible E ∧ φ.app _ e = m ∧ IsWeaklyContractible (pullback φ f)) :
    IsWeakHomotopyEquivalence f := by
  -- Factor `f` as an anodyne extension followed by a Kan fibration `q`.
  let d := factorizationData anodyneExtensions (fibrations SSet.{u}) f
  have : Fibration d.p := (HomotopicalAlgebra.fibration_iff _).2 d.hp
  have hi := d.hi.isWeakHomotopyEquivalence
  suffices hp : (monomorphisms SSet.{u}).rlp d.p by
    have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hp
    rw [← d.fac]
    infer_instance
  refine (LeftFibration.rlp_monomorphisms_iff_isWeaklyContractible_fiber d.p).2 fun m ↦ ?_
  obtain ⟨E, φ, e, _, _, rfl, _⟩ := h m
  have : KanComplex E := isFibrant_of_fibration φ
  -- The base change `P` of `d.Z` to `E` is weakly contractible.
  have sq := IsPullback.of_hasPullback φ d.p
  have sq' := IsPullback.of_right' (by simpa only [d.fac] using IsPullback.of_hasPullback φ f :
    IsPullback (pullback.fst φ f) (pullback.snd φ f) φ (d.i ≫ d.p)) sq
  have hi' := (anodyneExtensions.of_isPullback sq'.flip d.hi).isWeakHomotopyEquivalence
  have hP : IsWeaklyContractible (pullback φ d.p) :=
    (@isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _ hi').1 ‹_›
  -- The fibre of `q` over the image of `e` is the fibre of `P ⟶ E` over `e`.
  have : IsWeakHomotopyEquivalence (const e : Δ[0] ⟶ E) := by
    have : IsWeakHomotopyEquivalence
        ((const e : Δ[0] ⟶ E) ≫ stdSimplex.isTerminalObj₀.from E) := inferInstance
    exact .of_postcomp _ (stdSimplex.isTerminalObj₀.from E)
  have hfib := (fiber.isPullback d.p (φ.app _ e))
  rw [← const_comp] at hfib
  have sq₂ := IsPullback.of_right' hfib sq.flip
  exact (@isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _
    (isWeakHomotopyEquivalence_fst_of_isPullback sq₂)).2 hP

/-- The base changes of homotopic maps along a Kan fibration are simultaneously weakly
contractible. -/
private lemma isWeaklyContractible_pullback_iff_of_homotopy (φ : E ⟶ G) [Fibration φ]
    (H : W ⊗ Δ[1] ⟶ G) {w₀ w₁ : W ⟶ G} (h₀ : ι₀ ≫ H = w₀) (h₁ : ι₁ ≫ H = w₁) :
    IsWeaklyContractible (pullback φ w₀) ↔ IsWeaklyContractible (pullback φ w₁) := by
  subst h₀ h₁
  have key {j : W ⟶ W ⊗ Δ[1]} (hj : anodyneExtensions j) :
      IsWeaklyContractible (pullback φ (j ≫ H)) ↔ IsWeaklyContractible (pullback φ H) := by
    have sq := IsPullback.of_hasPullback φ H
    have sq' := IsPullback.of_right' (IsPullback.of_hasPullback φ (j ≫ H)) sq
    have hj' := (anodyneExtensions.of_isPullback sq'.flip hj).isWeakHomotopyEquivalence
    exact @isWeaklyContractible_iff_of_isWeakHomotopyEquivalence _ _ _ hj'
  exact (key (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_ι₀ W))).trans
    (key (rightAnodyneExtensions_le_anodyneExtensions _ (rightAnodyneExtensions_ι₁ W))).symm

namespace LeftFibration

/-- The total space of a left fibration over a simplicial set with a terminal vertex `b` can be
moved by a homotopy into the fibre over `b`, and the resulting retraction is a weak homotopy
equivalence. -/
private lemma exists_homotopy_fiber (g : G ⟶ B) [LeftFibration g] {b : B _⦋0⦌}
    (hb : B.IsTerminalVertex b) :
    ∃ (H : G ⊗ Δ[1] ⟶ G) (r : G ⟶ fiber g b), ι₀ ≫ H = 𝟙 G ∧ ι₁ ≫ H = r ≫ (fiber g b).ι ∧
      IsWeakHomotopyEquivalence r := by
  -- Contract `B` onto `b`.
  have hs := (isTerminalVertex_iff_rlp_monomorphisms_π b).1 hb (initial.to B)
    (monomorphisms.infer_property _)
  have sq : CommSq (initial.to _) (initial.to B) (slice.π (yonedaEquiv.symm b)) (𝟙 B) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let c : join B Δ[0] ⟶ B := (slice.homEquiv sq.lift).val
  have hc₀ : join.inl _ _ ≫ c = 𝟙 B := by rw [← slice.comp_π, sq.fac_right]
  have hc₁ : join.inr _ _ ≫ c = const b := by
    rw [(slice.homEquiv sq.lift).property, yonedaEquiv_symm_zero]
  -- Lift the contraction to `G`.
  have := (leftAnodyneExtensions_ι₀ G).hasLiftingProperty g
  have sq' : CommSq (𝟙 G) ι₀ g (g ▷ Δ[1] ≫ join.cylinderToCocone B ≫ c) :=
    ⟨by rw [ι₀_comp_assoc, join.ι₀_cylinderToCocone_assoc, hc₀, Category.id_comp,
      Category.comp_id]⟩
  have hr : (ι₁ ≫ sq'.lift) ≫ g = const b := by
    rw [Category.assoc, sq'.fac_right, ι₁_comp_assoc, join.ι₁_cylinderToCocone_assoc, hc₁,
      comp_const, comp_const]
  refine ⟨sq'.lift, fiber.lift _ g b hr, sq'.fac_left, (fiber.lift_ι _ g b hr).symm, ?_⟩
  -- The retraction is homotopic to the identity, and the inclusion of the fibre is right anodyne.
  have hι : IsWeakHomotopyEquivalence (fiber g b).ι :=
    (rightAnodyneExtensions_le_anodyneExtensions _ (hb.rightAnodyneExtensions_const.of_isPullback
      (fiber.isPullback g b).flip)).isWeakHomotopyEquivalence
  have h₀ : IsWeakHomotopyEquivalence (ι₀ : G ⟶ G ⊗ Δ[1]) :=
    (leftAnodyneExtensions_le_anodyneExtensions _
      (leftAnodyneExtensions_ι₀ G)).isWeakHomotopyEquivalence
  have h₁ : IsWeakHomotopyEquivalence (ι₁ : G ⟶ G ⊗ Δ[1]) :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      (rightAnodyneExtensions_ι₁ G)).isWeakHomotopyEquivalence
  have : IsWeakHomotopyEquivalence (ι₀ ≫ sq'.lift) := by rw [sq'.fac_left]; infer_instance
  have := IsWeakHomotopyEquivalence.of_precomp ι₀ sq'.lift
  have : IsWeakHomotopyEquivalence (fiber.lift _ g b hr ≫ (fiber g b).ι) := by
    rw [fiber.lift_ι]; infer_instance
  exact .of_postcomp (fiber.lift _ g b hr) (fiber g b).ι

/-- The base change along `w : W ⟶ G` of a Kan fibration over `G` is weakly contractible exactly
when that of its restriction to a fibre is, along the composite of `w` with the retraction. -/
private lemma isWeaklyContractible_pullback_iff {g : G ⟶ B} {b : B _⦋0⦌} {H : G ⊗ Δ[1] ⟶ G}
    {r : G ⟶ fiber g b} (h₀ : ι₀ ≫ H = 𝟙 G) (h₁ : ι₁ ≫ H = r ≫ (fiber g b).ι) (φ : E ⟶ G)
    [Fibration φ] (w : W ⟶ G) : IsWeaklyContractible (pullback φ w) ↔
      IsWeaklyContractible (pullback (pullback.snd φ (fiber g b).ι) (w ≫ r)) := by
  rw [isWeaklyContractible_pullback_iff_of_homotopy φ (w ▷ Δ[1] ≫ H) (w₀ := w)
    (w₁ := (w ≫ r) ≫ (fiber g b).ι) (by rw [ι₀_comp_assoc, h₀, Category.comp_id])
    (by rw [ι₁_comp_assoc, h₁, Category.assoc])]
  exact ⟨fun _ ↦ .of_iso (pullbackLeftPullbackSndIso _ _ _).symm,
    fun _ ↦ .of_iso (pullbackLeftPullbackSndIso _ _ _)⟩

/-- The restriction to the fibre over a terminal vertex of a Kan fibration with weakly contractible
total space has weakly contractible total space. -/
private lemma isWeaklyContractible_pullback_fiber (g : G ⟶ B) [LeftFibration g] {b : B _⦋0⦌}
    (hb : B.IsTerminalVertex b) (φ : E ⟶ G) [Fibration φ] [IsWeaklyContractible E] :
    IsWeaklyContractible (pullback φ (fiber g b).ι) := by
  have := ((rightAnodyneExtensions_le_anodyneExtensions _
    (hb.rightAnodyneExtensions_const.of_isPullback (fiber.isPullback g b).flip)).of_isPullback
      (IsPullback.of_hasPullback φ (fiber g b).ι).flip).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (pullback.fst φ (fiber g b).ι)).2 ‹_›

/-- Let `g : G ⟶ B` be a left fibration over a simplicial set with a terminal vertex, and
`φ : E ⟶ G` a Kan fibration with `E` weakly contractible. The base change of a weak homotopy
equivalence to `G` along `φ` is weakly contractible. -/
theorem isWeaklyContractible_pullback (g : G ⟶ B) [LeftFibration g] {b : B _⦋0⦌}
    (hb : B.IsTerminalVertex b) (φ : E ⟶ G) [Fibration φ] [IsWeaklyContractible E] (w : W ⟶ G)
    [IsWeakHomotopyEquivalence w] : IsWeaklyContractible (pullback φ w) := by
  obtain ⟨H, r, h₀, h₁, _⟩ := exists_homotopy_fiber g hb
  have := isWeaklyContractible_pullback_fiber g hb φ
  exact (isWeaklyContractible_pullback_iff h₀ h₁ φ w).2
    (isWeaklyContractible_pullback_of_kanComplex _ (w ≫ r))

/-- Let `g : G ⟶ B` be a left fibration over a simplicial set with a terminal vertex `b`. A map
`w : W ⟶ G` is a weak homotopy equivalence if every vertex of the fibre of `g` over `b` lies in the
image of a Kan fibration `E ⟶ G` with `E` weakly contractible along which the base change of `w`
is weakly contractible. -/
theorem isWeakHomotopyEquivalence_of_forall_exists (g : G ⟶ B) [LeftFibration g] {b : B _⦋0⦌}
    (hb : B.IsTerminalVertex b) (w : W ⟶ G)
    (h : ∀ x : G _⦋0⦌, g.app _ x = b → ∃ (E : SSet.{u}) (φ : E ⟶ G) (e : E _⦋0⦌), Fibration φ ∧
      IsWeaklyContractible E ∧ φ.app _ e = x ∧ IsWeaklyContractible (pullback φ w)) :
    IsWeakHomotopyEquivalence w := by
  obtain ⟨H, r, h₀, h₁, _⟩ := exists_homotopy_fiber g hb
  suffices IsWeakHomotopyEquivalence (w ≫ r) from .of_postcomp w r
  refine isWeakHomotopyEquivalence_of_forall_exists_kanComplex (w ≫ r) fun m ↦ ?_
  obtain ⟨E, φ, e, _, _, he, hw⟩ := h ((fiber g b).ι.app _ m) (by simp)
  have sq := (IsPullback.of_hasPullback φ (fiber g b).ι).map ((evaluation _ _).obj (.op ⦋0⦌))
  obtain ⟨e', -, he'⟩ := Types.exists_of_isPullback sq e m he
  exact ⟨_, pullback.snd φ (fiber g b).ι, e', inferInstance,
    isWeaklyContractible_pullback_fiber g hb φ, he',
    (isWeaklyContractible_pullback_iff h₀ h₁ φ w).1 hw⟩

end LeftFibration

end SSet
