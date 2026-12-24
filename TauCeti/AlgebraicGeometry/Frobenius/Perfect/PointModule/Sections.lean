/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Perfect.PointModule.Basic

import TauCeti.AlgebraicGeometry.Modules.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.Modules.Sections.AffineGluing

/-!
# Sections of a sheaf of modules on a perfect scheme and its module of points

Let `Y` be a perfect scheme and `E` an `𝒪_Y`-module. The module of points of `E` is
`x ↦ Γ(Spec A, x^* E)`, for the points `x : Spec A ⟶ Y` of `Y` on perfect rings
(`TauCeti.pointModuleFunctor`). This file shows that `Γ(Y, E)` is the set of its sections: an
element of `Γ(Spec A, x^* E)` for each `x`, compatible with the transition maps, is `x^* s` for a
unique global section `s` of `E`. No quasi-coherence is needed. More generally, sections of `E` over
an open `U` are the compatible families at the points landing in `U`.

A section is glued from the elements at the points `Spec Γ(Y, V) ⟶ Y` of the affine opens `V` of
`Y`, whose rings `Γ(Y, V)` are perfect. That its pullback to an arbitrary point `x : Spec A ⟶ Y` is
the given one is checked on the affine opens of `Spec A` which `x` maps into an affine open of `Y`,
by the separatedness statement `TauCeti.pointModuleFunctor_value_ext`.

## Main declarations

* `TauCeti.pointModuleFunctor_value_ext`: elements of the value at `x : Spec A ⟶ Y` are determined
  by their images under the maps `A ⟶ B` with `Spec B` mapping into a member of an open cover of
  `Spec A`.
* `TauCeti.existsUnique_pointModuleValue_pullbackSectionsLE_eq`: compatible families at the points
  landing in `U` come from a unique section over `U`. In particular sections over `U` are determined
  by their pullbacks (`TauCeti.eq_of_forall_pointModuleValue_pullbackSectionsLE_eq`).
* `AlgebraicGeometry.Scheme.Modules.pointModuleSectionsEquiv`: the sections of the module of
  points of `E` are the global sections of `E`, with values given by
  `AlgebraicGeometry.Scheme.Modules.eval_pointModuleSectionsEquiv_symm`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 (vector bundles on perfect schemes) and Section 8.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace TauCeti

variable {p : ℕ} {Y : Scheme.{u}} {E : Y.Modules} {A : PerfAlg.{u} p}

/-- If `Spec B` is an open subscheme of `Spec A`, elements of the value at `x : Spec A ⟶ Y` with the
same image under `A ⟶ B` agree as sections over `Spec B`. -/
private theorem presheaf_map_eq_of_restrict_eq {B : PerfAlg.{u} p} (f : A ⟶ B)
    [IsOpenImmersion (Spec.map f.hom)] {x : Spec A.obj ⟶ Y} {W : (Spec A.obj).Opens}
    (hW : (Spec.map f.hom).opensRange = W) {a b : Γ((Scheme.Modules.pullback x).obj E, ⊤)}
    (h : ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl
        (E.pointModuleValue x a) =
      ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl
        (E.pointModuleValue x b)) :
    ((Scheme.Modules.pullback x).obj E).presheaf.map (homOfLE le_top : W ⟶ ⊤).op a =
      ((Scheme.Modules.pullback x).obj E).presheaf.map (homOfLE le_top : W ⟶ ⊤).op b := by
  subst hW
  have hf : ⊤ ≤ Spec.map f.hom ⁻¹ᵁ (Spec.map f.hom).opensRange := by
    rw [Scheme.Hom.preimage_opensRange]
  rw [Scheme.Modules.restrict_pointModuleValue, Scheme.Modules.restrict_pointModuleValue] at h
  -- Restriction to `Spec B` factors through restriction to `W`, whose sections it identifies.
  refine ((Spec.map f.hom).bijective_pullbackSectionsLE_of_opensRange_eq _ rfl hf).injective ?_
  have h' := (E.pointModuleValue (Spec.map f.hom ≫ x)).injective h
  rw [E.bigSectionsRestrictLE_apply, E.bigSectionsRestrictLE_apply] at h'
  rw [Scheme.Hom.pullbackSectionsLE_map _ _ ⊤ _ (by simp),
    Scheme.Hom.pullbackSectionsLE_map _ _ ⊤ _ (by simp)]
  exact (ConcreteCategory.bijective_of_isIso _).injective h'

/-- The preimages of the affine opens contained in an open `U` cover `Spec A`, if `x : Spec A ⟶ Y`
lands in `U`. -/
private theorem iSup_preimage_affineOpens_eq_top {x : Spec A.obj ⟶ Y} {U : Y.Opens}
    (hx : ⊤ ≤ x ⁻¹ᵁ U) : ⨆ V : {V : Y.Opens // IsAffineOpen V ∧ V ≤ U}, x ⁻¹ᵁ V.val = ⊤ := by
  refine top_le_iff.mp fun z _ ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (hx (Set.mem_univ z)) U.isOpen
  exact Opens.mem_iSup.mpr ⟨⟨V, hV, hVU⟩, hzV⟩

variable (E) in
/-- The section of the module of points of `E` whose value at `x` is `x^* s`. -/
private noncomputable def toPointModuleSections (s : Γ(E, ⊤)) :
    ((pointModuleFunctor p Y).obj E).sections :=
  PointModule.mkSection
    (fun _ (x : Spec _ ⟶ Y) ↦ E.pointModuleValue x (x.pullbackSectionsLE E ⊤ ⊤ le_top s))
    fun _ _ f _ _ h ↦ E.restrict_pointModuleValue_pullbackSectionsLE f h _ _ s

variable (E) in
private theorem eval_toPointModuleSections (s : Γ(E, ⊤)) (x : Spec A.obj ⟶ Y) :
    PointModule.eval (toPointModuleSections (p := p) E s) x =
      E.pointModuleValue x (x.pullbackSectionsLE E ⊤ ⊤ le_top s) := by
  rw [toPointModuleSections]
  exact PointModule.eval_mkSection (F := perfectPoints p Y) _ _ x

variable [Fact p.Prime]

/-- **The values of the module of points are separated for the Zariski topology.** Two elements of
the value at `x : Spec A ⟶ Y` agree if they have the same image under every map of perfect rings
`A ⟶ B` such that `Spec B` maps into a member of a given open cover of `Spec A`. -/
theorem pointModuleFunctor_value_ext {x : Spec A.obj ⟶ Y} {ι : Type*} {U : ι → (Spec A.obj).Opens}
    (hU : ⨆ i, U i = ⊤) {a b : ((pointModuleFunctor p Y).obj E).value x}
    (H : ∀ (B : PerfAlg.{u} p) (f : A ⟶ B) (i : ι), ⊤ ≤ Spec.map f.hom ⁻¹ᵁ U i →
      ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl a =
        ((pointModuleFunctor p Y).obj E).restrict (y := Spec.map f.hom ≫ x) f rfl b) : a = b := by
  obtain ⟨a, rfl⟩ := (E.pointModuleValue x).surjective a
  obtain ⟨b, rfl⟩ := (E.pointModuleValue x).surjective b
  refine congrArg _ (Scheme.Modules.sections_ext_of_iSup_eq_top hU fun W hW i hWi hWx ↦ ?_)
  obtain ⟨f, hf⟩ := hW.exists_specMap_eq_fromSpec
  have : IsOpenImmersion (Spec.map f.hom) := hf ▸ hW.isOpenImmersion_fromSpec
  refine presheaf_map_eq_of_restrict_eq f (by simp only [hf, hW.opensRange_fromSpec]) (H _ f i ?_)
  simp only [hf]
  exact hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono hWi)

/-- A section over an affine open `V` is determined by its pullback to the point
`Spec Γ(Y, V) ⟶ Y`, which can be prescribed. -/
private theorem existsUnique_pullbackSectionsLE_fromSpec [Y.IsPerfect p] {V : Y.Opens}
    (hV : IsAffineOpen V)
    (a : ((pointModuleFunctor p Y).obj E).value (A := perfectSections p Y V) hV.fromSpec) :
    ∃! s : Γ(E, V), E.pointModuleValue (A := perfectSections p Y V) hV.fromSpec
      (hV.fromSpec.pullbackSectionsLE E V ⊤ hV.fromSpec_preimage_self.ge s) = a :=
  ((E.pointModuleValue (A := perfectSections p Y V) hV.fromSpec).bijective.comp
    (hV.fromSpec.bijective_pullbackSectionsLE_of_opensRange_eq E hV.opensRange_fromSpec
      _)).existsUnique a

section Glue

variable [Y.IsPerfect p] {U : Y.Opens}
  {a : ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y), ⊤ ≤ x ⁻¹ᵁ U →
    ((pointModuleFunctor p Y).obj E).value x}

/-- In a compatible family of elements at the points landing in `U`, if the element at
`Spec Γ(Y, V) ⟶ Y` is the pullback of a section `b` over the affine open `V ≤ U`, then so are the
elements at all points landing in `V`. -/
private theorem pointModuleValue_pullbackSectionsLE_eq_of_fromSpec
    (ha : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : Spec A.obj ⟶ Y) (y : Spec B.obj ⟶ Y)
      (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (h : Spec.map f.hom ≫ x = y),
      ((pointModuleFunctor p Y).obj E).restrict f h (a A x hx) = a B y hy)
    {V : Y.Opens} (hV : IsAffineOpen V) (hVU : ⊤ ≤ hV.fromSpec ⁻¹ᵁ U) {b : Γ(E, V)}
    (hb : E.pointModuleValue (A := perfectSections p Y V) hV.fromSpec
      (hV.fromSpec.pullbackSectionsLE E V ⊤ hV.fromSpec_preimage_self.ge b) =
        a (perfectSections p Y V) hV.fromSpec hVU)
    {x : Spec A.obj ⟶ Y} (hx : ⊤ ≤ x ⁻¹ᵁ V) (hxU : ⊤ ≤ x ⁻¹ᵁ U) :
    E.pointModuleValue x (x.pullbackSectionsLE E V ⊤ hx b) = a A x hxU := by
  obtain ⟨f, hf⟩ := hV.exists_specMap_comp_fromSpec_eq x hx
  rw [← ha _ _ f _ _ hVU hxU hf, ← hb, Scheme.Modules.restrict_pointModuleValue_pullbackSectionsLE]

/-- **Sections of `E` over an open `U` of a perfect scheme are determined by their pullbacks to the
points `x : Spec A ⟶ Y` landing in `U`, which can be prescribed.** Any family of elements of
`Γ(Spec A, x^* E)`, compatible with the transition maps, consists of the pullbacks `x^* s` of a
unique section `s` of `E` over `U`. -/
theorem existsUnique_pointModuleValue_pullbackSectionsLE_eq
    (ha : ∀ (A B : PerfAlg.{u} p) (f : A ⟶ B) (x : Spec A.obj ⟶ Y) (y : Spec B.obj ⟶ Y)
      (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (h : Spec.map f.hom ≫ x = y),
      ((pointModuleFunctor p Y).obj E).restrict f h (a A x hx) = a B y hy) :
    ∃! s : Γ(E, U), ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U),
      E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s) = a A x hx := by
  -- An affine open `V ≤ U` gives the point `Spec Γ(Y, V) ⟶ Y`, landing in `U`.
  have hle {V : Y.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U) : ⊤ ≤ hV.fromSpec ⁻¹ᵁ U :=
    hV.fromSpec_preimage_self.ge.trans (hV.fromSpec.preimage_mono hVU)
  choose b hb hb' using fun (V : Y.Opens) (hV : IsAffineOpen V) (hVU : V ≤ U) ↦
    existsUnique_pullbackSectionsLE_fromSpec hV (a (perfectSections p Y V) _ (hle hV hVU))
  obtain ⟨s, hs, hs'⟩ := E.existsUnique_section_of_isAffineOpen U b fun V W hV hW hVU hWV ↦ by
    refine hb' W hW _ _ ?_
    dsimp only
    have hW' : ⊤ ≤ hW.fromSpec ⁻¹ᵁ V :=
      hW.fromSpec_preimage_self.ge.trans (hW.fromSpec.preimage_mono hWV)
    rw [Scheme.Hom.pullbackSectionsLE_map _ _ _ _ hW']
    exact pointModuleValue_pullbackSectionsLE_eq_of_fromSpec ha hV _ (hb V hV hVU) _ _
  refine ⟨s, fun A x hx ↦ ?_, fun t ht ↦ hs' t fun V hV hVU ↦ hb' V hV hVU _ ?_⟩
  · refine pointModuleFunctor_value_ext (iSup_preimage_affineOpens_eq_top hx)
      fun B f ⟨V, hV, hVU⟩ hf ↦ ?_
    have hy : ⊤ ≤ (Spec.map f.hom ≫ x) ⁻¹ᵁ U := hf.trans ((Spec.map f.hom).preimage_mono
      (x.preimage_mono hVU))
    -- On `V` the section `s` is `b V`, whose pullbacks are the given elements.
    have hsV := (Spec.map f.hom ≫ x).pullbackSectionsLE_map E U ⊤ hy (homOfLE hVU) hf s
    rw [hs V hV hVU] at hsV
    have hbV := pointModuleValue_pullbackSectionsLE_eq_of_fromSpec ha hV _ (hb V hV hVU) hf hy
    exact (E.restrict_pointModuleValue_pullbackSectionsLE f rfl hx hy s).trans
      ((congrArg _ hsV.symm).trans (hbV.trans (ha _ _ f x _ hx hy rfl).symm))
  · dsimp only
    rw [Scheme.Hom.pullbackSectionsLE_map _ _ _ _ (hle hV hVU), ht]

end Glue

/-- Sections of `E` over an open `U` of a perfect scheme agree if their pullbacks to all points
`x : Spec A ⟶ Y` landing in `U` agree. -/
theorem eq_of_forall_pointModuleValue_pullbackSectionsLE_eq [Y.IsPerfect p] {U : Y.Opens}
    {s t : Γ(E, U)} (h : ∀ (A : PerfAlg.{u} p) (x : Spec A.obj ⟶ Y) (hx : ⊤ ≤ x ⁻¹ᵁ U),
      E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx s) =
        E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx t)) : s = t :=
  (existsUnique_pointModuleValue_pullbackSectionsLE_eq
    (a := fun _ x hx ↦ E.pointModuleValue x (x.pullbackSectionsLE E U ⊤ hx t))
    fun _ _ f _ _ hx hy hf ↦ E.restrict_pointModuleValue_pullbackSectionsLE f hf hx hy t).unique h
      fun _ _ _ ↦ rfl

variable (E) in
private theorem bijective_toPointModuleSections [Y.IsPerfect p] :
    Function.Bijective (toPointModuleSections (p := p) E) :=
  Function.bijective_iff_existsUnique _ |>.mpr fun σ ↦
    (existsUnique_congr fun s ↦
      ⟨fun h ↦ PointModule.sections_ext fun A x ↦
        (eval_toPointModuleSections E s x).trans (h A x le_top),
      fun h _ x _ ↦ (eval_toPointModuleSections E s x).symm.trans (h ▸ rfl)⟩).mp
    (existsUnique_pointModuleValue_pullbackSectionsLE_eq (U := ⊤)
      (a := fun _ x _ ↦ PointModule.eval σ x)
      fun _ _ f _ _ _ _ h ↦ PointModule.restrict_eval σ f h)

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

variable {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} [Y.IsPerfect p] (E : Y.Modules)
  {A : PerfAlg.{u} p}

/-- **Global sections of an `𝒪_Y`-module on a perfect scheme are the sections of its module of
points.** The section given by `s` has value `x^* s` at `x`
(`AlgebraicGeometry.Scheme.Modules.eval_pointModuleSectionsEquiv_symm`). -/
noncomputable def pointModuleSectionsEquiv :
    ((pointModuleFunctor p Y).obj E).sections ≃ Γ(E, ⊤) :=
  (Equiv.ofBijective _ (bijective_toPointModuleSections E)).symm

/-- The value at `x` of the section of the module of points given by a global section `s` is the
pullback `x^* s`. -/
@[simp]
theorem eval_pointModuleSectionsEquiv_symm (s : Γ(E, ⊤)) (x : Spec A.obj ⟶ Y) :
    PointModule.eval ((E.pointModuleSectionsEquiv (p := p)).symm s) x =
      E.pointModuleValue x (x.pullbackSections E ⊤ s) :=
  (eval_toPointModuleSections E s x).trans (congrArg _ (x.pullbackSectionsLE_top E s))

/-- The pullback along `x` of the global section given by a section `σ` of the module of points is
the value of `σ` at `x`. -/
theorem pointModuleValue_pullbackSections_pointModuleSectionsEquiv
    (σ : ((pointModuleFunctor p Y).obj E).sections) (x : Spec A.obj ⟶ Y) :
    E.pointModuleValue x (x.pullbackSections E ⊤ (E.pointModuleSectionsEquiv (p := p) σ)) =
      PointModule.eval σ x := by
  rw [← eval_pointModuleSectionsEquiv_symm, Equiv.symm_apply_apply]

end AlgebraicGeometry.Scheme.Modules
