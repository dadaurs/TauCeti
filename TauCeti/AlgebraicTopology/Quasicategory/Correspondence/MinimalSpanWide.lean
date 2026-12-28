/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.DiagramAnima
public import TauCeti.AlgebraicTopology.Quasicategory.GeometricSetup.WideSubcategory

/-!
# Admissible diagrams in the wide subcategory

An equivalence in the ambient quasicategory between admissible diagrams
is itself admissible on every edge. This permits us to construct families
of spans inside the wide subcategory even when invertibility of the legs
has been checked in the ambient quasicategory.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

variable {A X K C D : SSet.{u}} {i : A ⟶ X} {a : A ⟶ C} {b : A ⟶ D}
  {P : (X ⟶ C) → Prop} {Q : (X ⟶ D) → Prop} {E : Set (C _⦋1⦌)}

/-- The inclusion of a wide subcategory containing the core reflects equivalences. -/
lemma IsGeometricSetup.mem_core_wide_iff [Quasicategory C] (hE : IsGeometricSetup C E)
    (z : (wideSubcategory C E : SSet) _⦋1⦌) :
    z ∈ (wideSubcategory C E : SSet).core.obj (op ⦋1⦌) ↔ z.val ∈ C.core.obj (op ⦋1⦌) := by
  constructor
  · intro h
    exact (Edge.edge_mem_core_iff _).2
      (((Edge.edge_mem_core_iff (Edge.mk' z)).1 h).mk'_app (wideSubcategory C E).ι)
  · intro h
    let j := Subcomplex.homOfLE ((le_wideSubcategory_iff C.core).mpr hE.core_obj_subset)
    let w : (C.core : SSet) _⦋1⦌ := ⟨z.val, h⟩
    exact (Edge.edge_mem_core_iff _).2 ((Edge.isEquivalence_of_kanComplex (Edge.mk' w)).mk'_app j)

namespace diagramAnima

lemma IsFamily.fixed_vertex {s : X ⊗ K ⟶ C} (h : IsFamily i a P s) (k : K _⦋0⦌) :
    i ≫ lift (𝟙 X) (const k) ≫ s = a := by
  have w := lift (𝟙 A) (const k) ≫= h.fixed
  rw [lift_whiskerRight_assoc, Category.id_comp, lift_fst_assoc, Category.id_comp] at w
  rwa [comp_lift_assoc, Category.comp_id, comp_const]

/-- In an invertible family, admissibility of a moving edge follows from
admissibility of that edge at the initial parameter. -/
lemma IsFamily.mem_pair {s : X ⊗ K ⟶ C} (h : IsFamily i a P s) (hE : IsGeometricSetup C E)
    (x : X _⦋1⦌) (k : K _⦋1⦌)
    (hx : (lift (𝟙 X) (const (K.δ 1 k)) ≫ s).app _ x ∈ E) :
    s.app _ (x, k) ∈ E := by
  have hc {B F : SSet.{u}} (b : B _⦋0⦌) (e : F _⦋1⦌) :
      B.σ 0 b = (const b).app _ e := by
    rw [σ_zero_eq_yonedaEquiv_const]
    rfl
  have t := (Edge.CompStruct.compId (Edge.mk' x)).tensor (Edge.CompStruct.idComp (Edge.mk' k))
  have hm := hE.mem_of_compStruct (t.map s)
  simp only [Edge.map_edge, Edge.tensor_edge, Edge.mk'_edge, Edge.id_edge] at hm
  rw [hc _ x, hc _ k] at hm
  exact hm hx (hE.mem_of_isEquivalence _ (h.invertible _ _))

lemma IsFamily.range_le_wide {s : X ⊗ K ⟶ C} (h : IsFamily i a P s)
    (hE : IsGeometricSetup C E)
    (hP : ∀ f, i ≫ f = a → P f → Subcomplex.range f ≤ wideSubcategory C E) :
    Subcomplex.range s ≤ wideSubcategory C E := by
  rw [range_le_wideSubcategory_iff]
  rintro ⟨x, k⟩
  exact h.mem_pair hE x k
    ((range_le_wideSubcategory_iff _).1 (hP _ (h.fixed_vertex _) (h.objects _)) x)

/-- Postcomposition of invertible families. -/
lemma IsFamily.postcomp {s : X ⊗ K ⟶ D} (h : IsFamily i b Q s)
    (g : D ⟶ C) (e : b ≫ g = a) (hQ : ∀ f, i ≫ f = b → Q f → P (f ≫ g)) :
    IsFamily i a P (s ≫ g) where
  fixed := by rw [← Category.assoc, h.fixed, Category.assoc, e]
  objects k := by
    rw [← Category.assoc]
    exact hQ _ (h.fixed_vertex k) (h.objects k)
  invertible x k := (h.invertible x k).mk'_app g

variable [Quasicategory C] [Quasicategory D]

/-- A functor respecting the boundary values and diagram predicates induces
a map between the corresponding relative diagram anima. -/
noncomputable def postcomp (g : D ⟶ C) (e : b ≫ g = a)
    (hQ : ∀ f, i ≫ f = b → Q f → P (f ≫ g)) :
    diagramAnima i b Q ⟶ diagramAnima i a P :=
  (homEquiv i a P).symm ⟨_, (homEquiv i b Q (𝟙 _)).property.postcomp g e hQ⟩

lemma homEquiv_postcomp (g : D ⟶ C) (e : b ≫ g = a)
    (hQ : ∀ f, i ≫ f = b → Q f → P (f ≫ g)) (f : K ⟶ diagramAnima i b Q) :
    (homEquiv i a P (f ≫ postcomp g e hQ)).val = (homEquiv i b Q f).val ≫ g := by
  rw [homEquiv_comp, postcomp, Equiv.apply_symm_apply]
  change X ◁ f ≫ (homEquiv i b Q (𝟙 _)).val ≫ g = _
  rw [← Category.assoc, ← homEquiv_comp, Category.comp_id]

instance mono_postcomp (g : D ⟶ C) [Mono g] (e : b ≫ g = a)
    (hQ : ∀ f, i ≫ f = b → Q f → P (f ≫ g)) : Mono (postcomp g e hQ) where
  right_cancellation {K} f f' h := by
    apply (homEquiv i b Q).injective
    apply Subtype.ext
    rw [← cancel_mono g, ← homEquiv_postcomp g e hQ, ← homEquiv_postcomp g e hQ, h]


variable {d : A ⟶ (wideSubcategory C E : SSet)}
  {R : (X ⟶ (wideSubcategory C E : SSet)) → Prop}

lemma IsFamily.of_wide {t : X ⊗ K ⟶ (wideSubcategory C E : SSet)}
    (h : IsFamily i a P (t ≫ (wideSubcategory C E).ι)) (hE : IsGeometricSetup C E)
    (e : d ≫ (wideSubcategory C E).ι = a)
    (hR : ∀ f, P (f ≫ (wideSubcategory C E).ι) → R f) : IsFamily i d R t where
  fixed := by
    rw [← cancel_mono (wideSubcategory C E).ι, Category.assoc, h.fixed, Category.assoc, e]
  objects k := hR _ (by rw [Category.assoc]; exact h.objects k)
  invertible x k := (Edge.edge_mem_core_iff _).mp
    ((hE.mem_core_wide_iff _).mpr ((Edge.edge_mem_core_iff _).mpr (h.invertible x k)))

/-- If the vertex predicate forces every edge into a geometric setup, the same
diagram anima can be computed in the admissible wide subcategory. -/
noncomputable def wideIso (hE : IsGeometricSetup C E)
    (e : d ≫ (wideSubcategory C E).ι = a)
    (hP : ∀ f, i ≫ f = a → P f → Subcomplex.range f ≤ wideSubcategory C E)
    (hR : ∀ f, R f ↔ P (f ≫ (wideSubcategory C E).ι)) :
    diagramAnima i d R ≅ diagramAnima i a P := by
  have := hE.quasicategory_wideSubcategory
  let g := postcomp (i := i) _ e (fun f _ ↦ (hR f).mp)
  let v := homEquiv i a P (𝟙 _)
  let t := Subcomplex.lift v.val (v.property.range_le_wide hE hP)
  have ht : IsFamily i d R t := IsFamily.of_wide
    (by rw [show t = _ from rfl, Subcomplex.lift_ι]; exact v.property) hE e
    (fun f ↦ (hR f).mpr)
  let u := (homEquiv i d R).symm ⟨t, ht⟩
  have hu : u ≫ g = 𝟙 _ := by
    apply (homEquiv i a P).injective
    apply Subtype.ext
    unfold u g
    rw [homEquiv_postcomp, Equiv.apply_symm_apply]
    exact Subcomplex.lift_ι v.val (v.property.range_le_wide hE hP)
  exact ⟨g, u, by rw [← cancel_mono g, Category.assoc, hu, Category.comp_id,
    Category.id_comp], hu⟩

lemma homEquiv_wideIso_hom [Quasicategory (wideSubcategory C E : SSet)]
    (hE : IsGeometricSetup C E) (e : d ≫ (wideSubcategory C E).ι = a)
    (hP : ∀ f, i ≫ f = a → P f → Subcomplex.range f ≤ wideSubcategory C E)
    (hR : ∀ f, R f ↔ P (f ≫ (wideSubcategory C E).ι)) (f : K ⟶ diagramAnima i d R) :
    (homEquiv i a P (f ≫ (wideIso hE e hP hR).hom)).val =
      (homEquiv i d R f).val ≫ (wideSubcategory C E).ι :=
  homEquiv_postcomp (i := i) _ e (fun f _ ↦ (hR f).mp) f

end diagramAnima

end SSet
