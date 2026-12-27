/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialNerve.Projection
public import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Embeddings of simplicial categories

Let `I : D ⥤ C` be a simplicial functor which is injective on objects and a monomorphism on mapping
simplicial sets. Then a simplicial functor to `C` whose values on objects and on mapping simplicial
sets lie in the image of `I` factors uniquely through `I`. In particular `I` induces a monomorphism
of simplicial nerves.

## Main results

* `CategoryTheory.SimplicialNerve.exists_comp_eq`: the factorization.
* `CategoryTheory.SimplicialNerve.comp_injective`: its uniqueness.
* `CategoryTheory.SimplicialNerve.mono_simplicialNerveMap`.
-/

public section

universe v u u' w

open CategoryTheory EnrichedCategory SimplicialCategory MonoidalCategory Opposite Simplicial SSet

namespace SSet

/-- A map whose values lie in the image of a monomorphism factors through it. -/
lemma exists_comp_eq_of_mono {X Y T : SSet.{v}} (i : X ⟶ Y) [Mono i] (f : T ⟶ Y)
    (h : ∀ n (x : T.obj n), ∃ y, i.app n y = f.app n x) : ∃ g : T ⟶ X, g ≫ i = f := by
  choose g hg using h
  have hi (n) : Function.Injective (i.app n) := (mono_iff_injective _).1 inferInstance
  exact ⟨{ app n := ↾g n
           naturality m n φ := by
             ext x
             apply hi
             refine (hg _ _).trans ((NatTrans.naturality_apply f φ x).trans ?_)
             rw [← hg]
             exact (NatTrans.naturality_apply i φ _).symm }, by
    ext n x
    exact hg n x⟩

end SSet

namespace CategoryTheory.SimplicialNerve

variable {A : Type w} [EnrichedCategory SSet.{v} A] {D : Type u'} [EnrichedCategory SSet.{v} D]
  {C : Type u} [EnrichedCategory SSet.{v} C] (I : EnrichedFunctor SSet.{v} D C)
  [∀ a b, Mono (I.map a b)]

/-- A simplicial functor whose values lie in the image of the embedding `I` factors through it. -/
theorem exists_comp_eq (G : EnrichedFunctor SSet.{v} A C) (o : A → D)
    (ho : ∀ a, I.obj (o a) = G.obj a)
    (h : ∀ a b n (x : (a ⟶[SSet] b).obj n), ∃ y : (o a ⟶[SSet] o b).obj n,
      HEq ((I.map _ _).app n y) ((G.map a b).app n x)) :
    ∃ G' : EnrichedFunctor SSet.{v} A D, G'.comp SSet I = G := by
  obtain ⟨obj, map, map_id, map_comp⟩ := G
  obtain rfl : (fun a ↦ I.obj (o a)) = obj := funext ho
  choose m hm using fun a b ↦ exists_comp_eq_of_mono (I.map (o a) (o b)) (map a b) fun n x ↦ by
    obtain ⟨y, hy⟩ := h a b n x
    exact ⟨y, eq_of_heq hy⟩
  refine ⟨{ obj := o, map := m, map_id := fun a ↦ ?_, map_comp := fun a b c ↦ ?_ }, ?_⟩
  · rw [← cancel_mono (I.map _ _), Category.assoc, hm, map_id, I.map_id]
  · rw [← cancel_mono (I.map _ _), Category.assoc, hm, map_comp, Category.assoc, I.map_comp,
      ← hm, ← hm, tensorHom_comp_tensorHom_assoc]
  · obtain rfl : (fun a b ↦ m a b ≫ I.map (o a) (o b)) = map := funext fun a ↦ funext fun b ↦ hm a b
    rfl

/-- The factorization through an embedding is unique. -/
theorem comp_injective (hI : Function.Injective I.obj) {F G : EnrichedFunctor SSet.{v} A D}
    (h : F.comp SSet I = G.comp SSet I) : F = G := by
  obtain ⟨o, m, m_id, m_comp⟩ := F
  obtain ⟨o', m', m'_id, m'_comp⟩ := G
  obtain rfl : o = o' := funext fun a ↦ hI (congrArg (fun H ↦ H.obj a) h)
  obtain rfl : m = m' := by
    have h' := eq_of_heq (EnrichedFunctor.mk.inj h).2
    funext a b
    rw [← cancel_mono (I.map _ _)]
    exact congrFun (congrFun h' a) b
  rfl

/-- An embedding of simplicial categories induces a monomorphism of simplicial nerves. -/
theorem mono_simplicialNerveMap {D : Type u} [Category.{v} D] [SimplicialCategory D]
    {C : Type u} [Category.{v} C] [SimplicialCategory C] (I : EnrichedFunctor SSet.{v} D C)
    [∀ a b, Mono (I.map a b)] (hI : Function.Injective I.obj) : Mono (simplicialNerveMap I) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun n ↦ (mono_iff_injective _).2 fun F G h ↦ comp_injective I hI ?_
  rwa [simplicialNerveMap_app, simplicialNerveMap_app] at h

section Fiber

private lemma eqToHom_eq_comp_map {B : Type w} [SmallCategory B]
    (y : (nerve B) _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    {i j : Fin (n.unop.len + 1)} (f : i ⟶ j) {x x' : B}
    (h : x = ((nerve B).map (SimplexCategory.const n.unop ⦋0⦌ 0).op y).obj i)
    (h' : ((nerve B).map (SimplexCategory.const n.unop ⦋0⦌ 0).op y).obj j = x') (h'' : x = x') :
    eqToHom h ≫ ((nerve B).map (SimplexCategory.const n.unop ⦋0⦌ 0).op y).map f ≫ eqToHom h' =
      eqToHom h'' := by
  have h₁ : ((nerve B).map (SimplexCategory.const n.unop ⦋0⦌ 0).op y).map f = 𝟙 _ := y.map_id _
  subst h h'
  rw [h₁]
  exact (Category.id_comp _).trans (Category.id_comp _)

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {C : Type u} [Category.{v} C]
  [SimplicialCategory C] {B : Type (max u v)} [SmallCategory B] (π : C ⥤ B) [IsLocallyConstant π]
  {I : EnrichedFunctor SSet.{v} D C} [∀ a b, Mono (I.map a b)] {b : B}
  (h₀ : ∀ d, π.obj (I.obj d) = b)

omit [∀ a b, Mono (I.map a b)] in
/-- An embedding with values over an object `b` and its identity induces a map to the fiber. -/
lemma simplicialNerveMap_projection
    (h : ∀ d d' (y : (d ⟶[SSet] d') _⦋0⦌), π.map ((homEquiv' _ _).symm ((I.map d d').app _ y)) =
      eqToHom ((h₀ d).trans (h₀ d').symm)) :
    simplicialNerveMap I ≫ projection π = const (nerveEquiv.symm b) := by
  ext n G
  refine (congrArg ((projection π).app n) (simplicialNerveMap_app I n G)).trans ?_
  refine Functor.ext (fun i ↦ h₀ _) fun i j f ↦ ?_
  refine .trans (congrArg π.map ((Equiv.eq_symm_apply _).2 (homEquiv'_toFunctor_map _ _))) ?_
  exact (h _ _ _).trans (eqToHom_eq_comp_map (nerveEquiv.symm b) f _ _ _).symm

/-- **The fiber of the projection.** Let `I` be an embedding of simplicial categories whose image
consists of the objects over `b` and of the simplices over its identity. Then the simplicial nerve
of the source of `I` is the fiber of the projection over `b`. -/
theorem exists_iso_fiber (hI : Function.Injective I.obj)
    (h₁ : ∀ X, π.obj X = b → ∃ d, I.obj d = X)
    (h₂ : ∀ d d' n (x : (I.obj d ⟶[SSet] I.obj d').obj n),
      (∀ v : ⦋0⦌ ⟶ n.unop, π.map ((homEquiv' _ _).symm ((sHom _ _).map v.op x)) =
        eqToHom ((h₀ d).trans (h₀ d').symm)) → ∃ y, (I.map d d').app n y = x)
    (h₃ : ∀ d d' (y : (d ⟶[SSet] d') _⦋0⦌), π.map ((homEquiv' _ _).symm ((I.map d d').app _ y)) =
      eqToHom ((h₀ d).trans (h₀ d').symm)) :
    ∃ e : SimplicialNerve D ≅ fiber (projection π) (nerveEquiv.symm b),
      e.hom ≫ (fiber (projection π) (nerveEquiv.symm b)).ι = simplicialNerveMap I := by
  let L := fiber.lift (simplicialNerveMap I) (projection π) _
    (simplicialNerveMap_projection π h₀ h₃)
  have hL : L ≫ (fiber (projection π) (nerveEquiv.symm b)).ι = simplicialNerveMap I :=
    fiber.lift_ι _ _ _ _
  have := mono_simplicialNerveMap I hI
  have : Mono L := mono_of_mono_fac hL
  have : Epi L := by
    rw [NatTrans.epi_iff_epi_app]
    refine fun n ↦ (epi_iff_surjective _).2 fun G ↦ ?_
    have hG := (mem_fiber_iff _ _ _).1 G.property
    choose o ho using fun a ↦ h₁ (G.val.obj a) (Functor.congr_obj hG a.as.down)
    have key {X X' : C} {d d' : D} (hd : I.obj d = X) (hd' : I.obj d' = X')
        (hX : π.obj X = π.obj X') (n) (x : (X ⟶[SSet] X').obj n)
        (hx : ∀ v : ⦋0⦌ ⟶ n.unop, π.map ((homEquiv' _ _).symm ((sHom _ _).map v.op x)) =
          eqToHom hX) : ∃ y : (d ⟶[SSet] d').obj n, HEq ((I.map _ _).app n y) x := by
      subst hd hd'
      obtain ⟨y, hy⟩ := h₂ _ _ _ _ hx
      exact ⟨y, heq_of_eq hy⟩
    obtain ⟨G', hG'⟩ := exists_comp_eq I G.val o ho fun a a' m x ↦ by
      refine key (ho a) (ho a') ((Functor.congr_obj hG a.as.down).trans
        (Functor.congr_obj hG a'.as.down).symm) m _ fun v ↦ ?_
      let p : (a ⟶[SSet] a') _⦋0⦌ := (a ⟶[SSet] a').map v.op x
      have h : a.as ⟶ a'.as := homOfLE ((nerveEquiv p).left_le _ (nerveEquiv p).right)
      refine (congrArg (fun z ↦ π.map ((homEquiv' _ _).symm z))
        (NatTrans.naturality_apply (G.val.map a a') v.op x).symm).trans ?_
      refine (map_app_path π G.val p h).trans ?_
      exact (Functor.congr_hom hG (homOfLE (leOfHom h : a.as ≤ a'.as) :
        a.as.down ⟶ a'.as.down)).trans (eqToHom_eq_comp_map _ _ _ _ _)
    refine ⟨G', Subtype.ext ?_⟩
    exact (congrArg (fun k ↦ k.app n G') hL).trans
      ((simplicialNerveMap_app _ _ _).trans hG')
  have : IsIso L := isIso_of_mono_of_epi L
  exact ⟨asIso L, hL⟩

end Fiber

end CategoryTheory.SimplicialNerve

end
