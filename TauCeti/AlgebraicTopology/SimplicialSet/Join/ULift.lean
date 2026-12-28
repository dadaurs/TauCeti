/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift

/-!
# Joins and universe lifts

The join of simplicial sets commutes with universe lifts.

* `SSet.JoinData.uliftEquiv`: join data on `X` with values in `K` and `L` correspond to join data on
  the universe lifts.
* `SSet.join.uliftIso`: the universe lift of `K ⋆ L` is the join of the universe lifts of `K` and
  `L`, compatibly with the inclusions of the two factors and with maps of the factors.
-/

public section

open CategoryTheory Opposite Simplicial

universe v u

namespace SSet

variable {X Y K L K' L' : SSet.{u}}

/-- The universe lift of a map to a standard simplex. -/
def uliftToStdSimplex {n : ℕ} (p : X ⟶ Δ[n]) : uliftFunctor.{v}.obj X ⟶ Δ[n] :=
  uliftFunctor.map p ≫ stdSimplexUliftIso.hom.app ⦋n⦌

lemma uliftToStdSimplex_app_apply {n : ℕ} (p : X ⟶ Δ[n]) {m : ℕ}
    (x : (uliftFunctor.{v}.obj X) _⦋m⦌) (j : Fin (m + 1)) :
    (uliftToStdSimplex p).app _ x j = p.app _ x.down j := by
  have h : (uliftToStdSimplex p).app _ x = ULift.up (p.app _ x.down).down :=
    stdSimplexUliftIso_hom_app_app_apply ⦋n⦌ (op ⦋m⦌) ((uliftFunctor.{v}.map p).app _ x)
  rw [h]
  rfl

lemma mem_joinFiber_uliftToStdSimplex_iff {n : ℕ} (p : X ⟶ Δ[n]) (e : Fin (n + 1))
    {m : SimplexCategoryᵒᵖ} (x : (uliftFunctor.{v}.obj X).obj m) :
    x ∈ (joinFiber (uliftToStdSimplex p) e).obj m ↔ x.down ∈ (joinFiber p e).obj m := by
  induction m using Opposite.rec with | op m
  induction m using SimplexCategory.rec with | _ m
  simp only [mem_joinFiber_iff, uliftToStdSimplex_app_apply]

lemma uliftToStdSimplex_const {n : ℕ} (j : Fin (n + 1)) :
    uliftToStdSimplex.{v} (const (stdSimplex.const n j _) : X ⟶ Δ[n]) =
      const (stdSimplex.const n j _) := by
  ext m x
  induction m using Opposite.rec with | op m
  induction m using SimplexCategory.rec with | _ m
  refine stdSimplex.ext _ _ fun i ↦ ?_
  exact (uliftToStdSimplex_app_apply _ x i).trans
    ((stdSimplex.const_app_apply _ _ _).trans (stdSimplex.const_app_apply _ _ _).symm)

/-- Every map from a universe lift to a standard simplex is the universe lift of a map. -/
noncomputable def uliftToStdSimplexEquiv (X : SSet.{u}) (n : ℕ) :
    (X ⟶ (Δ[n] : SSet.{u})) ≃ (uliftFunctor.{v}.obj X ⟶ Δ[n]) where
  toFun := uliftToStdSimplex
  invFun p := uliftFunctor.preimage (p ≫ stdSimplexUliftIso.inv.app ⦋n⦌)
  left_inv p := by simp [uliftToStdSimplex]
  right_inv p := by simp [uliftToStdSimplex]

/-- The universe lift preserves monomorphisms. -/
instance mono_uliftFunctor_map (f : X ⟶ Y) [Mono f] : Mono (uliftFunctor.{v}.map f) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
  exact ULift.down_injective ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 ‹_› n)
    (congrArg ULift.down h))

namespace JoinData

/-- The universe lift of join data. -/
def ulift (d : JoinData X K L) :
    JoinData (uliftFunctor.{v}.obj X) (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.obj L) where
  p := uliftToStdSimplex d.p
  left :=
    { app := fun m ↦ ↾fun x ↦ ULift.up
        (d.left.app m ⟨x.val.down, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).1 x.property⟩)
      naturality := fun m m' f ↦ by
        ext x
        exact congrArg ULift.up (NatTrans.naturality_apply d.left f
          ⟨x.val.down, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).1 x.property⟩) }
  right :=
    { app := fun m ↦ ↾fun x ↦ ULift.up
        (d.right.app m ⟨x.val.down, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).1 x.property⟩)
      naturality := fun m m' f ↦ by
        ext x
        exact congrArg ULift.up (NatTrans.naturality_apply d.right f
          ⟨x.val.down, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).1 x.property⟩) }

/-- Join data with a prescribed lift. -/
def ofUlift (p : X ⟶ Δ[1])
    (l : (joinFiber (uliftToStdSimplex.{v} p) 0 : SSet) ⟶ uliftFunctor.{v}.obj K)
    (r : (joinFiber (uliftToStdSimplex.{v} p) 1 : SSet) ⟶ uliftFunctor.{v}.obj L) :
    JoinData X K L where
  p := p
  left :=
    { app := fun m ↦ ↾fun x ↦ (l.app m
        ⟨ULift.up x.val, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 x.property⟩).down
      naturality := fun m m' f ↦ by
        ext x
        exact congrArg ULift.down (NatTrans.naturality_apply l f
          ⟨ULift.up x.val, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 x.property⟩) }
  right :=
    { app := fun m ↦ ↾fun x ↦ (r.app m
        ⟨ULift.up x.val, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 x.property⟩).down
      naturality := fun m m' f ↦ by
        ext x
        exact congrArg ULift.down (NatTrans.naturality_apply r f
          ⟨ULift.up x.val, (mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 x.property⟩) }

lemma ulift_injective : Function.Injective
    (ulift.{v} : JoinData X K L → JoinData _ _ _) := fun d d' h ↦ by
  refine ext ((uliftToStdSimplexEquiv.{v} X 1).injective congr(($h).p)) (fun n x hx hx' ↦ ?_)
    fun n x hx hx' ↦ ?_
  · exact congrArg ULift.down (congr_left_app h (ULift.up x)
      ((mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 hx)
      ((mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 hx'))
  · exact congrArg ULift.down (congr_right_app h (ULift.up x)
      ((mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 hx)
      ((mem_joinFiber_uliftToStdSimplex_iff _ _ _).2 hx'))

lemma ulift_surjective : Function.Surjective
    (ulift.{v} : JoinData X K L → JoinData _ _ _) := fun ⟨p, l, r⟩ ↦ by
  obtain ⟨p, rfl⟩ := (uliftToStdSimplexEquiv.{v} X 1).surjective p
  exact ⟨ofUlift p l r, rfl⟩

lemma ulift_precomp (d : JoinData X K L) (g : Y ⟶ X) :
    (d.precomp g).ulift = d.ulift.precomp (uliftFunctor.{v}.map g) :=
  (rfl)

lemma ulift_postcomp (d : JoinData X K L) (f : K ⟶ K') (g : L ⟶ L') :
    (d.postcomp f g).ulift =
      d.ulift.postcomp (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) :=
  ext ((congrArg uliftToStdSimplex (postcomp_p d f g)).trans
      (postcomp_p d.ulift (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g)).symm)
    (fun _ _ _ _ ↦ (congrArg ULift.up (postcomp_left_app d f g _ _)).trans
      (postcomp_left_app d.ulift (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) _ _).symm)
    fun _ _ _ _ ↦ (congrArg ULift.up (postcomp_right_app d f g _ _)).trans
      (postcomp_right_app d.ulift (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) _ _).symm

end JoinData

namespace join

/-- The join of two isomorphisms is an isomorphism. -/
instance isIso_map (f : K ⟶ K') (g : L ⟶ L') [IsIso f] [IsIso g] : IsIso (map f g) :=
  ⟨map (inv f) (inv g), by simp [← map_comp], by simp [← map_comp]⟩

variable (K L) in
/-- The comparison from the universe lift of a join to the join of the universe lifts. -/
def uliftHom : uliftFunctor.{v}.obj (join K L) ⟶
    join (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.obj L) :=
  homEquiv.symm (univ K L).ulift

lemma homEquiv_uliftFunctor_map_comp_uliftHom (F : X ⟶ join K L) :
    homEquiv (uliftFunctor.{v}.map F ≫ uliftHom K L) = (homEquiv F).ulift := by
  rw [homEquiv_comp, uliftHom, Equiv.apply_symm_apply, homEquiv_apply, JoinData.ulift_precomp]

/-- A map from a universe lift is an isomorphism if it is bijective on the maps from universe
lifts. -/
lemma _root_.SSet.isIso_of_bijective_uliftFunctor_map_comp {Z : SSet.{max u v}}
    (g : uliftFunctor.{v}.obj X ⟶ Z)
    (hg : ∀ W : SSet.{u}, Function.Bijective
      fun F : W ⟶ X ↦ (uliftFunctor.{v}.map F ≫ g : uliftFunctor.{v}.obj W ⟶ Z)) : IsIso g := by
  refine NatTrans.isIso_iff_isIso_app _ |>.2 fun ⟨m⟩ ↦ (isIso_iff_bijective _).2 ?_
  let e := stdSimplexUliftIso.{u, v}.app m
  have h (F : stdSimplex.{u}.obj m ⟶ X) :
      yonedaEquiv (e.inv ≫ uliftFunctor.{v}.map F ≫ g) = g.app _ (ULift.up (yonedaEquiv F)) := by
    rw [← Category.assoc, yonedaEquiv_comp]
    refine congrArg (g.app (op m)) ?_
    refine (yonedaEquiv_comp _ _).trans ?_
    exact (congrArg (fun z : ULift.{v} ((stdSimplex.{u}.obj m).obj (op m)) ↦
      ULift.up.{v} (F.app (op m) z.down))
      (stdSimplexUliftIso_inv_app_app_apply m (op m) (yonedaEquiv (𝟙 _)))).trans
      (congrArg ULift.up ((yonedaEquiv_comp _ _).symm.trans
        (congrArg yonedaEquiv (Category.id_comp F))))
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    obtain ⟨F, rfl⟩ := yonedaEquiv.surjective a
    obtain ⟨F', rfl⟩ := yonedaEquiv.surjective b
    have := (hg _).1 ((cancel_epi e.inv).1 (yonedaEquiv.injective ((h F).trans
      (hab.trans (h F').symm))))
    rw [this]
  · intro z
    obtain ⟨F, rfl⟩ := yonedaEquiv.surjective z
    obtain ⟨F', hF'⟩ := (hg _).2 (e.hom ≫ F)
    refine ⟨ULift.up (yonedaEquiv F'), ?_⟩
    rw [← h]
    exact congrArg _ ((congrArg (e.inv ≫ ·) hF').trans (e.inv_hom_id_assoc F))

instance : IsIso (uliftHom.{v} K L) :=
  isIso_of_bijective_uliftFunctor_map_comp _ fun W ↦ by
    have : (fun F : W ⟶ join K L ↦ uliftFunctor.{v}.map F ≫ uliftHom K L) =
        homEquiv.symm ∘ JoinData.ulift ∘ homEquiv := funext fun F ↦ by
      rw [Function.comp_apply, Function.comp_apply, ← homEquiv_uliftFunctor_map_comp_uliftHom,
        Equiv.symm_apply_apply]
    rw [this]
    exact homEquiv.symm.bijective.comp
      (Function.Bijective.comp ⟨JoinData.ulift_injective, JoinData.ulift_surjective⟩
        homEquiv.bijective)

variable (K L) in
/-- The universe lift commutes with joins. -/
noncomputable def uliftIso : uliftFunctor.{v}.obj (join K L) ≅
    join (uliftFunctor.{v}.obj K) (uliftFunctor.{v}.obj L) :=
  asIso (uliftHom K L)

/-- The isomorphism `uliftIso` is compatible with maps of the factors. -/
@[reassoc]
lemma uliftFunctor_map_map_comp_uliftIso_hom (f : K ⟶ K') (g : L ⟶ L') :
    uliftFunctor.{v}.map (map f g) ≫ (uliftIso K' L').hom =
      (uliftIso K L).hom ≫ map (uliftFunctor.{v}.map f) (uliftFunctor.{v}.map g) := by
  apply homEquiv.injective
  refine (homEquiv_uliftFunctor_map_comp_uliftHom _).trans ?_
  rw [homEquiv_comp_map, ← Category.id_comp (map f g), homEquiv_comp_map, homEquiv_id,
    JoinData.ulift_postcomp]
  exact congrArg (JoinData.postcomp · _ _) (homEquiv.apply_symm_apply _).symm

variable (K L) in
/-- The isomorphism `uliftIso` is compatible with the inclusion of the first factor. -/
@[reassoc (attr := simp)]
lemma uliftFunctor_map_inl_comp_uliftIso_hom :
    uliftFunctor.{v}.map (inl K L) ≫ (uliftIso K L).hom = inl _ _ := by
  apply homEquiv.injective
  refine (homEquiv_uliftFunctor_map_comp_uliftHom _).trans (JoinData.ext ?_ ?_ ?_)
  · rw [homEquiv_p, inl_π]
    change uliftToStdSimplex _ = _
    rw [homEquiv_p, inl_π, uliftToStdSimplex_const]
  · intro n x hx hx'
    rw [homEquiv_inl_left_app]
    exact congrArg ULift.up (homEquiv_inl_left_app x.down _)
  · intro n x hx hx'
    simp at hx'

variable (K L) in
/-- The isomorphism `uliftIso` is compatible with the inclusion of the second factor. -/
@[reassoc (attr := simp)]
lemma uliftFunctor_map_inr_comp_uliftIso_hom :
    uliftFunctor.{v}.map (inr K L) ≫ (uliftIso K L).hom = inr _ _ := by
  apply homEquiv.injective
  refine (homEquiv_uliftFunctor_map_comp_uliftHom _).trans (JoinData.ext ?_ ?_ ?_)
  · rw [homEquiv_p, inr_π]
    change uliftToStdSimplex _ = _
    rw [homEquiv_p, inr_π, uliftToStdSimplex_const]
  · intro n x hx hx'
    simp at hx'
  · intro n x hx hx'
    rw [homEquiv_inr_right_app]
    exact congrArg ULift.up (homEquiv_inr_right_app x.down _)

end join

end SSet
