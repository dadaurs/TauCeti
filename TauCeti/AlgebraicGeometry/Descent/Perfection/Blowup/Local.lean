/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.RelativeFrobeniusTrivialization
public import TauCeti.AlgebraicGeometry.Descent.Perfection.Prestack
public import TauCeti.AlgebraicGeometry.Descent.PerfectionFppf
public import TauCeti.AlgebraicGeometry.Sites.VTopologyBlowupSquare
public import TauCeti.AlgebraicGeometry.VectorBundle.LocalTrivialization
public import TauCeti.CategoryTheory.Sites.Descent.EssImageOfHom
public import TauCeti.CategoryTheory.Sites.Descent.HomOfSquare

/-!
# Descent data for a blowup and its centre are effective near the centre

Let `p` be a prime and `C_p` the category of quasi-compact quasi-separated schemes over `𝔽_p`
(`AlgebraicGeometry.QCQSCharPScheme`). Consider an abstract blowup square of `C_p`
```
E --a--> X
|        |
q        f
v        v
Z --j--> S
```
with `S` locally Noetherian, in which the exceptional divisor `E` is the closed subscheme of an
effective Cartier ideal sheaf `J` on `X` whose class is relatively ample for `f`. The model case
is the blowup of `S` in an ideal sheaf, with `Z` its centre. Let `D` be a descent datum relative
to the pair `{f, j}` for the pseudofunctor `U ↦ Vect(U^perf)` of finite locally free modules on
the perfection. It consists of a vector bundle `M` on `X^perf`, a vector bundle `N` on `Z^perf`
and transition isomorphisms, among them `φ : a^* M ≅ q^* N` on `E^perf`.

This file shows that `D` is effective locally on `S` near every point of the centre: every point
`j z` has an open neighbourhood `U` in `S` such that the restriction of `D` along every morphism
`T ⟶ S` of `C_p` with image in `U`, to every family of morphisms to `T` equipped with morphisms
to `X` or `Z`, comes from a vector bundle on `T^perf`
(`exists_opens_essImage_toDescentData_pullFunctor_obj_of_isAbstractBlowupSquare`, in the namespace
`AlgebraicGeometry.QCQSCharPScheme`).
Away from the centre the morphism `f` has a section and the corresponding statement is formal
(`CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_pullFunctor_obj_of_comp_eq`);
the two statements together, with Zariski descent on `S`, give effective descent for `{f, j}`.

## Outline of the proof

Choose an affine open `V` of `S` containing `j z` over which `N` is trivial, say
`β : 𝒪^I ≅ N` on the perfection of `j⁻¹(V)`
(`AlgebraicGeometry.Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis`). The
restriction of the square over `V` is an abstract blowup square
(`AlgebraicGeometry.IsAbstractBlowupSquare.exists_restrict_comap`). On the perfection of its
exceptional divisor, `β` and the transition `φ` trivialize `M`. As the exceptional divisor is
relatively ample, the inverse of that trivialization is the restriction of a morphism
`σ : 𝒪^I ⟶ M` on the perfection of `f⁻¹(V)`, and `σ` is an isomorphism over an open `U` of `S`
containing the points of `V` whose fibre lies in the exceptional divisor
(`exists_pullbackFreeHom_perfection_eq_and_isIso_of_isAffineOpen`, in the namespace
`AlgebraicGeometry.Scheme.IdealSheafData`).
The fibre of every point of the centre does, as `E` is the fibre product of `X` and `Z` over
`S`.

By construction `σ` and `β` are compatible with the transitions over the exceptional divisor.
For an abstract blowup square this is enough for them to form a morphism of descent data from the
descent datum of the free module `𝒪^I` on the perfection of `V` to the restriction of `D` over `V`
(`CategoryTheory.Pseudofunctor.DescentData.exists_hom_of_isPullback_of_square`), because
`X ×_S X` is covered for the v-topology by the diagonal and the part over `Z`. The components of
this morphism become isomorphisms after pullback along every morphism lying over `U`. Hence the
restriction of `D` along a morphism with image in `U ∩ V` is isomorphic to a restriction of an
effective descent datum
(`CategoryTheory.Pseudofunctor.DescentData.essImage_toDescentData_pullFunctor_obj_of_hom`).

## Main statements

* `AlgebraicGeometry.IsAbstractBlowupSquare.exists_restrict_comap`: the restriction over an open
  of the base of an abstract blowup square with exceptional divisor `V(J)` is an abstract blowup
  square with exceptional divisor cut out by the restriction of `J`.
* `AlgebraicGeometry.Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis`: a finite
  locally free module on the perfection of `Z` is free over the preimage of a member of any
  basis of opens of `S`, for `j : Z ⟶ S` inducing the topology of `Z`.
* `exists_opens_essImage_toDescentData_pullFunctor_obj_of_isAbstractBlowupSquare`, in the
  namespace `AlgebraicGeometry.QCQSCharPScheme`: the local effectivity of descent data near the
  centre.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*,
  Invent. Math. 209 (2017), Section 4, Theorem 4.1, for descent of vector bundles on perfect
  schemes along abstract blowup squares.
* The Stacks Project, Chapter 8, *Stacks*, Section 8.3, *Descent data in fibred categories*.
-/

public section

universe t u

open CategoryTheory Limits Opposite Topology WalkingPair
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace AlgebraicGeometry

/-! ### Abstract blowup squares whose exceptional divisor is cut out by an ideal sheaf -/

namespace IsAbstractBlowupSquare

variable {X Z S : Scheme.{u}} {f : X ⟶ S} {i : Z ⟶ S} {J : X.IdealSheafData}
  {q : J.subscheme ⟶ Z}

/-- The restriction over an open `V` of the base of an abstract blowup square whose exceptional
divisor is the closed subscheme of an ideal sheaf `J` is an abstract blowup square whose
exceptional divisor is the closed subscheme of the restriction of `J`. Compare
`AlgebraicGeometry.IsAbstractBlowupSquare.restrict`, where the exceptional divisor of the
restriction is an open subscheme of the exceptional divisor. -/
theorem exists_restrict_comap (h : IsAbstractBlowupSquare J.subschemeι q f i) (V : S.Opens) :
    ∃ b : (J.comap (f ⁻¹ᵁ V).ι).subscheme ⟶ (i ⁻¹ᵁ V).toScheme,
      IsAbstractBlowupSquare (J.comap (f ⁻¹ᵁ V).ι).subschemeι b (f ∣_ V) (i ∣_ V) := by
  have hX := (isPullback_morphismRestrict f V).flip
  have hZ := (isPullback_morphismRestrict i V).flip
  -- The exceptional divisor of the restriction is the fibre product of `f⁻¹(V)` and `Z` over `S`.
  have hE := (J.isPullback_comap_subschemeι (f ⁻¹ᵁ V).ι).paste_vert h.isPullback
  rw [← morphismRestrict_ι] at hE
  refine ⟨hZ.lift _ _ (hE.w.symm.trans (Category.assoc _ _ _).symm),
    h.of_isPullback hX hZ (IsPullback.of_right ?_ ?_ hZ).flip⟩
  · rw [hZ.lift_fst]
    exact hE.flip
  · exact hZ.lift_snd _ _ _

end IsAbstractBlowupSquare

/-! ### Trivializing a module on the perfection over a member of a basis -/

/-- Let `Z` be a scheme over `𝔽_p`, `j : Z ⟶ S` a morphism that induces the topology of `Z`, for
instance a closed immersion, and `B` a basis of opens of `S`, for instance the affine opens. For
every point `z` of `Z`, a given finite locally free module on the perfection of `Z` is free of
finite rank on the perfection of the open subscheme `j⁻¹(V)` of `Z`, for some member `V` of `B`
containing `j z`. -/
theorem Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis {Z S : Scheme.{u}}
    (j : Z ⟶ S) (hj : IsInducing j) {B : Set S.Opens} (hB : TopologicalSpace.Opens.IsBasis B)
    (p : ℕ) [Fact p.Prime] (hZ : (p : Γ(Z, ⊤)) = 0) {N : (Z.perfection p hZ).Modules}
    (hN : isFiniteLocallyFree (Z.perfection p hZ) N) (z : Z) :
    ∃ V ∈ B, j z ∈ V ∧ ∃ I : Type u, Finite I ∧
      Nonempty ((pullback ((j ⁻¹ᵁ V).ι.perfection p
        (natCast_eq_zero_of_hom (j ⁻¹ᵁ V).ι hZ) hZ)).obj N ≅ SheafOfModules.free I) := by
  obtain ⟨z, rfl⟩ := (Z.fromPerfection p hZ).surjective z
  obtain ⟨W, hzW, I, hI, ⟨e⟩⟩ := (isFiniteLocallyFree_iff_forall_exists_iso_free N).mp hN z
  -- The preimages of the members of `B` form a basis of the perfection of `Z`.
  have hind : IsInducing (Z.fromPerfection p hZ ≫ j) :=
    hj.comp (IsUniversalHomeomorphism.isHomeomorph (Z.fromPerfection p hZ)).isInducing
  obtain ⟨_, ⟨_, ⟨V, hV, rfl⟩, rfl⟩, hzV, hVW⟩ :=
    (hind.isTopologicalBasis hB).exists_subset_of_mem_open hzW W.isOpen
  refine ⟨V, hV, hzV, I, hI, nonempty_pullback_iso_free_of_range_subset
    (((restrictFunctorIsoPullback W.ι).app N).symm ≪≫ e) _ ?_⟩
  rintro _ ⟨y, rfl⟩
  -- The perfection of the inclusion of `j⁻¹(V)` lies over that inclusion.
  refine hVW ((Hom.mem_preimage (f := Z.fromPerfection p hZ) (U := j ⁻¹ᵁ V)).2 ?_)
  rw [← Hom.comp_apply, Hom.perfection_fromPerfection, Hom.comp_apply]
  exact Subtype.property _

namespace QCQSCharPScheme

open Scheme.Modules Pseudofunctor

variable {p : ℕ}

noncomputable section

/-! ### Restriction of a pair of morphisms of `C_p` over a quasi-compact open -/

section Restrict

/-- A quasi-compact open subscheme of an object of `C_p`, as an object of `C_p`. -/
private def opensObj (X : QCQSCharPScheme.{u} p) (W : X.obj.Opens)
    (hW : IsCompact (W : Set X.obj)) : QCQSCharPScheme.{u} p :=
  ⟨W.toScheme,
    have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
    X.property.of_hom_of_compactSpace W.ι⟩

/-- The inclusion of a quasi-compact open subscheme of an object of `C_p`. -/
private def opensι (X : QCQSCharPScheme.{u} p) (W : X.obj.Opens)
    (hW : IsCompact (W : Set X.obj)) : opensObj X W hW ⟶ X :=
  ObjectProperty.homMk W.ι

/-- A morphism to an object of `C_p` with image in a quasi-compact open `W` factors through
`W`. -/
private lemma exists_comp_opensι_eq (X : QCQSCharPScheme.{u} p) (W : X.obj.Opens)
    (hW : IsCompact (W : Set X.obj)) {T : QCQSCharPScheme.{u} p} (c : T ⟶ X)
    (hc : Set.range c.hom ⊆ W) : ∃ l : T ⟶ opensObj X W hW, l ≫ opensι X W hW = c := by
  rw [← Scheme.Opens.range_ι] at hc
  exact ⟨ObjectProperty.homMk (IsOpenImmersion.lift W.ι c.hom hc : T.obj ⟶ W.toScheme),
    ObjectProperty.hom_ext _ (IsOpenImmersion.lift_fac W.ι c.hom hc)⟩

/-- The inclusion of a quasi-compact open subscheme of an object of `C_p` is a monomorphism. -/
private instance (X : QCQSCharPScheme.{u} p) (W : X.obj.Opens)
    (hW : IsCompact (W : Set X.obj)) : Mono (opensι X W hW) :=
  (Scheme.isQCQSCharP p).ι.mono_of_mono_map (inferInstanceAs (Mono W.ι))

variable {X Z S : QCQSCharPScheme.{u} p}

/-- The preimage of a quasi-compact open `V` of `S` under a morphism `g : X ⟶ S` of `C_p`, as an
object of `C_p`. -/
private abbrev restrictObj (g : X ⟶ S) (V : S.obj.Opens) (hV : IsCompact (V : Set S.obj)) :
    QCQSCharPScheme.{u} p :=
  opensObj X (g.hom ⁻¹ᵁ V) (g.hom.isCompact_preimage hV)

/-- The inclusion of the preimage of a quasi-compact open `V` of `S` under `g : X ⟶ S`. -/
private abbrev restrictι (g : X ⟶ S) (V : S.obj.Opens) (hV : IsCompact (V : Set S.obj)) :
    restrictObj g V hV ⟶ X :=
  opensι X (g.hom ⁻¹ᵁ V) (g.hom.isCompact_preimage hV)

/-- The restriction of a morphism `g : X ⟶ S` of `C_p` over a quasi-compact open `V` of `S`. -/
private def restrictHom (g : X ⟶ S) (V : S.obj.Opens) (hV : IsCompact (V : Set S.obj)) :
    restrictObj g V hV ⟶ opensObj S V hV :=
  ObjectProperty.homMk (g.hom ∣_ V)

/-- The restriction of `g` over `V` lies over `g`. -/
private lemma restrictι_comp (g : X ⟶ S) (V : S.obj.Opens) (hV : IsCompact (V : Set S.obj)) :
    restrictι g V hV ≫ g = restrictHom g V hV ≫ opensι S V hV :=
  ObjectProperty.hom_ext _ (morphismRestrict_ι g.hom V).symm

variable (f : X ⟶ S) (j : Z ⟶ S) (V : S.obj.Opens) (hV : IsCompact (V : Set S.obj))

/-- The inclusions of the restrictions of `X` and `Z` over a quasi-compact open `V` of `S`. -/
private def pairRestrictι :
    ∀ k, pairFunction (restrictObj f V hV) (restrictObj j V hV) k ⟶ pairFunction X Z k
  | left => restrictι f V hV
  | right => restrictι j V hV

/-- The restrictions of `f` and `j` over `V` lie over `f` and `j`. -/
private lemma pairRestrictι_comp (k : WalkingPair) :
    pairRestrictι f j V hV k ≫ pairArrows f j k =
      pairArrows (restrictHom f V hV) (restrictHom j V hV) k ≫ opensι S V hV := by
  cases k
  exacts [restrictι_comp f V hV, restrictι_comp j V hV]

/-- A morphism to `X` or to `Z` lying over `V` factors through the restriction over `V`. -/
private lemma exists_comp_pairRestrictι_eq {k : WalkingPair} {W : QCQSCharPScheme.{u} p}
    (c : W ⟶ pairFunction X Z k) (hc : Set.range (c ≫ pairArrows f j k).hom ⊆ V) :
    ∃ l : W ⟶ pairFunction (restrictObj f V hV) (restrictObj j V hV) k,
      l ≫ pairRestrictι f j V hV k = c := by
  cases k
  · exact exists_comp_opensι_eq X _ _ c (by rintro _ ⟨t, rfl⟩; exact hc ⟨t, rfl⟩)
  · exact exists_comp_opensι_eq Z _ _ c (by rintro _ ⟨t, rfl⟩; exact hc ⟨t, rfl⟩)

/-- Let `D` be a descent datum for the pair `{f, j}` and `θ` a morphism from an effective descent
datum to the restriction of `D` over a quasi-compact open `V` of `S`. If the components of `θ`
become isomorphisms after pullback along the morphisms lying over an open `U` of `S`, then the
restriction of `D` along every morphism `v : T ⟶ S` with image in `U ∩ V`, to any family over
`T`, is effective. -/
private theorem essImage_toDescentData_pullFunctor_obj_of_restrict
    {F : Pseudofunctor (LocallyDiscrete (QCQSCharPScheme.{u} p)ᵒᵖ) Cat.{u, u + 1}}
    (D : F.DescentData (pairArrows f j))
    {D₁ : F.DescentData (pairArrows (restrictHom f V hV) (restrictHom j V hV))}
    (hD₁ : (F.toDescentData (pairArrows (restrictHom f V hV) (restrictHom j V hV))).essImage D₁)
    (θ : D₁ ⟶ (DescentData.pullFunctor F (pairRestrictι_comp f j V hV)).obj D) (U : S.obj.Opens)
    (hθ : ∀ (k : WalkingPair) (W : QCQSCharPScheme.{u} p)
      (l : W ⟶ pairFunction (restrictObj f V hV) (restrictObj j V hV) k),
      Set.range (l ≫ pairRestrictι f j V hV k ≫ pairArrows f j k).hom ⊆ U →
        IsIso ((F.map l.op.toLoc).toFunctor.map (θ.hom k)))
    {T : QCQSCharPScheme.{u} p} (v : T ⟶ S) (hvU : Set.range v.hom ⊆ U)
    (hvV : Set.range v.hom ⊆ V) {ι : Type t} {W : ι → QCQSCharPScheme.{u} p}
    (g : ∀ k, W k ⟶ T) {α : ι → WalkingPair} {x : ∀ k, W k ⟶ pairFunction X Z (α k)}
    (w : ∀ k, x k ≫ pairArrows f j (α k) = g k ≫ v) :
    (F.toDescentData g).essImage ((DescentData.pullFunctor F w).obj D) := by
  -- The morphism `v` and the morphisms `x k` factor through the restrictions over `V`.
  obtain ⟨v₂, hv₂⟩ := exists_comp_opensι_eq S V hV v hvV
  have hx (k : ι) : Set.range (x k ≫ pairArrows f j (α k)).hom ⊆ Set.range v.hom := by
    rw [w]
    rintro _ ⟨t, rfl⟩
    exact ⟨(g k).hom t, rfl⟩
  choose x₂ hx₂ using fun k ↦ exists_comp_pairRestrictι_eq f j V hV (x k) ((hx k).trans hvV)
  have w₂ (k : ι) : x₂ k ≫ pairArrows (restrictHom f V hV) (restrictHom j V hV) (α k) =
      g k ≫ v₂ := by
    rw [← cancel_mono (opensι S V hV), Category.assoc, ← pairRestrictι_comp, reassoc_of% hx₂, w,
      Category.assoc, hv₂]
  refine DescentData.essImage_toDescentData_pullFunctor_obj_of_hom (pairRestrictι_comp f j V hV)
    D hD₁ θ w₂ (fun k ↦ hθ _ _ _ ?_) hv₂ w
  rw [reassoc_of% hx₂]
  exact (hx k).trans hvU

/-- The closed subscheme of the restriction of an ideal sheaf `J` to a quasi-compact open `W`
of an object of `C_p`, as an object of `C_p`. -/
private def comapObj (J : X.obj.IdealSheafData) (W : X.obj.Opens)
    (hW : IsCompact (W : Set X.obj)) : QCQSCharPScheme.{u} p :=
  ⟨(J.comap W.ι).subscheme, Scheme.isQCQSCharP.of_hom (Y := W.toScheme)
    (opensObj X W hW).property (J.comap W.ι).subschemeι⟩

/-- The closed immersion of the closed subscheme of the restriction of `J` to `W`. -/
private def comapι (J : X.obj.IdealSheafData) (W : X.obj.Opens)
    (hW : IsCompact (W : Set X.obj)) : comapObj J W hW ⟶ opensObj X W hW :=
  ObjectProperty.homMk (J.comap W.ι).subschemeι

variable {f j} in
/-- The restriction over a quasi-compact open `V` of an abstract blowup square of `C_p` whose
exceptional divisor is the closed subscheme of an ideal sheaf `J` is a cartesian square of `C_p`
with a monomorphic leg, and the fibre product of the restriction of `X` with itself is covered,
for the v-topology, by the arrows which equalise the projections or lie over `Z`. -/
private lemma exists_isPullback_comapι {J : X.obj.IdealSheafData} {q : J.subscheme ⟶ Z.obj}
    (h : IsAbstractBlowupSquare J.subschemeι q f.hom j.hom) :
    ∃ b : comapObj J (f.hom ⁻¹ᵁ V) (f.hom.isCompact_preimage hV) ⟶ restrictObj j V hV,
      IsPullback (comapι J (f.hom ⁻¹ᵁ V) (f.hom.isCompact_preimage hV)) b
        (restrictHom f V hV) (restrictHom j V hV) ∧
      Mono (restrictHom j V hV) ∧
      Sieve.eqOrFactorsThru (pullback.fst (restrictHom f V hV) (restrictHom f V hV))
        (pullback.snd (restrictHom f V hV) (restrictHom f V hV))
        (pullback.fst (restrictHom f V hV) (restrictHom f V hV) ≫ restrictHom f V hV)
        (restrictHom j V hV) ∈
          vTopology p (pullback (restrictHom f V hV) (restrictHom f V hV)) := by
  obtain ⟨b, h₁⟩ := h.exists_restrict_comap V
  have := h₁.isClosedImmersion
  let b' : comapObj J (f.hom ⁻¹ᵁ V) (f.hom.isCompact_preimage hV) ⟶ restrictObj j V hV :=
    ObjectProperty.homMk b
  exact ⟨b', IsPullback.of_map (Scheme.isQCQSCharP p).ι
      (ObjectProperty.hom_ext _ h₁.isPullback.w) h₁.isPullback,
    (Scheme.isQCQSCharP p).ι.mono_of_mono_map (inferInstanceAs (Mono (j.hom ∣_ V))),
    IsAbstractBlowupSquare.eqOrFactorsThru_mem_vTopology
      (e := comapι J (f.hom ⁻¹ᵁ V) (f.hom.isCompact_preimage hV)) (q := b')
      (f := restrictHom f V hV) (i := restrictHom j V hV) h₁ (.of_hasPullback _ _)⟩

end Restrict

/-! ### Free objects of `Vect(T^perf)` and morphisms out of them -/

variable [Fact p.Prime]

/-- The underlying module on `T^perf` of an object of `Vect(T^perf)`, as a functor. -/
private abbrev toModules (T : QCQSCharPScheme.{u} p) :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op T)) ⥤
      ((perfection p).obj T).Modules :=
  (vectPseudofunctorEquiv ((perfection p).obj T)).functor ⋙
    (Scheme.Modules.isFiniteLocallyFree _).ι

/-- The functor `toModules` is fully faithful. -/
private def fullyFaithfulToModules (T : QCQSCharPScheme.{u} p) : (toModules T).FullyFaithful :=
  (vectPseudofunctorEquiv _).fullyFaithfulFunctor.comp (ObjectProperty.fullyFaithfulι _)

/-- The module underlying the pullback of an object of `Vect(T^perf)` along `g : T' ⟶ T` is the
pullback of its underlying module along `g^perf`: the composite of the comparison
`vectPseudofunctorEquivPullbackIso` between the pullback of `Vect` and the pullback of finite
locally free sheaves with the comparison `FiniteLocallyFreeSheaf.pullbackCompιIso` between the
latter and the pullback of modules. -/
private def toModulesMapIso {T T' : QCQSCharPScheme.{u} p} (g : T' ⟶ T) :
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map g.op.toLoc).toFunctor ⋙
      toModules T' ≅ toModules T ⋙ Scheme.Modules.pullback ((perfection p).map g) :=
  Functor.isoWhiskerRight (vectPseudofunctorEquivPullbackIso ((perfection p).map g))
      (Scheme.Modules.isFiniteLocallyFree _).ι ≪≫
    Functor.isoWhiskerLeft (vectPseudofunctorEquiv _).functor
      (FiniteLocallyFreeSheaf.pullbackCompιIso ((perfection p).map g))

/-- The free module `𝒪^I` on `T^perf`, as an object of `Vect(T^perf)`. -/
private def freeObj (T : QCQSCharPScheme.{u} p) (I : Type u) [Finite I] :
    ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op T)) :=
  (vectPseudofunctorEquiv ((perfection p).obj T)).inverse.obj (FiniteLocallyFreeSheaf.free _ I)

variable {I : Type u} [Finite I] {E X Z S : QCQSCharPScheme.{u} p}

/-- The module underlying the pullback of the free object along `f : X ⟶ S` is the free module
on `X^perf`: by `toModulesMapIso` it is the pullback along `f^perf` of the module underlying the
free object, which the counit of `vectPseudofunctorEquiv` identifies with the free module on
`S^perf`, and the pullback of a free module is free (`pullbackObjFreeIso`). -/
private def toModulesMapFreeIso (f : X ⟶ S) (I : Type u) [Finite I] :
    (toModules X).obj ((((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
      f.op.toLoc).toFunctor.obj (freeObj S I)) ≅
      (FiniteLocallyFreeSheaf.free ((perfection p).obj X) I).obj :=
  (toModulesMapIso f).app (freeObj S I) ≪≫
    (Scheme.Modules.pullback ((perfection p).map f)).mapIso
      ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        ((vectPseudofunctorEquiv ((perfection p).obj S)).counitIso.app
          (FiniteLocallyFreeSheaf.free _ I))) ≪≫
    pullbackObjFreeIso ((perfection p).map f) I

/-- A morphism `𝒪^I ⟶ M` of modules on `X^perf`, as a morphism from the pullback of the free
object along `f : X ⟶ S`. -/
private def homOfFree (f : X ⟶ S)
    {M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op X))}
    (σ : (FiniteLocallyFreeSheaf.free ((perfection p).obj X) I).obj ⟶ (toModules X).obj M) :
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map f.op.toLoc).toFunctor.obj
      (freeObj S I) ⟶ M :=
  (fullyFaithfulToModules X).preimage ((toModulesMapFreeIso f I).hom ≫ σ)

/-- The morphism of modules underlying `homOfFree f σ` is `σ`. -/
private lemma toModules_map_homOfFree (f : X ⟶ S)
    {M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op X))}
    (σ : (FiniteLocallyFreeSheaf.free ((perfection p).obj X) I).obj ⟶ (toModules X).obj M) :
    (toModules X).map (homOfFree f σ) = (toModulesMapFreeIso f I).hom ≫ σ :=
  (fullyFaithfulToModules X).map_preimage _

/-- The pullback of `homOfFree f σ` along `l` is an isomorphism as soon as the pullback of `σ`
along `l^perf` is. -/
private lemma isIso_map_homOfFree (f : X ⟶ S)
    {M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op X))}
    (σ : (FiniteLocallyFreeSheaf.free ((perfection p).obj X) I).obj ⟶ (toModules X).obj M)
    {W : QCQSCharPScheme.{u} p} (l : W ⟶ X)
    (hσ : IsIso ((Scheme.Modules.pullback ((perfection p).map l)).map σ)) :
    IsIso ((((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
      l.op.toLoc).toFunctor.map (homOfFree f σ)) := by
  have h := (toModulesMapIso l).hom.naturality (homOfFree f σ)
  rw [Functor.comp_map, Functor.comp_map, toModules_map_homOfFree, Functor.map_comp] at h
  have : IsIso ((toModules W).map ((((perfection p).op.toPseudofunctor.comp
      vectPseudofunctor).map l.op.toLoc).toFunctor.map (homOfFree f σ))) :=
    (isIso_comp_right_iff _ ((toModulesMapIso l).hom.app M)).1 (h ▸ inferInstance)
  exact (fullyFaithfulToModules W).isIso_of_isIso_map _

/-- A trivialization of the module underlying an object `N` of `Vect(Z^perf)`, as an isomorphism
from the pullback of the free object along `j : Z ⟶ S`. -/
private def isoOfFree (j : Z ⟶ S)
    {N : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op Z))}
    (e : (toModules Z).obj N ≅ SheafOfModules.free I) :
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map j.op.toLoc).toFunctor.obj
      (freeObj S I) ≅ N :=
  (fullyFaithfulToModules Z).preimageIso (toModulesMapFreeIso j I ≪≫ e.symm)

section Triv

variable {a : E ⟶ X} {f : X ⟶ S}
  {M : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).obj (.mk (op X))}

/-- An isomorphism `ψ : a^* f^* 𝒪^I ≅ a^* M` of objects of `Vect(E^perf)`, as a trivialization of
the pullback to `E^perf` of the module underlying `M`. -/
private def trivOfIso
    (ψ : (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        a.op.toLoc).toFunctor.obj ((((perfection p).op.toPseudofunctor.comp
          vectPseudofunctor).map f.op.toLoc).toFunctor.obj (freeObj S I)) ≅
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map a.op.toLoc).toFunctor.obj
        M) :
    (Scheme.Modules.pullback ((perfection p).map a)).obj ((toModules X).obj M) ≅
      (FiniteLocallyFreeSheaf.free ((perfection p).obj E) I).obj :=
  ((toModulesMapIso a).app M).symm ≪≫ ((toModules E).mapIso ψ).symm ≪≫
    (toModulesMapIso a).app _ ≪≫
    (Scheme.Modules.pullback ((perfection p).map a)).mapIso (toModulesMapFreeIso f I) ≪≫
    pullbackObjFreeIso ((perfection p).map a) I

/-- A morphism `σ : 𝒪^I ⟶ M` on `X^perf` whose restriction to `E^perf` is the inverse of the
trivialization `trivOfIso ψ` pulls back to `ψ` over `E`. -/
private lemma map_homOfFree_eq
    (ψ : (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        a.op.toLoc).toFunctor.obj ((((perfection p).op.toPseudofunctor.comp
          vectPseudofunctor).map f.op.toLoc).toFunctor.obj (freeObj S I)) ≅
      (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map a.op.toLoc).toFunctor.obj
        M)
    (σ : (FiniteLocallyFreeSheaf.free ((perfection p).obj X) I).obj ⟶ (toModules X).obj M)
    (hσ : pullbackFreeHom ((perfection p).map a) σ = (trivOfIso ψ).inv) :
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map a.op.toLoc).toFunctor.map
      (homOfFree f σ) = ψ.hom := by
  have h := (toModulesMapIso a).hom.naturality (homOfFree f σ)
  rw [Functor.comp_map, Functor.comp_map, toModules_map_homOfFree, Functor.map_comp] at h
  simp only [trivOfIso, pullbackFreeHom_def, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    cancel_epi, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv] at hσ
  refine (fullyFaithfulToModules E).map_injective ?_
  rw [← cancel_mono ((toModulesMapIso a).hom.app M), h, hσ]
  simp

end Triv

/-! ### Effectivity near the centre -/

section Blowup

variable {f : X ⟶ S} {j : Z ⟶ S} [IsLocallyNoetherian S.obj] {J : X.obj.IdealSheafData}
  (hJ : J.IsEffectiveCartier)
  (hA : (LineBundleClass.mk hJ.toInvertibleSheaf).IsRelativelyAmple f.hom)
  {q : J.subscheme ⟶ Z.obj} (h : IsAbstractBlowupSquare J.subschemeι q f.hom j.hom)
  (D : ((perfection p).op.toPseudofunctor.comp vectPseudofunctor).DescentData (pairArrows f j))

include hJ hA h in
/-- Let `V` be an affine open of `S` over which the object of the descent datum `D` over `Z` is
free. Then the free object over `V` maps to the restriction of `D` over `V`, by a morphism of
descent data whose component over `Z` is an isomorphism and whose component over `X` becomes an
isomorphism after pullback along every morphism lying over an open `U` of `S`; the open `U`
contains the points of `V` whose fibre in `X` lies in the exceptional divisor. -/
private theorem exists_hom_pullFunctor_obj_of_iso_free {V : S.obj.Opens} (hV : IsAffineOpen V)
    (e : (toModules (restrictObj j V hV.isCompact)).obj
      ((((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
        (restrictι j V hV.isCompact).op.toLoc).toFunctor.obj (D.obj right)) ≅
          SheafOfModules.free I) :
    ∃ (U : S.obj.Opens)
      (θ : (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toDescentData
          (pairArrows (restrictHom f V hV.isCompact) (restrictHom j V hV.isCompact))).obj
            (freeObj (opensObj S V hV.isCompact) I) ⟶
        (DescentData.pullFunctor ((perfection p).op.toPseudofunctor.comp vectPseudofunctor)
          (pairRestrictι_comp f j V hV.isCompact)).obj D),
      (∀ s ∈ V, f.hom ⁻¹' {s} ⊆ J.support → s ∈ U) ∧ IsIso (θ.hom right) ∧
      ∀ (W : QCQSCharPScheme.{u} p) (l : W ⟶ restrictObj f V hV.isCompact),
        Set.range (l.hom ≫ (f.hom ⁻¹ᵁ V).ι ≫ f.hom) ⊆ U →
          IsIso ((((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map
            l.op.toLoc).toFunctor.map (θ.hom left)) := by
  have := h.isProper
  obtain ⟨b₁, H₁, _, hR⟩ := exists_isPullback_comapι V hV.isCompact h
  let X₁ := restrictObj f V hV.isCompact
  let f₁ := restrictHom f V hV.isCompact
  let a₁ := comapι J (f.hom ⁻¹ᵁ V) (f.hom.isCompact_preimage hV.isCompact)
  -- The trivialization of the object over `Z` and the transitions trivialize the object over
  -- `X` on the exceptional divisor.
  let D₀ := (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toDescentData
    (pairArrows f₁ (restrictHom j V hV.isCompact))).obj (freeObj (opensObj S V hV.isCompact) I)
  let D₁ := (DescentData.pullFunctor ((perfection p).op.toPseudofunctor.comp vectPseudofunctor)
    (pairRestrictι_comp f j V hV.isCompact)).obj D
  let τ : D₀.obj right ≅ D₁.obj right := isoOfFree (restrictHom j V hV.isCompact) e
  let ψ := D₀.iso (a₁ ≫ f₁) (i₁ := left) (i₂ := right) a₁ b₁ rfl H₁.w.symm ≪≫
    (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).map b₁.op.toLoc).toFunctor.mapIso
      τ ≪≫ (D₁.iso (a₁ ≫ f₁) (i₁ := left) (i₂ := right) a₁ b₁ rfl H₁.w.symm).symm
  let φ := trivOfIso ψ
  -- Its inverse extends to a morphism from the free module, invertible over an open `U`.
  obtain ⟨σ, U, hσ, hU, hiso⟩ :=
    Scheme.IdealSheafData.exists_pullbackFreeHom_perfection_eq_and_isIso_of_isAffineOpen f.hom
      hJ hA hV X₁.natCast_eq_zero ((vectPseudofunctorEquiv _).functor.obj (D₁.obj left)) I φ
  obtain ⟨θ, hθl, hθr⟩ := DescentData.exists_hom_of_isPullback_of_square (D := D₀) (D' := D₁) H₁
    (.of_hasPullback f₁ f₁) hR (homOfFree (M := D₁.obj left) f₁ σ) τ
    (map_homOfFree_eq (M := D₁.obj left) ψ σ hσ)
  refine ⟨U, θ, hU, hθr ▸ inferInstance, fun W l hl ↦ ?_⟩
  have : IsIso ((Scheme.Modules.pullback ((perfection p).map l)).map σ) := by
    refine hiso _ _ ?_
    rintro _ ⟨t, rfl⟩
    -- The perfection of `l` lies over `l`.
    exact Set.mem_of_eq_of_mem
      congr($(Scheme.Hom.perfection_fromPerfection_assoc l.hom p W.natCast_eq_zero
        X₁.natCast_eq_zero ((f.hom ⁻¹ᵁ V).ι ≫ f.hom)) t)
      (hl ⟨W.obj.fromPerfection p W.natCast_eq_zero t, rfl⟩)
  rw [hθl]
  exact isIso_map_homOfFree (M := D₁.obj left) _ σ l this

include hJ hA h in
/-- **Descent data for a blowup and its centre are effective near the centre.** Consider an
abstract blowup square of quasi-compact quasi-separated schemes over `𝔽_p` with `f : X ⟶ S`
proper, `S` locally Noetherian and `j : Z ⟶ S` the closed immersion of the centre, whose
exceptional divisor is the closed subscheme of an effective Cartier ideal sheaf `J` on `X` with
relatively ample class. Let `D` be a descent datum relative to `{f, j}` for the pseudofunctor
`U ↦ Vect(U^perf)`. Then every point `j z` of the centre has an open neighbourhood `U` in `S`
such that the restriction of `D` along every morphism `v : T ⟶ S` with image in `U`, to every
family `g k : W k ⟶ T` with morphisms `x k` from `W k` to `X` or `Z` over `v`, is in the
essential image of the functor from `Vect(T^perf)` to descent data relative to `g`. -/
theorem exists_opens_essImage_toDescentData_pullFunctor_obj_of_isAbstractBlowupSquare
    (z : Z.obj) :
    ∃ U : S.obj.Opens, j.hom z ∈ U ∧
      ∀ ⦃T : QCQSCharPScheme.{u} p⦄ (v : T ⟶ S), Set.range v.hom ⊆ U →
        ∀ ⦃ι : Type t⦄ ⦃W : ι → QCQSCharPScheme.{u} p⦄ (g : ∀ k, W k ⟶ T)
          ⦃α : ι → WalkingPair⦄ ⦃x : ∀ k, W k ⟶ pairFunction X Z (α k)⦄
          (w : ∀ k, x k ≫ pairArrows f j (α k) = g k ≫ v),
          (((perfection p).op.toPseudofunctor.comp vectPseudofunctor).toDescentData g).essImage
            ((DescentData.pullFunctor ((perfection p).op.toPseudofunctor.comp vectPseudofunctor)
              w).obj D) := by
  have := h.isClosedImmersion
  -- The object of `D` over `Z` is free over an affine open `V` of `S` containing `j z`.
  obtain ⟨V, hV, hzV, I, hI, ⟨e⟩⟩ :=
    Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis j.hom
      j.hom.isClosedEmbedding.isInducing S.obj.isBasis_affineOpens p Z.natCast_eq_zero
      ((vectPseudofunctorEquiv _).functor.obj (D.obj right)).property z
  obtain ⟨U, θ, hU, hθr, hθl⟩ := exists_hom_pullFunctor_obj_of_iso_free hJ hA h D hV
    ((toModulesMapIso (restrictι j V (IsAffineOpen.isCompact hV))).app (D.obj right) ≪≫ e)
  -- The fibre of `f` over `j z` lies in the exceptional divisor, so `j z` lies in `U`.
  have hfib : f.hom ⁻¹' {j.hom z} ⊆ J.support := fun x hx ↦ by
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback h.isPullback x z hx
    exact J.range_subschemeι ▸ ⟨y, hy⟩
  refine ⟨U ⊓ V, ⟨hU _ hzV hfib, hzV⟩,
    fun T v hv ι W g α x w ↦ essImage_toDescentData_pullFunctor_obj_of_restrict f j V
      (IsAffineOpen.isCompact hV) D (Functor.obj_mem_essImage _ _) θ U ?_ v
      (hv.trans inf_le_left) (hv.trans inf_le_right) g w⟩
  -- The component of `θ` over `X` is invertible over `U`, and its component over `Z` is
  -- invertible.
  rintro (_ | _) W l hl
  · exact hθl W l hl
  · infer_instance

end Blowup

end

end QCQSCharPScheme

end AlgebraicGeometry
