D='/tmp/claude-0/s/646376591868/scratchpad/W2/'
P=D+'final/TauCeti/Algebra/Category/ModuleCat/FiniteProjective/Pseudofunctor/'
b=open(D+'ren_PB.txt').read()
j=b.index("/-- strong trans -/"); k=b.index("end NatTrans")
b=b[j:k]
def sub(s,prs):
    for x,y in prs:
        assert s.count(x)>=1,x
        s=s.replace(x,y)
    return s
FP='finiteProjectivePseudofunctor.'
b=sub(b,[
("/-- strong trans -/","/-- Extension of scalars along a morphism `ρ : R ⟶ R'` of presheaves of rings, as a strong\ntransformation. -/"),
("  finiteProjectivePseudofunctor.{u}.mapNatTrans ρ\n",'''  finiteProjectivePseudofunctor.{u}.mapNatTrans ρ

/-- The extension of scalars `R'(X) ⊗[R(X)] M`. -/
noncomputable abbrev mapRingObj (M : Fiber R X) : Fiber R' X :=
  ((mapRing ρ).app (.mk (op X))).toFunctor.obj M

/-- The extension of scalars of a morphism along `R(X) → R'(X)`. -/
noncomputable abbrev mapRingMap {M N : Fiber R X} (φ : M ⟶ N) :
    mapRingObj ρ M ⟶ mapRingObj ρ N :=
  ((mapRing ρ).app (.mk (op X))).toFunctor.map φ
'''),
("/-- `x ↦ 1 ⊗ x` -/","/-- The semilinear map `x ↦ 1 ⊗ x` from `M` to `R'(X) ⊗[R(X)] M`. For surjective `ρ` it is the\nreduction of `M`. -/"),
("  pull (R := R.toPseudofunctor.obj (.mk (op X))) (S := .mk (R'.obj (op X))) (ρ.app (op X)).toLoc M","  "+FP+"oneTmul (R := R.toPseudofunctor.obj (.mk (op X)))\n    (S := .mk (R'.obj (op X))) (ρ.app (op X)).toLoc M"),
("/-- morphism from the reduction -/","/-- The morphism `R'(X) ⊗[R(X)] M ⟶ N` defined by a semilinear map `M → N`. -/"),
('''    (φ : carrier M →ₛₗ[(ρ.app (op X)).hom] carrier N) :
    mapRingObj ρ M ⟶ N :=
  desc (R''','''    (φ : carrier M →ₛₗ[(ρ.app (op X)).hom] carrier N) : mapRingObj ρ M ⟶ N :=
  '''+FP+'''desc (R'''),
("theorem linearMap_reduceDesc_reduce","@[simp]\ntheorem linearMap_reduceDesc_reduce"),
("  linearMap_desc_pull (R := R.toPseudofunctor.obj (.mk (op X))) (S := .mk (R'.obj (op X)))\n    (f","  "+FP+"linearMap_desc_oneTmul (R := R.toPseudofunctor.obj (.mk (op X)))\n    (S := .mk (R'.obj (op X))) (f"),
("theorem linearMap_map_reduce","@[simp]\ntheorem linearMap_map_reduce"),
("  linearMap_map_pull (R := R.toPseudofunctor.obj (.mk (op X))) (S := .mk (R'.obj (op X)))\n    (ρ","  "+FP+"linearMap_map_oneTmul (R := R.toPseudofunctor.obj (.mk (op X)))\n    (S := .mk (R'.obj (op X))) (ρ"),
("theorem linearMap_naturality_hom_reduce","/-- The naturality isomorphism `R'(Y) ⊗ u^* M ≅ u^* (R'(X) ⊗ M)` sends `1 ⊗ (1 ⊗ x)` to\n`1 ⊗ (1 ⊗ x)`. -/\ntheorem linearMap_naturality_hom_reduce"),
("  exact linearMap_isoMapOfCommSq_hom_pull (CommSq.mk (ρ.naturality u.op)).toLoc M x","  exact "+FP+"linearMap_isoMapOfCommSq_hom_oneTmul\n    (CommSq.mk (ρ.naturality u.op)).toLoc M x"),
('''theorem reduce_surjective (hρ : Function.Surjective (ρ.app (op X)).hom)
    (M : Fiber R X) : Function''','''theorem reduce_surjective (hρ : Function.Surjective (ρ.app (op X)).hom) (M : Fiber R X) :
    Function'''),
("  pull_surjective (f","  "+FP+"oneTmul_surjective (f"),
('''theorem exists_eq_smul_of_reduce_eq_zero {r : R.obj (op X)} (hr : ∀ a, (ρ.app (op X)).hom a = 0 → r ∣ a)
    {M : Fiber R X} {x : carrier M} (hx : reduce ρ M x = 0) : ∃ y, x = r • y :=
  exists_eq_smul_of_pull_eq_zero (f''','''/-- If the elements of the kernel of `R(X) → R'(X)` are multiples of `r`, then the elements of `M`
with trivial reduction are multiples of `r`. -/
theorem exists_eq_smul_of_reduce_eq_zero {r : R.obj (op X)}
    (hr : ∀ a, (ρ.app (op X)).hom a = 0 → r ∣ a) {M : Fiber R X} {x : carrier M}
    (hx : reduce ρ M x = 0) : ∃ y, x = r • y :=
  '''+FP+'''exists_eq_smul_of_oneTmul_eq_zero (f'''),
("/-- reduceMap -/","/-- The reduction `u^* M → u^* (R'(X) ⊗[R(X)] M)` over `R(Y) → R'(Y)`. -/"),
('''    carrier (pullbackObj u M) →ₛₗ[(ρ.app (op Y)).hom]
      carrier (pullbackObj u
        (mapRingObj ρ M)) :=''','''    carrier (pullbackObj u M) →ₛₗ[(ρ.app (op Y)).hom] carrier (pullbackObj u (mapRingObj ρ M)) :='''),
("(M : Fiber R X) (y) :\n    reduceMap ρ u M y = linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).hom (reduce ρ _ y) := by","(M : Fiber R X) (y) : reduceMap ρ u M y =\n    linearMap ((mapRing ρ).naturalityObjIso u.op.toLoc M).hom (reduce ρ _ y) := by"),
("theorem reduceMap_oneTmul","@[simp]\ntheorem reduceMap_oneTmul"),
("theorem reduceMap_restrict","/-- Reduction is compatible with the restriction maps. -/\ntheorem reduceMap_restrict"),
('''restrict u g gu h _ (reduceMap ρ u M y) := by
  exact comp_ext''','''restrict u g gu h _ (reduceMap ρ u M y) :=
  comp_ext'''),
("    (fun x ↦ by rw [restrict_oneTmul, reduceMap_oneTmul, reduceMap_oneTmul, restrict_oneTmul]) y","    (fun x ↦ by simp only [restrict_oneTmul, reduceMap_oneTmul]) y"),
('''theorem linearMap_mapPullHom {X₁ X₂ : C} {M₁ : Fiber R X₁}
    {M₂ : Fiber R X₂} {u₁ : Y ⟶ X₁} {u₂ : Y ⟶ X₂}
    (φ : pullbackObj u₁ M₁ ⟶
      pullbackObj u₂ M₂) (y) :''','''/-- Reduction is compatible with the image under `mapRing ρ` of a morphism between restrictions. -/
theorem linearMap_mapPullHom {X₁ X₂ : C} {M₁ : Fiber R X₁} {M₂ : Fiber R X₂} {u₁ : Y ⟶ X₁}
    {u₂ : Y ⟶ X₂} (φ : pullbackObj u₁ M₁ ⟶ pullbackObj u₂ M₂) (y) :'''),
('''theorem exists_eq_smul_of_reduceMap_eq_zero {r : R.obj (op Y)} (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a) (u : Y ⟶ X)
    {M : Fiber R X} {x} (hx''','''theorem exists_eq_smul_of_reduceMap_eq_zero {r : R.obj (op Y)}
    (hr : ∀ a, (ρ.app (op Y)).hom a = 0 → r ∣ a) (u : Y ⟶ X) {M : Fiber R X} {x} (hx'''),
])
c=open(D+'ren_PC.txt').read()
e=c[c.index("theorem natTrans_map_apply"):c.index("theorem linearMap_mapCompIso_inv_hom_oneTmul")]
e='''theorem natTrans_map_apply (u : Y ⟶ X) (a : R.obj (op X)) :
'''+e[e.index("    (ρ.app"):]
s='''/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Pseudofunctor.Presheaf
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

/-!
# Change of the presheaf of rings for finite projective modules

A morphism `ρ : R ⟶ R'` of presheaves of commutative rings on a category `C` gives, by extension of
scalars, a strong transformation `mapRing ρ` from the pseudofunctor of finite projective modules over
`R` to the one over `R'`. For instance `ρ` can be the reduction of Witt vectors modulo `p`. This file
describes `mapRing ρ` on elements, by the semilinear maps `x ↦ 1 ⊗ x` (`reduce`) and their
restrictions `u^* M → u^* (R'(X) ⊗[R(X)] M)` along `u : Y ⟶ X` (`reduceMap`).

## Main definitions

* `TauCeti.finiteProjectiveOver.mapRing`: extension of scalars as a strong transformation.
* `TauCeti.finiteProjectiveOver.reduce`: the semilinear map `M → R'(X) ⊗[R(X)] M`.
* `TauCeti.finiteProjectiveOver.reduceMap`: the semilinear map `u^* M → u^* (R'(X) ⊗[R(X)] M)`.

## Main statements

* `TauCeti.finiteProjectiveOver.reduceMap_restrict`,
  `TauCeti.finiteProjectiveOver.linearMap_mapPullHom`: reduction is compatible with restriction maps
  and with morphisms between restrictions.
* `TauCeti.finiteProjectiveOver.exists_eq_smul_of_reduceMap_eq_zero`: if the kernel of
  `R(Y) → R'(Y)` consists of multiples of `r`, then so does the kernel of `reduceMap`.

## References

* [Stacks Project, Tag 00NV](https://stacks.math.columbia.edu/tag/00NV) for finite projective
  modules.
-/

public section

open CategoryTheory ModuleCat Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapPullHom_eq_naturalityObjIso)
open scoped Pseudofunctor.StrongTrans

universe u v w

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R') {X Y Z : C}

'''+e+b+"end TauCeti.finiteProjectiveOver\n"
open(P+'NatTrans.lean','w').write(s)
