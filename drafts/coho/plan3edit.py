s=open('PLAN3.md').read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,(a[:80],s.count(a))
    s=s.replace(a,b,n)
r("last referee report (`REFEREE2.json`); §8 lists the answers.","referee reports; §8 lists the answers.")
r("Compile with `coho/run.sh <File>`, in the order Tri, Tri3, Edge3, Alg3, CechAlg3, Cech3, Stmts3.",
"Compile with `coho/run.sh <File>`, in the order Tri, Tri3, Der3, Edge3, Alg3, CechAlg3, Cech3, Sq3, PushZero3, CohEdge3, Stmts3. **All these files are Lean modules** (`module`, `public import`),\nso no proof in them unfolds a definition the library does not expose; the versions before the conversion are in `coho/old-nomod/`.")
r("| `Edge3.lean` | edge map `RG(F K) → R(F ⋙ G) K`: characterization, functoriality | E1 | proved |",
"""| `Edge3.lean` | edge map `RG(F K) → R(F ⋙ G) K`: characterization, functoriality, naturality in G; naturality in G of `R(F ⋙ G) ≅ RF ⋙ RG` | E1 | proved |
| `Der3.lean` | `NatTrans.rightDerivedFunctor α : RF ⟶ RG`, its shift compatibility, its value on `X[0]` | E1 | proved |
| `Sq3.lean` | `res`, `squareIso`, `resSquare`: naturality, value on sections, `res_comp_map_res`; `cohomologyPullback_comp` | E5 (a) | proved |
| `PushZero3.lean` | `isZero_rightDerived_push` | E5 (a) | proved |
| `CohEdge3.lean` | `cohomologyEdge`: naturality, bijectivity, `cohomologyEdge_resSquare` | E5 (b) | proved |""")
r("| `Stmts3.lean` | E4–E8 and the comparison `cechD_eq_D` | E3–E8 | statements |",
"| `Stmts3.lean` | the rest of E3–E8; with proofs of `cechD_eq_D` (E3), `hom_ext_of_disjoint` (E4), `isAffineOpen_iInf` (E6), `IsExcisive.existsUnique_distinguished`, `RΓedge_RΓres` (E8) | E3–E8 | statements |")
r("## 2. Čech complexes (E3, proved but for one comparison)","## 2. Čech complexes (E3, proved)")
r("*Left:* `cechD_eq_D` (same formula; `Finset.sum` and `zsmul` in the two structures) and `cechIdeal`.",
"`cechD_eq_D` (proved in `Stmts3.lean`): `cechD_apply` with the presheaf given explicitly, then `ev_D`. `cechIdeal` is a definition.\nThe involution in `sum_sum_succAbove_eq_zero` is `Fin.faceSwap` (`TauCeti/Data/Fin/FaceSwap.lean`); that lemma goes in a new file `TauCeti/Algebra/BigOperators/FaceSwap.lean`.")
r("As f is separated and V₀ affine, all `U_σ = ⨅ U(σ k)` are affine.","As f is separated and V₀ affine, all `U_σ = ⨅ U(σ k)` are affine\n(`isAffineOpen_iInf`, proved in `Stmts3.lean` from Mathlib's `isAffineHom_diagonal_iff`; `IsAffineOpen.iInf` needs an absolute affine diagonal and does not apply).")
r("(for `resSquare`: it is `q'.app`-semilinear and sends 1 to 1).","(for `resSquare`: `resSquare_app_apply`; it is `q'.app`-semilinear and sends 1 to 1).")
r("So φ induces isomorphisms of the squares of sections over V, and K(φ)","So φ induces isomorphisms of the squares of sections over V (`resSquare_naturality`), and K(φ)")
a=s.index("## 6. The long exact sequence (E5)"); b=s.index("* `kernelComparison_bijective`: the map is")
s=s[:a]+'''## 6. The long exact sequence (E5)

Definitions: `res`, `squareIso w P : q^*i^*P ≅ e^*f^*P`, `resSquare` (`Sq3.lean`); `cohomologyEdge g N : Hⁿ(S,g_*N) → Hⁿ(T,N)`, pullback followed by the counit (`CohEdge3.lean`); `IsExcisive`; `cohomologyRes = (f^*, i^*)`;
`cohomologyDiff = e^* − squareIso∘q^*`; `kernelComparison : f^* ker(res i P) → ker(res e f^*P)`; `excisionδ` (`Stmts3.lean`).

**The square (proved, `Sq3.lean`).** `squareIso` is the library's `Scheme.Modules.pullbackCompIsoOfCommSq` for the square `q ≫ i = e ≫ f`, evaluated at P; so it is natural in P, and `pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE` computes it.
* `resSquare_app_apply`: over V, `resSquare(s) = squareIso(q^*s)`, where `q^*s` is `pullbackSectionsLE` to the open `e⁻¹f⁻¹V = q⁻¹i⁻¹V`. `squareIso_naturality`, `resSquare_naturality`: naturality in P. `res_comp_map_res : res f P ≫ f_*(res e) = res i P ≫ resSquare`: both are the image of `(e≫f)^*s`.
  E5, E7 (Steps 1, 3) and E8 (hypothesis h₄ of `connecting_naturality`) use these four; they land first.
* `Scheme.Hom.cohomologyPullback_comp`: `(a ≫ b)^* x = pullbackComp(a^*(b^* x))` on `Cohomology`. The library has this only for cohomology of opens (`cohomologyOnPullback_comp`, `Cohomology/Pullback/Comp.lean`); it follows at ⊤ with `cohomologyOnTopIso`.
* `isZero_rightDerived_push` (`PushZero3.lean`): `R^n f_*M = 0` for modules implies it for the abelian sheaf, by `toSheafHigherDirectImageObjIsoSheafify` and `sheafHigherDirectImageObjIsoSheafify`. **Owned by E5**; E8 imports it.

**The edge map (proved, `CohEdge3.lean`).** For `φ : M → g_*N`: `edge(φ_* x) = (adjoint of φ)_*(g^*x)` (`cohomologyEdge_cohomologyMap`), by `cohomologyPullback_cohomologyMap`.
* `cohomologyEdge_cohomologyMap_res`: `edge ∘ Hⁿ(res g M) = g^*`; the adjoint of `res` is the identity. `cohomologyEdge_naturality` in N.
* `cohomologyEdge_bijective` if `R^{n+1}g_*N = 0` for all n: the edge is `Sheaf.H.lerayEdge`, because the comparison `g⁻¹g_*N → g^*g_*N` takes the counit to the counit (`toSheafPullbackComparison_comp_counit`; `toSheafPullbackComparison` is **not exposed**, so this is proved from
  `toSheafPullbackComparison_unit` and the triangle identities, not by unfolding). Then `lerayEdge_sheafAdjunctionContinuous_bijective` and `isZero_rightDerived_push`. For closed immersions the hypothesis is `isZero_higherDirectImage_succ_of_isClosedImmersion`.
* `cohomologyMap_squareIso_cohomologyPullback`: `squareIso(q^*i^*x) = e^*f^*x`, by `cohomologyPullback_comp`.
* `cohomologyEdge_resSquare`: for `x ∈ Hⁿ(i_*N)`, N = i^*P: `squareIso(q^*(edge_i x)) = edge_e(α(f^*x))`, α the adjoint of resSquare. The adjoint of α along e is `squareIso(i_*N)⁻¹ ≫ q^*(counit_i) ≫ squareIso(P)`: this is the library's
  `pullbackPushforwardAdjunction_homEquiv_symm_homEquiv_symm_of_comm` for the identity of `i_*N` and `res q ≫ q_*(squareIso)`. Both sides are then `squareIso(P)∘q^*(counit_i)` applied to `q^*i^*x`. (No test on sections is needed.)

**Left to prove in E5.**
'''+s[b:]
a=s.index("* `cohomologyEdge_resSquare`: for `x ∈ Hⁿ(i_*N)`, N = i^*P: `squareIso(q^*(edge_i x)) = edge_e(α(f^*x))`, α the adjoint of resSquare. By naturality"); b=s.index("**Exactness.** Write")
s=s[:a]+"\n"+s[b:]
r("(adjunction, as in the second item)","(`cohomologyEdge_cohomologyMap`)")
r("**Naturality in P:** every map in the definition of δ is natural (`cohomologyδ_naturality`, `cohomologyPullback_cohomologyMap`, `edge`).",
"**Naturality in P:** every map in the definition of δ is natural (`cohomologyδ_naturality`, `cohomologyPullback_cohomologyMap`, `cohomologyEdge_naturality`; for `kernelComparison` compose with the monomorphism `kernel.ι` and use naturality of `res`).")
r("and (3) by `isZero_rightDerived_push`. `toSheaf` is exact.","and (3) by `isZero_rightDerived_push` (E5). Proved in `Stmts3.lean`, 6 lines.\nUse the packaged `TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf X`: `SheafOfModules.toSheaf X.ringCatSheaf` has neither the `PreservesZeroMorphisms` instance nor preservation of pullbacks.")
r("followed by `rightDerivedFunctorCompIsoOfAdjunction` (sections over V after g_* **are** sections over g⁻¹V).",
"followed by the inverse of `rightDerivedFunctorCompIso` (sections over V after g_* **are** sections over g⁻¹V, by `rfl`), with `presKInj_push g`.\n(Not `rightDerivedFunctorCompIsoOfAdjunction`: it is not exposed.)")
r("so `g_*N[0] → Rg_*N[0]` is an isomorphism (`rightDerivedFunctorIsoMapDerivedCategory`).","so `g_*N[0] → Rg_*N[0]` is an isomorphism (`TauCeti.Topology.preservesFiniteColimits_pushforward_of_isClosedEmbedding`, `rightDerivedFunctorIsoMapDerivedCategory`).")
a=s.index("*Restriction to V ⊂ V':*"); b=s.index("## 8. Answers to the referee")
s=s[:a]+'''*Restriction to V ⊂ V':* `RΓres` is `NatTrans.rightDerivedFunctor` of `Γ(V') → Γ(V)`.
It commutes with the shift (instance `NatTrans.rightDerivedFunctor_commShift`) and with the edge maps (`RΓedge_RΓres`, proved from `rightDerivedFunctorCompIso_inv_naturality_right`), and δ is one map on Y'. ∎

**The transformation `RF → RG` of `α : F → G`** (`Der3.lean`, proved). Definition: `Functor.rightDerivedNatTrans` of `whiskerRight (NatTrans.mapHomotopyCategory α) Qh` along `rightDerivedFunctorUnith`. The earlier definition, a whiskering of `kInjectiveReplacement`, does not typecheck in a module,
because `Functor.rightDerivedFunctor` is not exposed. The name follows Mathlib's `NatTrans.rightDerivedFunctorPlus`. Shift: `NatTrans.CommShift.of_isRightDerivedFunctor` reduces to `NatTrans.mapHomotopyCategory α` (`mapHomotopyCategory_commShift`, not in Mathlib), which follows from the
instance for `mapHomologicalComplex` by `TauCeti.natTrans_commShift_of_whiskerLeft` along the quotient functor. `rightDerivedFunctorSingleUnit_app_rightDerivedFunctor_app`: on `X[0]` it is compatible with `α_X`.

'''+s[b:]
r("## 9. Units, dependencies, cost",'''**Third report (all seven issues accepted; each fix is compiled as a module).**
1. *`derivedNatTrans`*: replaced by `NatTrans.rightDerivedFunctor`, `Der3.lean`, with the missing shift lemma proved. In E1, since `Edge3.lean` uses it.
2. *`cohomologyPullback_comp`*: proved, `Sq3.lean`, in E5; and `cohomologyEdge_resSquare` is proved with it.
3. *`isZero_rightDerived_push`*: proved, moved to E5 (a); E8 imports it.
4. *Shared lemmas on the square*: `squareIso_naturality`, `resSquare_naturality`, `resSquare_app_apply`, `res_comp_map_res`, proved, in the first file of E5.
5. *`toSheaf`*: the packaged functor is used; the triangle on Y' is proved.
6. *Port of `Alg3.lean`*: all files are modules now; `lTensor_mem_intSpan` is proved with `NonUnitalAlgHom.intSpan_le`, the rest with `frobExact_iff`, `valExact_iff`.
7. *`Fin.faceSwap`*: used in `CechAlg3.lean`; new file under `TauCeti/Algebra/BigOperators`.
Optional point: naturality of `rightDerivedFunctorCompIso` in the second functor is `rightDerivedFunctorCompIso_inv_naturality_right`, proved, E1. Two more functions of the library that are not exposed were found: `toSheafPullbackComparison` and `rightDerivedFunctorCompIsoOfAdjunction` (§§6, 7).

## 9. Units, dependencies, cost''')
a=s.index("| E1 | abstract homological algebra"); b=s.index("In all ports, proofs over 50 lines")
s=s[:a]+'''| E1 | abstract homological algebra | – | 480 | proved in scratch |
| E2 | algebra: Theorems 1, 2 | committed Theorem V | 370 | proved in scratch |
| E3 | Čech in coordinates, `cechAlg` | committed `AlgComplex` | 330 | proved in scratch |
| E4 | geometry of the square | – | 200–300 | §3; (a) proved |
| E5 | (a) square, definitions; (b) edge maps; (c) long exact sequence for `IsExcisive` | – | 450–550 | §6; (a), (b) proved |
| E6 | affine base | E2, E3, E4 | 300–400 | §4 |
| E7 | `isExcisive_perfection`; first target | E3, E5 (a), E6 | 350–450 | §5 |
| E8 | D(Ab) | E1, E5 (a), E7 for the last corollary | 250–350 | §7; triangle on Y' proved |

E1–E5 are independent of each other and can start now; E5 (a) should land before the rest of E5, since E7 and E8 wait for it. First milestone: E2–E7. '''+s[b:]
s=s.replace("`existsUnique_distinguished_of_shortExact`, `edgeh_comp` (E1).","`existsUnique_distinguished_of_shortExact`, `edgeh_comp` (E1).\nIn a port: narrow `import Mathlib` to what is used, replace the scratch namespaces (`E1`, `Cech3`, `Affine3`) and names by library ones, add docstrings, and cite an `_apply`/`_iff` lemma wherever a definition of the library is not exposed.",1)
open('PLAN3.md','w').write(s)
