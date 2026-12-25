L3a (reviewer): Three request_changes findings, all reuse/generality and all fixable inside the unit's files; a tested replacement exists for each. Everything else passed.

CHECKED AND FINE
- Build state: the three oleans are newer than the sources; axioms are only propext, Classical.choice, Quot.sound; no sorry, set_option, change/show or erw; all lines are at most 100 characters (the awk hits are byte counts of Unicode lines).
- Q3: in `exists_isColimit_finiteType_of_finitePresentation` both `hφ` and `hfp` are necessary, since the conclusion makes φ a base change of a finitely presented v-cover over a nonempty index. `hφ` is necessary in `ind_finitePresentation`. `hD`, `hE`, `hc`, `hd` are needed to state the C_p objects.
- Q4: `#check @` on every declaration shows no stray section variable.
- Q5: the longest proof is 31 lines.
- Q2 against refs/upstream/main: no `specFunctor`/`specCone`/`QCQSCharPScheme` there, and no categorical colimit statement for `R[s] ⊗ M`. `TauCeti.directLimitLeft` (RingTheory/TensorProduct/DirectLimit.lean) is the `DirectLimit`-type analogue, not a replacement.
- `@[expose]` on the diagram, cocone and cone definitions is justified: consumers must unfold `obj`/`pt` for the stage maps to typecheck, as with `adjoinFinsetDiagram` on main.
- Naming, namespaces, module docstrings and the BS17/Rydh references are acceptable; no roadmap section numbers appear. The colimit statements match the `hf` shape of `isStackFor_singleton_of_conePullback`.

DEFERRED (needs files outside the unit or on main)
1. Placement: the new `Limits/Affine/VCover/Presentation.lean` leaves `Limits/Affine/VCover.lean` (on main) and `Limits/Affine/VCoverStage.lean` (another unit) flat beside the directory. The placement rubric wants, in the same PR, `git mv VCover.lean VCover/Basic.lean` and `git mv VCoverStage.lean VCover/Stage.lean` with imports updated. The only importer of either is Presentation.lean.
2. Reuse: `RingHom.IsVCover.exists_isLimit_spec_finitePresentation` (VCover.lean, main, lines 36-51) repeats the `CommRingCat.ind_finitePresentation` + `of_comp` argument of the new `RingHom.IsVCover.ind_finitePresentation`. It should be derived from it; `ind_finitePresentation` needs only the imports VCover.lean already has, so its natural home is that file, before the Spec form. The prover's tested version is /tmp/claude-0/s/646376591868/scratchpad/L3a/VCover_refactor.lean.
3. Placement of the generalized pushout lemma from issue 1: once general it is not about `adjoinFinset`. Its canonical home is beside `TauCeti.isPushout_baseChangeTensorAlgebra` (RingTheory/TensorProduct/BaseChange/Algebra.lean, on main) or a CommRingCat pushout file; keeping it public in BaseChange.lean is acceptable until then.
4. After syncing with main: main's `TauCeti/RingTheory/TensorProduct/Maps.lean` adds `Algebra.TensorProduct.rTensor_comp` and `Subalgebra.rTensor_val_comp_rTensor_inclusion`, which shorten the composition step of issue 2 further.
5. PR organisation: CharPSpec.lean is imported by neither of the other two files and depends only on Sites/VTopology.lean, so under "one topic per PR" it should ship separately or with its consumer. The PR description needs `Roadmap: PerfectSchemeVDescent` and the Quality pass block; Q1 and Q2 should record the three reuse points above once fixed.

NON-BLOCKING NOTES
- `adjoinFinsetBaseChangeHom` and `specNatTrans` use different suffixes for a natural transformation in the same PR.
- `ind_finitePresentation` does not name the v-cover half of the property it proves.
- The CharPSpec `_obj`/`_map`/`_pt`/`_π_app` lemmas use `rfl`, not `(rfl)`; the notes say `(rfl)` broke simp there.

Scratch for this review is in /tmp/claude-0/s/646376591868/scratchpad/L3a-review/; no project file was edited.

---

L2c (reviewer): Reviewed /home/user/TauCeti/TauCeti/AlgebraicGeometry/Descent/PerfectionLimit.lean (working tree, 290 lines) against _common.md, the rubrics reuse, api-design, generality, placement, naming, documentation, attribution, proof-quality, and Q1-Q5. No finding is both blocking and fixable inside this file; the blocking-grade findings all need edits elsewhere and are under DEFERRED.

What I ran:
- `lake build TauCeti.AlgebraicGeometry.Descent.PerfectionLimit` through the slot wrapper succeeds with the repo's linter options and warningAsError.
- `#print axioms` on both main theorems gives propext, Classical.choice, Quot.sound.
- TauCetiTools `long_lines.py` passes; the four docstring lines over 100 characters are sole code spans, which it exempts.
- The module docstring is now true: every declaration it names exists under that name and its statement matches the prose.

Checks:
- Q1: no Mathlib duplicate of `isAffineHom_of_isPullback`. Mathlib has only `MorphismProperty.pullbackMap` over a fixed base and the closed-immersion instance for `pullback.mapDesc` (Morphisms/Separated.lean:129), and the proof uses both.
- Q2: no duplicate on the branch or in refs/upstream/main. I grepped `IsAffineHom (pullback.map`, `isAffineHom_pullback`, `exists_iso_map_obj`, `vectPseudofunctor`, `QCQSCharPScheme`, `conePullback`, and `IsStackFor` with `IsLimit`; upstream has nothing on C_p or `vectPseudofunctor`. Open PRs were not checked.
- Q3: `#check @` on all 12 declarations shows no removable binder.
  - `[IsSeparated w]`: some hypothesis is needed (plane with doubled origin over a point).
  - `hpre`: implied by the conclusion, so it cannot be dropped.
  - `hS` and `hX`: needed, because fibre products of the cone points are limits only over a limit.
  - Removing any one of the four helper instances breaks the file (tested).
  - The nested `IsStableUnderComposition @IsAffineHom` `have` is needed: `inferInstance` fails for it (tested).
- Q4: no declaration picks up an unused `variable`; `isAffineHom_perfection_map` takes neither `J` nor `D`.
- Q5: longest proof is 16 lines.
- Proof quality: no `change`, `show` or `erw`; the `simp` calls are terminal.
- Naming: consistent with the siblings (`exists_map_eq_of_vectPseudofunctor`, `isStackFor_perfection_comp_vectPseudofunctor_ofArrows_of_flat`, `isAffineHom_comp_ι_map`), with `IsLimit` dot notation.
- Attribution: BS17 (proof of Theorem 4.1) and Stacks 01ZR are cited in the module docstring; no roadmap section numbers appear.

Optional, non-blocking, in-file:
1. `isAffineHom_of_isPullback` holds with `[IsAffineHom (pullback.diagonal w)]` in place of `[IsSeparated w]`. It needs one extra line, `have : IsAffineHom (pullback.mapDesc f' g' w) := MorphismProperty.of_isPullback (pullback_map_diagonal_isPullback f' g' w) ‹_›`, and the separated case is then found by instance search. This compiles in /tmp/claude-0/s/646376591868/scratchpad/L2c-review/T2.lean. No consumer needs it.
2. The `IsStableUnderComposition` workaround at lines 85-87 has no comment. TauCeti/AlgebraicGeometry/Frobenius/Perfection.lean:766 carries one for the same workaround ("Instance search does not reach this parent of Mathlib's `IsMultiplicative @IsAffineHom`").
3. `f` and `fc` are explicit although `hf` determines them. This mirrors `isStackFor_ofArrows_of_conePullback`.
4. `@[stacks 01ZR]` could tag `exists_iso_map_obj_of_vectPseudofunctor`, as its sibling in LimitObject.lean does.

DEFERRED (need edits to other files or to files on main):
- Placement (the rubric would request changes): `Descent/PerfectionFppf.lean` and `Descent/PerfectionLimit.lean` are flat siblings of the existing directory `Descent/Perfection/` (Prestack.lean, UniversalHomeomorphism.lean). They should become `Descent/Perfection/Fppf.lean` and `Descent/Perfection/Limit.lean`. The move is not self-contained: roadmap/README.md:120 links the present path, PerfectionFppf is another unit's file imported by Perfection/Prestack.lean, and the L3 draft imports the present module name. Do both moves together at coordination level.
- `AlgebraicGeometry.isAffineHom_of_isPullback` is general infrastructure (Mathlib types only). Its home is TauCeti/AlgebraicGeometry/Morphisms/Separated.lean beside `isClosedImmersion_pullbackMap_id`, or Morphisms/Affine/BaseChange.lean; both are on main.
- `CategoryTheory.Limits.IsLimit.exists_iso_map_obj_of_vectPseudofunctor` belongs in TauCeti/AlgebraicGeometry/VectorBundle/LimitObject.lean beside `exists_map_eq_of_vectPseudofunctor` and `exists_pullHom_eq_of_vectPseudofunctor`. The proof of `exists_pullback_obj_iso_of_finiteLocallyFree` there already produces the pseudofunctor form (`Φ : Ev ≅ (vectPseudofunctor.map _).toFunctor.obj M`) and converts it to the sheaf form, which this lemma converts back. Prove the pseudofunctor form there first and derive the sheaf form.
- `QCQSCharPScheme.isAffineHom_perfection_map` belongs beside the anonymous instances "the perfection functor of C_p preserves flat morphisms / open immersions" and the `CompactSpace` / `QuasiSeparatedSpace` instances for `(perfection p).obj Y` (PerfectionFppf.lean:95-110). All of these belong with the definition of `QCQSCharPScheme.perfection` in Sites/VTopology.lean. This file imports the fppf descent file only for those two qcqs instances (tested: removing the import fails only there).
- `isAffineHom_comp_perfection_map`, `compactSpace_comp_perfection_obj`, `quasiSeparatedSpace_comp_perfection_obj` and `isAffineHom_pullback_map_hom` belong beside `isAffineHom_comp_ι_map` in Frobenius/Perfection/Cofiltered.lean.
- The singleton proof (lines 283-288) repeats the `PUnit` reduction of CofilteredLimit.lean:324-329. `CategoryTheory.Pseudofunctor.isStackFor_singleton_of_conePullback` now has no consumer in the tree; it is only mentioned in docstrings of CharPSpec.lean and VCover/Presentation.lean. Either delete it, or factor a lemma `F.IsStackFor (Presieve.singleton f) → (F.toDescentData fun _ : PUnit ↦ f).EssSurj` into Sites/Descent/IsStack.lean and use it in both places.

---

G5d (reviewer): Two findings need changes inside these files; both fixes were compiled on scratch copies and leave every statement unchanged. Everything else I checked is clean, or needs edits outside these four files and is listed under DEFERRED.

**Checked and clean**
- Module headers, module docstrings and references (BS17, Stacks 8.3) are present, and every declaration name cited in a docstring exists.
- No roadmap or process narrative, no `show`/`change`/`set_option`/`erw`, and no line over 100 characters.
- Longest proof is 34 lines (Q5).
- Q2 against `refs/upstream/main`: no hit for any of the new public declarations or their defining formulas (`isIso_of_isIso_hom`, `eqOrFactorsThru`, `IsAbstractBlowupSquare`, `QCQSCharPScheme`, the `essImage_toDescentData_pullFunctor_obj` family).
- Q1: the pinned Mathlib `DescentData.lean` has no "is an isomorphism from its components" lemma.
- Q4: the `variable`/`include` blocks pick up nothing unused; the prover's environment lint passed.
- Naming follows the neighbouring files (`comm_of_isPullback_of_square`, `exists_mem_basicOpen_pullback_perfection_iso_free`, the G5c theorem).

**Non-blocking**
- Invertibility of `τ` in `exists_hom_of_isPullback_of_square` is not mathematically needed. The version with `τ` a morphism and hypothesis `a^*s = D.hom ≫ b^*τ ≫ D'.hom(b,a)` compiles in the generic file (`test1`, `test3` in /tmp/claude-0/s/646376591868/scratchpad/G5d-guidelines/T1.lean). I did not make it an issue: four attempts to adapt Local.lean to it ended in `whnf` or kernel timeouts (`LocalTau.lean` to `LocalTau4.lean` in the same folder), because unfolding `ψ.hom` in the concrete context is too expensive. The general statement is already `comm_of_isPullback_of_square`. In the quality pass, write this hypothesis on a Q3 line beginning `declined`, with that reason.
- `[IsLocallyNoetherian S.obj]` in the main theorem is inherited from `exists_pullbackFreeHom_perfection_eq_and_isIso_of_isAffineOpen`. There is no counterexample, so it is also a `declined` Q3 line.
- `exists_hom_of_isPullback_of_square` and `IsAbstractBlowupSquare.exists_restrict_comap` are existentials over canonical data. The sibling on main, `DescentData.homMkOfIsPullback`, is a `def` with a `@[simp]` lemma; that form would be preferable when the theorem moves (DEFERRED 4).
- Local.lean imports `Descent.PerfectionFppf` directly although `Descent.Perfection.Prestack` already imports it publicly; the file compiles without the direct import.
- `((perfection p).op.toPseudofunctor.comp vectPseudofunctor)` is spelled out about 25 times in Local.lean; a named abbreviation next to the prestack instance would help (other file).

**DEFERRED** (needs edits to other files, some of them on main)
1. Move `IsAbstractBlowupSquare.exists_restrict_comap` (Local.lean:112) to `Morphisms/AbstractBlowupSquare.lean`, next to `restrict`.
2. Move `Scheme.Modules.exists_mem_pullback_perfection_iso_free_of_isBasis` (Local.lean:135) to `VectorBundle/LocalTrivialization.lean`. Its proof is a near-copy of the two lemmas at LocalTrivialization.lean:66-102. State the basis version without perfection first, then derive the perfection version and both `basicOpen` lemmas from it.
3. Move `DescentData.isIso_of_isIso_hom` (EssImageOfHom.lean:50) to `Descent/DescentData.lean` (on main), and use it in `descentData_isGroupoid` (DescentData.lean:59-61) and in TwoFiberProduct.lean:375-380, which inline the same argument.
4. Move `exists_hom_of_isPullback_of_square` into `Descent/Square.lean`, after `comm_of_isPullback_of_square`; HomOfSquare.lean then disappears. Move `essImage_toDescentData_pullFunctor_obj_of_hom` next to `essImage_toDescentData_pullFunctor_obj`. Its closing step (`Functor.essImage.ofIso` over `pullFunctorCompIso ≪≫ pullFunctorIso`) is shared with Section.lean:78-81 and could be one lemma.
5. The private `ofArrows_pairArrows_mem_vTopology_of_universallyClosed` (VTopologyBlowupSquare.lean:62) is general `C_p` infrastructure. Make it public in `Sites/VTopology.lean`, next to `ofArrows_mem_vPrecoverage_of_universallyClosed`, and use it in NoetherianInduction.lean:160-166, which inlines the same argument.
6. Directory rule: `Sites/VTopology.lean`, `VTopologyAffine.lean` and the new `VTopologyBlowupSquare.lean` should become `Sites/VTopology/{Basic,Affine,BlowupSquare}.lean`.
7. The private helpers `opensObj`, `opensι`, `exists_comp_opensι_eq` and `restrictHom` (quasi-compact opens as objects of `C_p`) belong, public, in `Sites/VTopology.lean`. `toModules`, `fullyFaithfulToModules`, `freeObj` and `homOfFree` belong next to `vectPseudofunctorEquiv` if a later unit reuses them.