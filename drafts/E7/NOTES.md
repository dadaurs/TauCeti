# E7 notes
Route (simpler and more general than PLAN3 §5): P quasi-coherent with FLAT sections on affines (loc. free => flat).
M=Γ(P,V) flat over A=Γ(Y,V), J = cechIdeal complex exact (E6) => M⊗J exact. Sections of f^*P on affine opens = M⊗Γ(X,U)
(Scheme.Hom.isBaseChange_pullbackSectionsLE). No steps 2-4, no locality on P.
Files (drafts in this dir first):
 1. Modules/Sections/IsPullback.lean? : square of modules cartesian if sections over a basis are
 2. Cohomology/Excision/Flat.lean : criterion for IsExcisive from Cech exactness for structure sheaves
 3. Cohomology/Perfection/Excision.lean : main theorem + LES corollaries
drafts: Flat.lean, Pb.lean OK; A.lean (tensor sections) OK; C.lean (cech, assembly) in progress; mk.py joins into B.lean
