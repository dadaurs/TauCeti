import re
r='/home/user/TauCeti/TauCeti/'
def sub(f,ps):
    s=open(f).read()
    for a,b,n in ps:
        assert s.count(a)==n,(f,a,s.count(a)); s=s.replace(a,b)
    open(f,'w').write(s)
sub(r+'CategoryTheory/Monoidal/TensorPow/LaxMonoidalFunctor.lean',[('''/-- The comparison commutes with transport along an equality of exponents. -/
@[reassoc]
theorem eqToHom_comp_tensorPowComparison (X : C) {m n : ℕ} (h : m = n) :
    eqToHom (congrArg (tensorPow (F.obj X)) h) ≫ F.tensorPowComparison X n =
      F.tensorPowComparison X m ≫ F.map (eqToHom (congrArg (tensorPow X) h)) := by
  subst h
  simp

''','',1),('''  | succ n ih =>
    rw [tensorPowMulIso_succ_hom, tensor''','''  | succ n ih =>
    have h := eqToHom_naturality (F.tensorPowComparison X) (Nat.mul_succ m n).symm
    rw [tensorPowMulIso_succ_hom, tensor''',1),('''Category.assoc,
      eqToHom_comp_tensorPowComparison F X (Nat.mul_succ m n).symm]''','''Category.assoc, ← h]''',1)])
sub(r+'RingTheory/Perfect/PointModule/Elementwise.lean',[('tensor_hom_ext₃','tensor_tensor_hom_ext',2)])
f=r+'AlgebraicGeometry/Frobenius/Perfect/PointModule/Tensor/Basic.lean'
sub(f,[('tensor_hom_ext₃','tensor_tensor_hom_ext',1),
('''Proposition II.5.2 and II.5, for tensor products of
  quasi-coherent modules on affine schemes and inverse images of tensor products.''','''Proposition II.5.2, for tensor products of quasi-coherent
  modules on affine schemes, and Exercise II.5.16, for inverse images of tensor operations.''',1),
('theorem appAt_pointModuleFunctor_ε','@[simp]\ntheorem appAt_pointModuleFunctor_ε',1),
('theorem _root_.AlgebraicGeometry.Scheme.Modules.appAt_pointModuleFunctor_μ_tmul','@[simp]\ntheorem _root_.AlgebraicGeometry.Scheme.Modules.appAt_pointModuleFunctor_μ_tmul',1)])
f=r+'AlgebraicGeometry/Sites/Big/ExteriorPower.lean'
s=open(f).read()
i=s.index('  subst w\n'); j=s.index('end AlgebraicGeometry.Scheme.Modules')
s=s[:i]+'''  subst w
  -- The comparison for `b ≫ h`, in terms of those for `h` and for `b`.
  have key : (F.pullbackExteriorPowerIso (b ≫ h) n).hom ≫
      (exteriorPower n).map ((pullbackComp b h).inv.app F) =
        (pullbackComp b h).inv.app ((exteriorPower n).obj F) ≫
          (pullback b).map (F.pullbackExteriorPowerIso h n).hom ≫
            (((pullback h).obj F).pullbackExteriorPowerIso b n).hom := by
    rw [pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom, pullbackExteriorPowerIso_hom]
    exact TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp b h n F
  let z := ((pullback h).obj F).exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)
  let y := (F.pullbackExteriorPowerIso h n).inv.app U z
  -- Evaluate both sides of `key` at the restriction of `y`. On the right-hand side, the comparison
  -- for `h` gives `b^* (m₁ ∧ ⋯ ∧ mₙ)`, and the comparison for `b` gives the wedge of the `b^* mₖ`.
  have hz := (congrArg (((pullback b).map (F.pullbackExteriorPowerIso h n).hom).app U')
    (pullbackComp_inv_app_bigSectionsRestrictLE _ h b U U' hU y)).trans
      ((b.pullbackSectionsLE_naturality _ U U' hU _ y).trans
        (congrArg _ ((F.pullbackExteriorPowerIso h n).modules_inv_hom_id_app_apply U z)))
  have hb := pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk ((pullback h).obj F) b U U'
    hU m
  rw [← pullbackExteriorPowerIso_hom] at hb
  -- The wedge of the restrictions of the `mₖ` is also carried to the wedge of the `b^* mₖ`.
  have hm := (exteriorPower_map_app_exteriorPowerSections_mk _ ((pullbackComp b h).inv.app F) U'
    fun k ↦ bigSectionsRestrictLE F b rfl U U' hU (m k)).trans
      (congrArg (fun v ↦ (((pullback b).obj ((pullback h).obj F)).exteriorPowerSections U' n)
        (ModuleCat.exteriorPower.mk v))
        (funext fun k ↦ pullbackComp_inv_app_bigSectionsRestrictLE F h b U U' hU (m k)))
  rw [← (F.pullbackExteriorPowerIso (b ≫ h) n).modules_hom_inv_id_app_apply U'
    (bigSectionsRestrictLE _ _ _ _ _ _ _)]
  refine congrArg _ ((ConcreteCategory.bijective_of_isIso
    (((exteriorPower n).map ((pullbackComp b h).inv.app F)).app U')).injective ?_)
  exact (congr($(key).app U' _)).trans (((congrArg _ hz).trans hb).trans hm.symm)

'''+s[j:]
open(f,'w').write(s)
