import re,sys
T=[('lin_ofLin','linearMap_homOfLinearMap'),('lin_cIso_hom_pl','linearMap_mapCompIso_hom_oneTmul'),
('lin_cIso_hom_rs','linearMap_mapCompIso_hom_restrict'),('lin_cIso_inv_hom_pl','linearMap_mapCompIso_inv_hom_oneTmul'),
('lin_comp','linearMap_comp_apply'),('lin_id','linearMap_id_apply'),('lin_injective','linearMap_injective'),
('lin_dsc_pl','linearMap_desc_oneTmul'),('lin_map_pl','linearMap_map_oneTmul'),('lin_map_rs','linearMap_map_restrict'),
('lin_pullHom','linearMap_pullHom'),('lin_rdsc_rd','linearMap_reduceDesc_reduce'),('lin_map_rd','linearMap_map_reduce'),
('lin_naturality_hom_rd','linearMap_naturality_hom_reduce'),('lin_mapPullHom','linearMap_mapPullHom'),
('lin_hom_rs','linearMap_hom_restrict'),('lin_twistHom_pl','linearMap_twistHom_oneTmul'),('lin_twistHom','linearMap_twistHom'),
('lin_inv_hom','linearMap_inv_hom'),
('ofLin','homOfLinearMap'),('lin','linearMap'),('mod','carrier'),('modOfModule','ofModuleEquiv'),
('pl','oneTmul'),('rs_apply','restrict_apply'),('rs_pl','restrict_oneTmul'),('rs_rs','restrict_restrict'),('rs','restrict'),
('dsc','desc'),('fnl_pl','functional_oneTmul'),('fnl_rs','functional_restrict'),('fnl','functional'),
('rd_surjective','reduce_surjective'),('rd_eq_zero','exists_eq_smul_of_reduce_eq_zero'),('rd_add_pow_nsmul','reduce_add_pow_nsmul'),('rdsc','reduceDesc'),('rd','reduce'),
('tw_apply','reduceMap_apply'),('tw_pl','reduceMap_oneTmul'),('tw_rs','reduceMap_restrict'),('tw_surjective','reduceMap_surjective'),
('tw_eq_zero','exists_eq_smul_of_reduceMap_eq_zero'),('tw','reduceMap'),
('mapNat','mapRing'),('cIso_hom','mapCompIso_hom'),('cIso','mapCompIso'),('rg','ringMap'),
('cmp_comm','mapObjHom_comm'),('cmpHom_comm','homApp_comm'),('cmpHom','homApp'),('cmpEffective_comm','objIsoApp_comm'),('cmpEffective','objIsoApp'),('ofObjIso','objIsoMk'),
('cmp','mapObjHom'),('exists_cmp_rd_eq','exists_mapObjHom_reduce_eq'),('hom_ext₂','hom_ext_pullbackObj'),
('eq_zero_of_lin_eq_zero','eq_zero_of_linearMap_eq_zero'),
('theta_apply','toReduction_apply'),('theta_pl','toReduction_oneTmul'),('theta_hom','toReduction_hom'),('theta_rs','toReduction_restrict'),
('theta_eq_zero','exists_eq_smul_of_toReduction_eq_zero'),('theta_nsmul','toReduction_nsmul'),('theta','toReduction'),
('exists_eq_nsmul_of_theta','exists_eq_nsmul_of_toReduction_eq_zero'),('theta_eq_of_pow_nsmul_eq','toReduction_eq_of_pow_nsmul_eq'),
('exists_theta_eq_sub','exists_toReduction_eq_sub'),
('InvMod','IsInvariantMod'),('IsInv','IsInvariant'),('invMod_one','isInvariantMod_one'),('exists_invMod_succ','exists_isInvariantMod_succ'),
('exists_isInv_family','exists_isInvariant_family'),('exists_isInv','exists_isInvariant'),('nonempty_iso_of_isInv','nonempty_iso_of_isInvariant'),
('exists_pl_eq','exists_oneTmul_eq'),('rs_eq_of_twistHom','restrict_eq_of_twistHom'),
('vect','finiteProjectiveOver'),('pullHom_eq','pullHom_eq_mapCompIso'),('mapPullHom_eq','mapPullHom_eq_naturalityObjIso')]
d=dict(T)
def ren(s):
    # identifiers possibly dotted: rename each component
    s=re.sub(r"[A-Za-z_][A-Za-z0-9_₂']*",lambda m:d.get(m.group(0),m.group(0)),s)
    F=r"\(finiteProjectiveOver (R'?)\)"
    s=re.sub(F+r"\.obj \(\.mk \(op (\w'?[₀-₉]?|\([^()]*\))\)\)",r"Fiber \1 \2",s)
    U=r"(\w+[₀-₉]?'?|\([^()]*\))"
    s=re.sub(r"\("+F+r"\.map "+U+r"\.op\.toLoc\)\.toFunctor\.obj",r"pullbackObj \2",s)
    s=re.sub(r"\("+F+r"\.map "+U+r"\.op\.toLoc\)\.toFunctor\.map",r"pullbackMap \2",s)
    s=re.sub(r"\(\(mapRing ρ\)\.app \(\.mk \(op "+U+r"\)\)\)\.toFunctor\.obj",r"mapRingObj ρ",s)
    s=re.sub(r"\(\(mapRing ρ\)\.app \(\.mk \(op "+U+r"\)\)\)\.toFunctor\.map",r"mapRingMap ρ",s)
    return s
if __name__=='__main__':
    for f in sys.argv[1:]:
        s=open(f+'.lean').read(); print(ren(s))
