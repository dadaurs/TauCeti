from lib import *
import re
T=D+'final/TauCeti/AlgebraicGeometry/Descent/FiniteLocallyFreeSheaf/'
pi=open(D+'PI.lean').read(); pj=open(D+'PJ.lean').read()
pi=pi[pi.index("section Tilde"):pi.rindex("end TauCeti")]
pj1=pj[pj.index("/-- naturality -/"):pj.index("private theorem naturality_comp_of_app") if "private theorem naturality_comp_of_app" in pj else pj.index("theorem naturality_comp_of_app")]
s=pi+pj1
d={'tildePull_toOpen':'tildePullback_app_tildeToTop','tildePull':'tildePullback','vsec':'globalSections','vapp_comp':'mapSections_comp','vapp':'mapSections',
'vapp_map_vpull':'mapSections_map_pullbackSection',"vapp_mapId'_vpull":"mapSections_mapId'_pullbackSection","vapp_mapComp'_vpull":"mapSections_mapComp'_pullbackSection",
'vpull':'pullbackSection','tildeVect':'finiteProjectiveTilde','topSec':'tildeSection','vapp_tildeVect_map':'mapSections_finiteProjectiveTilde_map',
'tildeVect_hom_ext':'finiteProjectiveTilde_hom_ext','tildeVectPull':'finiteProjectiveTildePullback','vapp_tildeVectPull':'mapSections_finiteProjectiveTildePullback',
'tildeVectPull_naturality':'finiteProjectiveTildePullback_naturality',"tildeVectPull_mapId'":"finiteProjectiveTildePullback_mapId'","tildeVectPull_mapComp'":"finiteProjectiveTildePullback_mapComp'",
'tildeVectPullOfEq':'finiteProjectiveTildePullbackOfEq','tildeVectPullOfEq_naturality':'finiteProjectiveTildePullbackOfEq_naturality',
"tildeVectPullOfEq_mapId'":"finiteProjectiveTildePullbackOfEq_mapId'","tildeVectPullOfEq_mapComp'":"finiteProjectiveTildePullbackOfEq_mapComp'",
'pull':'oneTmul','linearMap_map_pull':'linearMap_map_oneTmul',"linearMap_mapId'_hom_pull":"linearMap_mapId'_hom_oneTmul","linearMap_mapComp'_hom_pull":"linearMap_mapComp'_hom_oneTmul",'module':'carrier'}
s=re.sub(r"[A-Za-z_][A-Za-z0-9_₂']*",lambda m:d.get(m.group(0),m.group(0)),s)
s=s.replace("finiteProjectivePseudofunctor.oneTmul","oneTmul")
open('tilde_raw.txt','w').write(s)
print(s)
