s=open('Stmts83.lean').read()
for d in ["exists_section_ne_zero","exists_sections_separating","hasAmpleModel_of_finite","exists_isProjectiveOver_perfection_iso_schubert"]:
    i=s.index("theorem "+d); 
    j=s.find("\n\n",i); print(d, "sorry" in s[i:j])
