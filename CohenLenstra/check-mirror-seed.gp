\\ From this directory, load the existing polynomial definitions before this file.
\\ (sed '/^default(parisizemax/,$d' check-mestre-descent.gp; cat check-mirror-seed.gp) | gp -qf

verify_mirror_seed() = {
  my(data=mestre_points(-9/5),f=data[1],points=data[2],lead,s=10/323433);
  if(!issquare(pollead(f,t),&lead),error("leading coefficient"));
  my(X=apply(z->z[1],points),Y=apply(z->z[2]*leading_at_infinity(z[2])/lead,points));
  five_class_example(f,Y,X,s);
  my(value=subst(f,t,s),y=sqrt(value*(1+O(3^80))));
  my(cubes=vector(2,i,vector(5,j,ispower((-1)^i*y-subst(Y[j],t,s),3))));
  if(cubes!=vector(2,i,vector(5,j,1)),error("noncube at 3"));
  for(i=1,5,
    my(F=z^3-3*subst(X[i],t,s)*z+2*subst(Y[i],t,s));
    if(!polisirreducible(F) || polsturm(F)!=3 || poldisc(F,z)!=-108*value,
       error("reflected cubic failed at ",i))
  );
  print("All ten direct 3-adic cube tests and five rational cubic checks passed")
}

verify_mirror_seed();
quit
