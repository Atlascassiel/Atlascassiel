\\ Read check-trace-form-classes.gp first. The input forms are the published basis.
common_split_cache = Map();

sextic_splits_at(s,v,q) = {
  my(t=if(v%q,lift(Mod(s,q)/v),q),key=[q,t],flag=0);
  if(mapisdefined(common_split_cache,key,&flag),return(flag));
  if(t==q, flag=(q%3==1),
    my(a=Mod(t,q),b=a^3,f=x^3-3*a*x-(b-26),g=x^3-9*a*x-(b+26));
    my(z=Mod(Mod(1,q)*x,f),w=Mod(Mod(1,q)*x,g));
    flag=(z^q==z && w^q==w));
  mapput(common_split_cache,key,flag); flag
};

\\ The top 3-torsion table has at most 3^r entries, regardless of the exponents.
sextic_top_table(one,base,powers) = {
  my(r=#base,tops=vector(r,j,qfbpow(base[j],powers[j]/3)),lookup=Map());
  forvec(v=vector(r,j,[0,2]),
    my(z=one);for(j=1,r,if(v[j],z=qfbcomp(z,qfbpow(tops[j],v[j]))));
    mapput(lookup,Vec(qfbred(z)),v));
  if(#Vec(lookup)!=3^r,error("3-torsion basis is dependent"));
  lookup
};

sextic_coordinates(g,one,base,powers,lookup,cofactor) = {
  my(original=qfbred(qfbpow(g,cofactor)),res=original,r=#base,coef=vector(r));
  forstep(k=valuation(powers[1],3),1,-1,
    my(power=3^(k-1),tag=Vec(qfbred(qfbpow(res,power))));
    my(digits=mapget(lookup,tag));
    for(j=1,r,if(digits[j],
      if(powers[j]<3*power,error("unexpected top digit"));
      my(n=digits[j]*(powers[j]/(3*power)));
      coef[j]+=n;res=qfbred(qfbcomp(res,qfbpow(base[j],-n))))));
  if(res!=one,error("projection reconstruction"));
  my(z=one);for(j=1,r,z=qfbcomp(z,qfbpow(base[j],coef[j])));
  if(qfbred(z)!=original,error("3-primary coordinates"));
  coef
};

sextic_order(coords,powers,cap) = {
  vecmax(vector(#powers,j,my(n=min(cap,powers[j])); n/gcd(n,coords[j])))
};

sextic_marked_witness(A,s,v,orders,raw) = {
  my(one=Qfb(1,1,(A+1)/4),ix=select(i->orders[i]%3==0,[1..#orders]),r=#ix);
  my(powers=vector(r,j,3^valuation(orders[ix[j]],3)));
  my(cofactor=prod(i=1,#orders,orders[i])/prod(i=1,r,powers[i]));
  my(base=vector(r,j,qfbred(qfbpow(Qfb(raw[ix[j]][1],raw[ix[j]][2],raw[ix[j]][3]),cofactor))));
  my(lookup=sextic_top_table(one,base,powers));
  my(marked=vector(2,j,sextic_coordinates(qfbprimeform(-A,if(j==1,2,5)),one,base,powers,lookup,cofactor)));
  my(poly=vector(2,i,my(a=if(i==1,1,3)*s*v,b=s^3+if(i==1,-26,26)*v^3);
    [x^3-3*a*x-b,0,-3*a,-3*b,3]));
  if(vecmin(vector(2,i,poldisc(poly[i][1])==-9*A))!=1,error("cubic discriminant"));
  my(rows=matrix(2,r,i,j,cubic_form_reading(poly[i],A,raw[ix[j]][1],raw[ix[j]][2])[1]));
  my(ev=lift(Mod(rows*matrix(r,2,i,j,marked[j][i]),3)));
  for(i=1,2,for(j=1,2,
    my(qf=Vec(qfbprimeform(-A,if(j==1,2,5))));
    if(cubic_form_reading(poly[i],A,qf[1],qf[2])[1]!=ev[i,j],error("prime evaluations ",A))));
  if(ev[1,1]*ev[2,1]*ev[1,2]==0 || ev[2,2],error("marked independence ",A));
  my(row2=Mod(rows[2,],3)/ev[2,1],row5=(Mod(rows[1,],3)-ev[1,1]*row2)/ev[1,2]);
  my(lines=[row2,row5,row2+row5,row2-row5],e=valuation(powers[1],3));
  my(depths=vector(4,i,vecmin(vector(r,j,if(lines[i][j],valuation(powers[j],3),e+1)))));
  my(first=0,extra=0,higher=0,needs_extra=(r>2),needs_higher=(powers[1]>3));
  forprime(q=7,200000,
    if(kronecker(-A,q)!=1 || !sextic_splits_at(s,v,q),next);
    if(!first,first=q);
    my(aq=sextic_coordinates(qfbprimeform(-A,q),one,base,powers,lookup,cofactor));
    if(lift(Mod(rows*aq~,3))!=Col(vector(2)),error("common split disagrees with character ",[A,q]));
    my(order3=sextic_order(aq,powers,3),order9=sextic_order(aq,powers,9));
    if(order3>1,if(!extra,extra=q),if(order9>1 && !higher,higher=q));
    if((!needs_extra || extra) && (!needs_higher || higher),break));
  if(!first || (extra!=0)!=needs_extra || (higher!=0)!=needs_higher,error("incomplete witnesses ",A));
  [A,first,extra,higher,depths,lift(Mod(ev[1,2],3)/ev[1,1]),
    vector(2,j,sextic_order(marked[j],powers,powers[1])),
    vector(2,j,sextic_order(marked[j],powers,9))]
};

\\ Verify the witness primes by enumerating power subgroups in a different basis.
sextic_power_image(one,base,powers,k) = {
  my(all=[one]);
  for(j=1,#base,
    my(n=powers[j]/gcd(k,powers[j]),len=#all,step=qfbpow(base[j],k),iterate=one);
    my(nextset=vector(n*len));
    for(i=1,n,
      for(s=1,len,nextset[(i-1)*len+s]=qfbred(qfbcomp(iterate,all[s])));
      iterate=qfbcomp(iterate,step));
    all=nextset);
  my(keys=Set(apply(Vec,all)));
  if(#keys!=prod(j=1,#base,powers[j]/gcd(k,powers[j])),error("power image size"));
  keys
};

sextic_check_images(A,s,v,orders,raw,answer) = {
  my(D=-A,one=Qfb(1,1,(1-D)/4),ix=select(j->orders[j]%3==0,[1..#orders]),r=#ix);
  my(powers=vector(r,j,3^valuation(orders[ix[j]],3)),kill=orders[1]/powers[1]);
  my(base=vector(r,j,my(b=raw[ix[j]]);qfbpow(Qfb(b[1],b[2],b[3]),orders[ix[j]]/powers[j])));
  my(cubes=sextic_power_image(one,base,powers,3),ninth=sextic_power_image(one,base,powers,9));
  my(first=0,extra=0,higher=0);
  forprime(q=7,max(answer[2],max(answer[3],answer[4])),
    if(kronecker(D,q)!=1,next);
    my(f=x^3-3*s*v*x-(s^3-26*v^3),g=x^3-9*s*v*x-(s^3+26*v^3));
    if(#polrootsmod(f,q)!=3 || #polrootsmod(g,q)!=3,next);
    if(!first,first=q);
    my(z=Vec(qfbred(qfbpow(qfbprimeform(D,q),kill))));
    if(!setsearch(cubes,z),if(!extra,extra=q),if(!setsearch(ninth,z) && !higher,higher=q)));
  if([first,extra,higher]!=answer[2..4],error("independent prime search ",A));
  for(j=1,2,
    my(q=if(j==1,2,5),g=qfbred(qfbpow(qfbprimeform(D,q),kill)),actual=1,visible=1,z=g);
    while(z!=one,z=qfbred(qfbpow(z,3));actual*=3;if(actual>powers[1],error("marked order overflow")));
    z=g;while(!setsearch(ninth,Vec(z)),z=qfbred(qfbpow(z,3));visible*=3;if(visible>9,error("quotient order")));
    if(actual!=answer[7][j] || visible!=answer[8][j],error("marked class order ",[A,q])));
  my(poly=vector(2,j,my(a=if(j==1,1,3)*s*v,b=s^3+if(j==1,-26,26)*v^3);
    [x^3-3*a*x-b,0,-3*a,-3*b,3]));
  my(m=matrix(2,2,i,j,my(z=Vec(qfbprimeform(D,if(j==1,2,5))));
    Mod(cubic_form_reading(poly[i],A,z[1],z[2])[1],3)));
  if(lift(m[1,2]/m[1,1])!=answer[6],error("character slope"));
  for(k=2,valuation(powers[1],3)+1,
    my(lifts=vector(4,j,1));
    for(i=1,r,
      my(z=Vec(qfbred(qfbpow(base[i],powers[i]/gcd(powers[i],3^(k-1))))));
      my(u=vector(2,j,Mod(cubic_form_reading(poly[j],A,z[1],z[2])[1],3)));
      \\ Values of the functionals dual to the classes above 2 and 5.
      my(coeff=m^-1*u~);
      my(values=[coeff[1],coeff[2],coeff[1]+coeff[2],coeff[1]-coeff[2]]);
      for(j=1,4,if(values[j],lifts[j]=0)));
    if(lifts!=vector(4,j,answer[5][j]>=k),error("torsion obstruction to lifting ",[A,k])));
  1
};
