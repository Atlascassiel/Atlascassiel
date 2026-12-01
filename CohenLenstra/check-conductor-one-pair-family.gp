\\ Run with gp -qf check-conductor-one-pair-family.gp.

pair_forms(s,v) = {
  my(a=4*s^2+4*s*v-v^2,b=6*s*v+5*v^2);
  my(t=20*s^3+18*s^2*v-11*s*v^2-39*v^3);
  my(u=-12*s^3+2*s^2*v+29*s*v^2+45*v^3);
  my(d=-144*s^6+48*s^5*v+692*s^4*v^2+1828*s^3*v^3+1139*s^2*v^4-810*s*v^5-1525*v^6);
  if(t^2+d!=4*a^3 || u^2+d!=4*b^3,error("simultaneous norm identities"));
  return([a,b,t,u,d])
};

folded_label(Q) = [component(Q,1),abs(component(Q,2)),component(Q,3)];

four_lines(F,G) = {
  return(Set([folded_label(F),folded_label(G),folded_label(qfbcomp(F,G)),
              folded_label(qfbcomp(F,qfbpow(G,-1)))]))
};

check_pair_local(p) = {
  my(poly=pair_forms(x,1)[5],nu=vector(3),lifted=vector(4));
  if(poldisc(poly)%p==0,error("bad reduction in good-prime test"));
  for(t=0,p,
    my(d=if(t==p,pair_forms(1,0)[5],subst(poly,x,t)),z=kronecker(-d,p));
    nu[if(z==1,1,if(z==-1,2,3))]++
  );
  for(t=0,p^2+p-1,
    my(d=if(t<p^2,subst(poly,x,t),pair_forms(1,p*(t-p^2))[5]),z=kronecker(-d,p));
    lifted[if(d%p^2==0,4,if(z==1,1,if(z==-1,2,3)))]++
  );
  if(lifted!=[p*nu[1],p*nu[2],(p-1)*nu[3],nu[3]],error("local fiber law"));
  print("local projective lifts p,split,inert,ramified,excluded ",concat([p],lifted))
};

certify_example() = {
  my(d=19427,total=0,killed3=0,killed9=0);
  for(a=1,sqrtint(d\3),for(b=-a,a,
    if((b^2+d)%(4*a),next);
    my(c=(b^2+d)/(4*a));
    if(c<a || (b<0 && (abs(b)==a || c==a)),next);
    my(Q=Qfb(a,b,c));total++;
    killed3+=(component(qfbpow(Q,3),1)==1);
    killed9+=(component(qfbpow(Q,9),1)==1)
  ));
  if([total,killed3,killed9]!=[27,9,27],error("exact group certificate"));
  print("complete class enumeration d,forms,killed by 3,killed by 9 ",[d,total,killed3,killed9])
};

is_cube_generator(Q,z,y) = {
  my(a=component(Q,1),b=component(Q,2),c=component(Q,3));
  if((z-y*b)%2,return(0));
  my(u=(z-y*b)/2,v=-y,temp);
  for(j=1,3,
    temp=-a*c*v;v=u-b*v;u=temp;
    if(u%a^j || v%a^j,return(0))
  );
  return(1)
};

check_other_lines(s,v,F,G,d) = {
  my(norms=[48*s^2+340*s*v+75*v^2,24*s^2+14*s*v+95*v^2]);
  my(traces=[3108*s^3+1018*s^2*v+3753*s*v^2+9965*v^3,600*s^3-4*s^2*v-626*s*v^2-2580*v^3]);
  my(coords=[253,46],forms=[qfbcomp(F,G),qfbcomp(F,qfbpow(G,-1))]);
  my(small=List());
  for(j=1,2,
    my(a=norms[j],z=traces[j],y=coords[j],Q=forms[j]);
    if(z^2+d*y^2!=4*a^3,error("remaining plane norm"));
    if(v>=25,
      if(component(Q,1)!=a || 4*a^2>=d,error("remaining least norm"));
      if(!is_cube_generator(Q,z,y) && !is_cube_generator(Q,z,-y),error("actual cube generator")),
      my(h=component(Q,1),raw=List());
      for(k=1,sqrtint((4*h^3)\d),
        my(t0=0);
        if(issquare(4*h^3-d*k^2,&t0) && (is_cube_generator(Q,t0,k) || is_cube_generator(Q,t0,-k)),listput(raw,k))
      );
      if(#raw!=1,error("small exception generator"));
      listput(small,[h,raw[1]])
    )
  );
  if(v<25,print("small v, s, d, plus and minus least norms and conductors ",[v,s,d,Vec(small)]));
  return(v>=25)
};

check_pair_family(V) = {
  my(poly=pair_forms(x,1)[5],degrees,h=List(),labels=List(),tested=0,groups=0,all_four=0);
  for(i=1,2,
    my(p=[13,43][i],decomp=factor(Mod(1,p)*poly));
    if(poldisc(poly)%p==0,error("ramified symmetry certificate"));
    degrees=vecsort(vector(matsize(decomp)[1],j,poldegree(decomp[j,1])));
    if(degrees!=[[6],[1,5]][i],error("wrong Frobenius cycle type"));
    print("sextic certificate p,degrees ",[p,degrees])
  );
  forstep(v=1,V,2,for(s=2*v,(21*v)\10,
    if(s%2,next);
    my(row=pair_forms(s,v),a=row[1],b=row[2],t=row[3],u=row[4],d=row[5]);
    if(d<=0 || a<=b || b<=1,error("bad sector"));
    if(!issquarefree(d),next);
    if(!isfundamental(-d) || 4*a^2>=d || gcd(d,a*b)!=1,error("ideal conditions"));
    my(F=qfbred(Qfb(a,t,a^2)),G=qfbred(Qfb(b,u,b^2)),L=four_lines(F,G));
    if(component(F,1)!=a || component(G,1)!=b || #L!=4,error("dependent classes or wrong least norms"));
    if(component(qfbpow(F,3),1)!=1 || component(qfbpow(G,3),1)!=1,error("wrong order"));
    all_four+=check_other_lines(s,v,F,G,d);
    if(v<=81,
      my(cyc=quadclassunit(-d)[2],rk=sum(i=1,#cyc,cyc[i]%3==0));
      if(rk<2,error("class group rank"));
      groups++;
      if(d==19427,print("worked pair s,v,d,norms,traces,class group,plane ",[s,v,d,a,b,t,u,cyc,L]))
    );
    listput(h,d);listput(labels,[d,a,b]);tested++
  ));
  if(tested!=#Set(Vec(labels)) || !groups,error("repeated pair label or no independent group"));
  for(i=1,4,check_pair_local([13,19,29,43][i]));
  certify_example();
  print("exact same-field family V,parameter pairs,distinct fields,full class groups ",[V,tested,#Set(Vec(h)),groups]);
  print("complete four least norms and raw conductors for v>=25 ",all_four);
  print("PASS two independent conductor-one classes in a common field")
};
check_pair_family(1000);
