\\ Load check-trace-form-classes.gp, check-mirror-trace-powers.gp and
\\ sextic_prime_witness.gp before running these checks.

gaussian_mark(s,v,D,{checktrace=0}) = {
  my(a=s^2+4*s*v+13*v^2,b=s^3+8*s^2*v+26*s*v^2+52*v^3);
  my(d=s^6-56*s^3*v^3+676*v^6,P=x^3-9*a*x-9*b,R=Qfb(3*a,3*b,a^2));
  my(one=Qfb(1,1,(D+1)/4));
  if(D!=3*d || !issquarefree(d) || d%24!=13 || a%3==0 || b%3==0 ||
     4*a^3-3*b^2!=d || poldisc(P)!=729*d || nfdisc([P,[3]])!=81*d ||
     qfbpow(R,3)!=one || qfbred(R)==one,error("discriminant or order-three class"));
  for(j=1,2,my(q=[7,13][j]);if(v%q==0 && #polrootsmod(P,q),error("expected inert prime")));
  if(checktrace,
    my(E=nfinit(P),L=trace_lattice(E),Q=Vec(qfbred(L[3])),z=Vec(qfbred(R)));
    if(E.disc!=81*d || L[2]!=3 || [Q[1],abs(Q[2]),Q[3]]!=[z[1],abs(z[2]),z[3]],
      error("independent trace lattice")));
  vector(2,j,
    my(n=if(j==1,1,3)*s*v,h=s^3+if(j==1,-26,26)*v^3);
    cubic_form_reading([x^3-3*n*x-h,0,-3*n,-3*h,3],D,3*a,3*b))
};

gaussian_case(s,v,D,orders,raw) = {
  my(mark=apply(z->z[1],gaussian_mark(s,v,D)),idx=select(j->orders[j]%3==0,[1..#orders]));
  my(primeforms=apply(q->Vec(qfbprimeform(-D,q)),[2,5]));
  my(pair=matrix(2,2,i,j,my(n=if(i==1,1,3)*s*v,h=s^3+if(i==1,-26,26)*v^3);
    cubic_form_reading([x^3-3*n*x-h,0,-3*n,-3*h,3],D,primeforms[j][1],primeforms[j][2])[1]));
  if(!pair[1,1] || pair[1,1]!=pair[2,1] || !pair[1,2] || pair[2,2],
    error("oriented readings above two and five"));
  my(a=s^2+4*s*v+13*v^2,b=s^3+8*s^2*v+26*s*v^2+52*v^3,R=Qfb(3*a,3*b,a^2));
  my(one=Qfb(1,1,(D+1)/4),powers=vector(#idx,j,3^valuation(orders[idx[j]],3)));
  my(base=vector(#idx,j,my(k=idx[j],z=raw[k]);
    qfbpow(Qfb(z[1],z[2],z[3]),orders[k]/powers[j])));
  my(table=sextic_top_table(one,base,powers),digits=mapget(table,Vec(qfbred(R))));
  my(support=select(j->digits[j]!=0,[1..#digits]));
  if(!#support,error("unexpected trivial direction"));
  my(height=vecmin(apply(j->valuation(powers[j],3)-1,support)));
  [mark,height]
};
