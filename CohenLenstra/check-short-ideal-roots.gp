\\ PARI/GP. The argument bounds the absolute fundamental discriminant.
\\ Example: read("check-short-ideal-roots.gp"); short_root_census(120000)

\\ Search primitive representations in the target form. This uses no form powers.
first_cube_root(t,a,b,c) = {
  for(n=1,sqrtint(t\3),
    my(ell=gcd(n,t), s=n/ell);
    if(!issquarefree(ell) || gcd(s,t)!=1,next);
    my(A=ell*s^3);
    for(v=0,sqrtint((4*a*A)\t),
      my(w);
      if(!issquare(4*a*A-t*v^2,&w),next);
      forstep(sign=-1,1,2,
        my(z=sign*w-b*v);
        if(z%(2*a),next);
        my(u=z/(2*a));
        if(gcd(u,v)==1,
          if(a*u^2+b*u*v+c*v^2!=A,error("bad primitive representation"));
          return([n,u,v,A])
        )
      )
    )
  );
  return([])
};

\\ Positive trace and positive imaginary coordinate select one ideal from each
\\ conjugate pair, up to units. The size restrictions exclude orders one and three.
trace_roots(bound,maxnorm) = {
  my(pairs=List());
  for(n=2,maxnorm,
    fordiv(n,ell,
      my(s=n/ell, H=ell*s^9);
      if(!issquarefree(ell) || gcd(ell,s)!=1,next);
      for(u=1,sqrtint(4*H-1)\ell,
        my(z=4*H-(ell*u)^2, rad=core(z), D=if(rad%4==3,rad,4*rad));
        if(D>bound || D<=4*n^3 || gcd(n,D)!=ell || z%D,next);
        my(v);
        if(!issquare(z/D,&v) || (ell*u-(D%2)*v)%2,next);
        my(x=(ell*u-(D%2)*v)/2);
        if(gcd(x,v)!=1,next);
        if(gcd(n,v)!=1,error("primitive norm shares a prime with v"));
        my(h0=lift(Mod(x,n)/Mod(v,n)), b=(2*h0+D%2)%(2*n));
        if(b>n,b-=2*n);
        if((b^2+D)%(4*n),error("invalid trace reconstruction"));
        listput(pairs,[D,n,abs(b)])
      )
    )
  );
  my(unique=Set(Vec(pairs)));
  if(#unique!=#pairs,error("trace coordinates repeat a conjugate pair"));
  return(unique)
};

short_root_census(bound) = {
  my(fund=vector(bound,t,isfundamental(-t)), h=vector(bound), forms=vector(bound));
  my(targets=List(), by_target=Map(), torsion=vector(bound,t,1), liftable=vector(bound));
  my(seen_short=vector(bound), seen_eighth=vector(bound), seen_lift=vector(bound));
  my(seen_quarter=vector(bound));
  my(all_totals=vector(7), even_totals=vector(7), certified=0, gap_tests=0);
  my(search_totals=[0,0], hit=[], ramified_hit=[], miss=[], closest=[], least_ratio=0);
  my(scales=[2048,5000,12000], bands=matrix(3,2));
  my(trace_direct=List(), maxnorm=12);
  for(t=3,bound, if(fund[t], h[t]=qfbclassno(-t)));
  for(a=1,sqrtint(bound\3),
    for(b=1-a,a,
      for(c=a+(b<0),(bound+b^2)\(4*a),
        my(t=4*a*c-b^2);
        if(!fund[t],next);
        if(gcd([a,b,c])!=1,error("imprimitive reduced form ",[a,b,c]));
        forms[t]++;
        if(a==1 || h[t]%3,next);
        my(Q=Qfb(a,b,c), unit=Qfb(1,t%2,(t+t%2)/4), cube=qfbpow(Q,3));
        if(cube==unit,
          torsion[t]++; listput(targets,[t,a,b,c]),
          if(h[t]%9==0 && qfbpow(cube,3)==unit,
            my(coeff=Vec(cube), key=[t,coeff[1],coeff[2],coeff[3]], old=[]);
            if(b>0 && a<=maxnorm && t>4*a^3,listput(trace_direct,[t,a,b]));
            if(!mapisdefined(by_target,key,&old),old=[]);
            mapput(by_target,key,concat(old,[[a,b,c]]))
          )
        )
      )
    )
  );
  if(forms!=h,error("reduced-form census disagrees with class numbers"));
  my(trace=trace_roots(bound,maxnorm), trace_types=[0,0,0]);
  if(trace!=Set(Vec(trace_direct)),error("trace and reduced-form root sets differ"));
  for(i=1,#trace,
    my(t=trace[i][1],j=if(t%2,1,if(t%8,2,3)));
    trace_types[j]+=2
  );
  for(i=1,#targets,
    my(key=targets[i], t=key[1], a=key[2], b=key[3], c=key[4]);
    my(roots=[], covered=mapisdefined(by_target,key,&roots));
    if(!covered,roots=[]);
    if(covered && #roots!=torsion[t],error("cube fiber size ",key));
    my(ell=gcd(a,t), s, test=ispower(a/ell,3,&s), n=0, is_short=0);
    if(test,
      n=ell*s;
      my(B=b%(2*n));
      if(B>n,B-=2*n);
      my(R=qfbred(Qfb(n,B,(B^2+t)/(4*n))));
      if(qfbpow(R,3)!=Qfb(a,b,c) || !covered,error("constructed wrong root ",key));
      is_short=(4*n^6<t)
    );
    my(short_roots=select(v->4*v[1]^6<t,roots));
    if(#short_roots!=is_short,error("short-root equivalence ",key));
    if(is_short && short_roots[1][1]!=n,error("wrong recovered norm ",key));
    if(t<=5000,
      my(witness=first_cube_root(t,a,b,c));
      if((#witness>0)!=covered,error("full representation test ",key));
      if(covered && witness[1]!=vecmin(apply(v->v[1],roots)),error("least norm ",key));
      search_totals+=[1,covered]
    );
    for(j=1,#roots,
      my(v=roots[j][1], J=v^3/gcd(v,t)^2);
      for(k=1,j-1,
        my(w=roots[k][1], K=w^3/gcd(w,t)^2);
        if(4*J*K<t,error("two distinct primitive cubes too small ",key));
        gap_tests++
      )
    );
    my(in_family=(t%16==8), eighth=(is_short && 4*n^8<=t));
    if(in_family,
      for(j=1,#scales,
        my(X=scales[j]);
        if(t<4*X || t>8*X,next);
        my(in_band=(a^32>=X^11 && 4^24*a^8<=5^24*X^3));
        my(count=#select(v->v[1]^8>=X && 4^8*v[1]^8<=5^8*X,roots));
        if(count>in_band,error("annular root outside eligible targets ",key));
        bands[j,1]+=count; bands[j,2]+=in_band
      );
      if(eighth && !#hit,hit=[-t,key[2..4],short_roots[1]]);
      if(test && ell>1 && !#ramified_hit,ramified_hit=[-t,key[2..4],ell,n]);
      if(covered && !test && !#miss,miss=[-t,key[2..4],roots]);
      if(#roots>=2,
        my(sorted=vecsort(roots,1), ratio=4*sorted[2][1]^6/t);
        if(!least_ratio || ratio<least_ratio,
          closest=[-t,key[2..4],sorted[1],sorted[2]]; least_ratio=ratio
        )
      )
    );
    my(row=[1,covered,#roots,test,is_short,eighth,(test && ell>1)]);
    all_totals+=row; if(in_family,even_totals+=row);
    liftable[t]+=covered;
    if(covered,seen_lift[t]=1);
    if(#select(v->v[1]^4<=t,roots),seen_quarter[t]=1);
    if(is_short,seen_short[t]=1);
    if(eighth,seen_eighth[t]=1)
  );
  for(t=3,bound,
    if(!fund[t] || h[t]%9,next);
    my(K=bnfinit(quadpoly(-t),1));
    if(K.disc!=-t || K.no!=h[t] || !bnfcertify(K),error("uncertified group ",-t));
    my(first=prod(i=1,#K.cyc,gcd(K.cyc[i],3)));
    my(second=prod(i=1,#K.cyc,gcd(K.cyc[i],9)/gcd(K.cyc[i],3)));
    if(first!=torsion[t] || second!=liftable[t]+1,error("rank disagreement ",-t));
    certified++
  );
  print("absolute discriminant bound ",bound,"; fundamental fields ",vecsum(fund),
        "; reduced forms ",vecsum(forms),"; groups with 9 dividing the order certified ",certified);
  print("Columns: order-3 targets, liftable, order-9 roots, norm test, short test, eighth-power cutoff, norm test with ramification");
  print("all fields ",all_totals);
  print("square-free d=2 mod 4, D=-4d ",even_totals);
  print("family fields [total, with order 9, with short root, with eighth-power root] ",
        [sum(j=0,(bound-8)\16,fund[8+16*j]),sum(j=0,(bound-8)\16,seen_lift[8+16*j]),
         sum(j=0,(bound-8)\16,seen_short[8+16*j]),sum(j=0,(bound-8)\16,seen_eighth[8+16*j])]);
  print("all fields [with order 9, with representative n^4<=D] ",
        [vecsum(seen_lift),vecsum(seen_quarter)]);
  print("complete representation search through ",min(bound,5000)," [targets, least root found] ",search_totals);
  for(j=1,#scales,if(8*scales[j]<=bound,
    print("independent annulus X=",scales[j]," b=5/4 [rooted, targets] ",Vec(bands[j,]))
  ));
  print("distinct-root product inequalities checked ",gap_tests);
  print("trace reconstruction through root norm ",maxnorm,
        ", D>4*n^3; order-nine ideals [odd D, four times odd, eight times odd] ",trace_types);
  print("eighth-power example [D, target, root] ",hit);
  print("norm-test example with ramification [D, target, ell, root norm] ",ramified_hit);
  print("missed lift [D, target, all roots] ",miss);
  print("closest collision [D, target, two roots] ",closest,"; 4*max(norm)^6/|D|=",least_ratio)
};
