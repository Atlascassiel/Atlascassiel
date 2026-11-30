\\ PARI/GP. Run with gp -qf check-critical-torsion-norms.gp </dev/null.
\\ All discriminant intervals are X < |D| <= 2X. A mark is an inverse pair.

two_state(D) = if(D%2,if(D%8==1,1,2),if(D%16==12,3,if(D%16==8,4,0)));

exact_order(Q,k) = {
  my(unit=qfbpow(Q,0), primes=factor(k)[,1]);
  if(qfbpow(Q,k)!=unit,return(0));
  for(i=1,#primes,if(qfbpow(Q,k/primes[i])==unit,return(0)));
  return(1)
};

\\ Positive trace gives one orientation for each primitive critical mark.
trace_marks(X,k) = {
  my(rows=List(), n=0, maxnorm=sqrtnint(X,k));
  for(a=2,maxnorm,
    my(H=4*a^k);
    if(H<=X,next);
    my(lo=max(1,if(H>2*X,sqrtint(H-2*X-1)+1,0)), hi=sqrtint(H-X-1));
    for(x=lo,hi,
      my(d=H-x^2);
      if(!isfundamental(-d),next);
      if(gcd(x,a)!=1,error("imprimitive critical generator ",[d,a,x]));
      my(b=abs((x+a)%(2*a)-a));
      if((b^2+d)%(4*a) || !b || b>=a,error("critical form ",[d,a,x,b]));
      listput(rows,[d,a,b]); n++
    )
  );
  my(result=Set(Vec(rows)));
  if(#result!=n,error("duplicate orientation"));
  return(result)
};

\\ Enumerate reduced forms directly. Every odd-order nonidentity inverse pair
\\ has one member with 0 < b < a < c. This path uses only Gauss composition.
form_marks(X,k,maxnorm) = {
  my(rows=List());
  for(a=2,maxnorm,for(b=1,a-1,
    for(c=max(a+1,(X+b^2)\(4*a)+1),(2*X+b^2)\(4*a),
      my(d=4*a*c-b^2);
      if(isfundamental(-d) && exact_order(Qfb(a,b,c),k),listput(rows,[d,a,b]))
    )
  ));
  return(Set(Vec(rows)))
};

critical_census(X,k) = {
  my(rows=trace_marks(X,k), direct=form_marks(X,k,sqrtnint(X,k)));
  if(rows!=direct,error("critical mark sets differ ",[X,k]));
  my(fields=Set(vector(#rows,i,rows[i][1])), n=vector(4), example=[]);
  for(i=1,#fields,n[two_state(-fields[i])]++);
  for(i=2,#rows,if(!#example && rows[i][1]==rows[i-1][1],example=[rows[i-1],rows[i]]));
  print("critical ",[X,k,#rows,#fields,n,example]);
  return([#rows,#fields])
};

\\ Recover a generator of the actual ideal power. Column HNF equality checks
\\ the entire ideal, including its orientation at split or ramified primes.
power_generator(K,d,a,b,k) = {
  my(e=d%2, I=idealhnf(K,a,'t+(b-e)/2), J=idealpow(K,I,k));
  for(y=1,sqrtint((4*a^k)\d),
    my(x);
    if(!issquare(4*a^k-d*y^2,&x) || !x,next);
    forstep(s=-1,1,2,
      if((s*x-e*y)%2,next);
      if(idealhnf(K,y*'t+(s*x-e*y)/2)==J,return([x,y]))
    )
  );
  error("no ideal-power generator ",[d,a,b,k])
};

rank_two_census(X) = {
  my(rows=form_marks(X,3,sqrtint((2*X)\3)), byD=vector(X), pairs=0, small=0, powers=0, fields=0, checked=0);
  for(i=1,#rows,
    my(d=rows[i][1], j=d-X);
    if(byD[j]==0,byD[j]=[]);
    byD[j]=concat(byD[j],[rows[i]])
  );
  for(j=1,X,
    my(d=X+j);
    if(!isfundamental(-d),next);
    my(m=if(byD[j]==0,0,#byD[j]), cyc=quadclassunit(-d)[2]);
    my(T=prod(t=1,#cyc,gcd(3,cyc[t])));
    if(2*m+1!=T,error("form and class-group 3-torsion disagree ",d));
    checked++;
    if(m<2,next);
    fields++;
    my(e=d%2,K=nfinit('t^2-e*'t+(d+e^2)/4), P=vector(m));
    for(i=1,m,P[i]=power_generator(K,d,byD[j][i][2],byD[j][i][3],3); powers++);
    my(perfield=0);
    for(i=1,m-1,for(h=i+1,m,
      my(a=byD[j][i][2],b=byD[j][h][2],x=P[i][1],y=P[i][2],u=P[h][1],z=P[h][2]);
      my(F=4*(z^2*a^3-y^2*b^3));
      if(!F || (z*x-y*u)*(z*x+y*u)!=F,error("degenerate or bad factor ",[d,i,h]));
      if(d^2*(y*z)^2>16*(a*b)^3,error("coordinate bound"));
      if((a*b)^5<=X^4,small+=8);
      perfield+=8
    ));
    if(perfield!=(T-1)*(T-3),error("ordered independent classes ",d));
    pairs+=perfield
  );
  print("rank-two ",[X,checked,fields,powers,pairs,small]);
  return([checked,powers,pairs,small])
};

local_census() = {
  my(total=0);
  forstep(k=3,15,2,
    my(n=vector(4));
    for(a=0,3,for(x=0,7,my(s=two_state(x^2-4*a^k)); if(s,n[s]++)));
    if(n!=[8,8,2,2],error("two-adic masses ",[k,n]));
    total+=32;
    forprime(q=3,17,
      my(h=vector(4), m=q^2);
      for(a=0,m-1,
        my(v=4*a^k);
        for(x=0,m-1,
          my(D=x^2-v,s=kronecker(D,q));
          h[if(D%m==0,4,if(!s,3,if(s==1,1,2)))]++
        )
      );
      if(h!=[m*(m-q)/2,m*(m-q)/2,q*(q-1)^2,2*q^2-q],error("odd masses ",[k,q,h]));
      total+=m^2
    )
  );
  print("local residue pairs ",total)
};

\\ The quadrature is diagnostic. Everything in the field counts is integral.
root_integral(k,j) = 2/(k*4^(1./k))*intnum(t=0,sqrt(4-j), t^2*(j+t^2)^(1./k-1));

critical_scale_check() = {
  my(P=100000, C=5/8*(root_integral(3,1)-root_integral(3,2)));
  forprime(q=3,P,C*=1-2/q^2+1/q^3);
  print("critical cubic constant, finite product ",Strprintf("%.9f",C)," (relative omitted mass <= ",2/P,")");
  forstep(j=18,22,2,
    my(X=2^j, rows=trace_marks(X,3), fields=Set(vector(#rows,i,rows[i][1])));
    print("critical cubic scale ",[X,#rows,#fields,Strprintf("%.6f",#fields/X^(5./6))])
  )
};

conductor_volume_check() = {
  my(P=100000, localmass=5/8);
  forprime(q=3,P,localmass*=1.-2/q^2+1/q^3);
  forstep(k=3,11,2,
    my(u=1./2-1./k, w=1./2+1./k);
    my(B=gamma(u)*gamma(1./2)/(k*gamma(u+1./2)));
    my(I=intnum(z=0,1,4*(1-z^2)^(k-3)/sqrt(sum(h=0,2*k-1,(1-z^2)^h))));
    if(abs(B-I)>1e-24,error("beta integral ",k));
    my(V=4^(-1./k)/2*B*(2^w-1)/w);
    print("full conductor-one constant ",[k,Strprintf("%.9f",V*localmass)])
  )
};

\\ A finite check of the field-versus-mark distinction in Hough's subfamily.
height_band_check(X,k,h,l) = {
  my(lo=sqrtnint(X^h,l), hi=sqrtnint(2^l*X^h,l));
  if(lo^l<X^h,lo++);
  my(rows=form_marks(X,k,hi), slice=List());
  for(i=1,#rows,if(rows[i][2]>=lo && rows[i][1]%16==8,listput(slice,rows[i])));
  my(fields=Set(vector(#slice,i,slice[i][1])), rep=0);
  for(i=2,#slice,if(slice[i][1]==slice[i-1][1],rep++));
  if(#slice-#fields!=rep,error("height band collisions"));
  print("height band ",[X,k,h/l,lo,hi,#slice,#fields])
};

\\ Recover the least ideal from a trace of odd power. The return value is
\\ its positive middle form coefficient, or zero if the marking fails.
odd_trace_mark(d,a,x,y,k) = {
  if(k<3 || !(k%2),error("expected odd exponent at least three"));
  if(a<2 || x<1 || y<1 || x^2+d*y^2!=4*a^k,return(0));
  my(r=gcd(a,d), e=d%2);
  if(!issquarefree(r) || gcd(r,a/r)!=1,return(0));
  my(content=r^((k-1)/2));
  if(x%content || y%content,return(0));
  my(u=x/content,v=y/content);
  if((u-e*v)%2,return(0));
  my(m=(u-e*v)/2);
  if(gcd(m,v)!=1 || gcd(v,a)!=1,return(0));
  my(j=lift(Mod(m,a)/Mod(v,a)), b=abs((2*j+e+a)%(2*a)-a));
  if(!b || b>=a || (b^2+d)%(4*a) || b^2+d<=4*a^2,return(0));
  return(b)
};

cube_mark(d,a,x,y) = odd_trace_mark(d,a,x,y,3);

\\ Collect all inverse pairs killed by k whose least norm is at most cap.
\\ No field loop: each positive trace has a unique possible field.
order_trace_list(X,k,cap) = {
  my(L=List(), cnt=0);
  for(a=2,min(cap,sqrtint((2*X)\3)),
    my(H=4*a^k);
    if(H<=X,next);
    for(x=1,sqrtint(H-X-1),
      my(v=H-x^2, t=core(v), d=if(t%4==3,t,4*t), y);
      if(d<=X || d>2*X || v%d || !issquare(v/d,&y),next);
      my(b=odd_trace_mark(d,a,x,y,k));
      if(b,listput(L,[d,a,b]);cnt++)
    )
  );
  my(rows=Set(Vec(L)));
  if(#rows!=cnt,error("duplicate odd-power mark"));
  return(rows)
};

compare_order_traces(X,k,cap) = {
  my(rows=order_trace_list(X,k,cap), ref=List());
  fordiv(k,j,if(j>1,
    my(t=form_marks(X,j,min(cap,sqrtint((2*X)\3))));
    for(i=1,#t,listput(ref,t[i]))
  ));
  if(rows!=Set(Vec(ref)),error("odd-power lists differ ",[X,k,cap]));
  print("odd-power traces ",[X,k,cap,#rows])
};

conductor_one_fields(X,k) = {
  my(L=List(), marks=0, crit=0);
  for(a=2,sqrtint((2*X)\3),
    my(H=4*a^k);
    if(H<=X,next);
    my(lo=max(1,if(H>2*X,sqrtint(H-2*X-1)+1,0)));
    for(x=lo,sqrtint(H-X-1),
      my(d=H-x^2);
      if(!isfundamental(-d),next);
      my(b=odd_trace_mark(d,a,x,1,k));
      if(!b || !exact_order(Qfb(a,b,(b^2+d)/(4*a)),k),next);
      marks++; if(a^k<=X,crit++); listput(L,d)
    )
  );
  print("all conductor-one fields ",[X,k,marks,#Set(Vec(L)),crit])
};

\\ No loop over fields, forms, or class groups. Enumerate signed divisors.
divisor_pairs(X,k=3) = {
  if(!isprime(k) || k==2,error("expected odd prime in line count"));
  my(U=sqrtint((2*X)\3), L=List(), tested=0, ram=0, equalnorm=0, shared=0, short=0);
  for(a=2,U,for(b=a,U,
    for(y=1,sqrtint((4*a^k)\(X+1)),for(z=1,sqrtint((4*b^k)\(X+1)),
      if(gcd(y,z)!=1,next);
      my(R=4*(z^2*a^k-y^2*b^k));
      if(!R,next);
      fordiv(abs(R),h,
        my(f=sign(R)*h,g=R/f);
        if((g+f)%(2*z) || (g-f)%(2*y),next);
        my(x=(g+f)/(2*z),u=(g-f)/(2*y));
        if(x<=0 || u<=0 || (4*a^k-x^2)%(y^2),next);
        my(v=(4*a^k-x^2)/y^2, scale);
        if(v<=X,next);
        my(t=core(v),d=if(t%4==3,t,4*t));
        if(d<=X || d>2*X || v%d || !issquare(v/d,&scale),next);
        tested++;
        my(i=odd_trace_mark(d,a,x,scale*y,k),j=odd_trace_mark(d,b,u,scale*z,k));
        if(!i || !j || (a==b && i>=j),next);
        listput(L,[d,a,i,b,j]);
        if(gcd(d,a*b)>1,ram++);
        if(a==b,equalnorm++);
        if(scale>1,shared++);
        if(a*b*y*z<=X,short++)
      )
    ))
  ));
  my(rows=Set(Vec(L)));
  if(#rows!=#L,error("duplicate divisor labels ",X));
  if(k==3 && #rows%6,error("incomplete rank-two subspaces ",X));
  print("integer divisor count ",[X,k,tested,#rows,8*#rows,ram,equalnorm,shared,short]);
  return(rows)
};

compare_divisors(X,k=3) = {
  my(marks=form_marks(X,k,sqrtint((2*X)\3)), lines=List());
  for(i=1,#marks,
    for(j=i+1,#marks,
      if(marks[i][1]!=marks[j][1],break);
      listput(lines,[marks[i][1],marks[i][2],marks[i][3],marks[j][2],marks[j][3]])
    )
  );
  if(divisor_pairs(X,k)!=Set(Vec(lines)),error("elementary and form pair lists differ ",[X,k]));
  if(k>3,
    my(total=0);
    for(d=X+1,2*X,if(isfundamental(-d),
      my(cyc=quadclassunit(-d)[2],T=prod(i=1,#cyc,gcd(k,cyc[i])));
      total+=(T-1)*(T-k)
    ));
    if(8*#lines-(k-3)*2*#marks!=total,error("dependent pair correction"));
    print("line correction ",[X,k,#lines,2*#marks,total])
  )
};

run_critical_checks() = {
  my(cases=[[1000,3],[8000,3],[30000,3],[80000,3],[3125,5],[32768,5],[2187,7],[19683,9],[8192,13],[32768,15]]);
  my(tot=[0,0]);
  for(i=1,#cases,tot+=critical_census(cases[i][1],cases[i][2]));
  print("critical totals ",tot);
  my(s=rank_two_census(4000)+rank_two_census(12000));
  print("rank-two totals ",s);
  local_census();
  critical_scale_check();
  conductor_volume_check();
  height_band_check(32768,3,7,20);
  height_band_check(65536,5,2,9);
  compare_divisors(1000);
  compare_divisors(4000);
  compare_divisors(12000);
  compare_divisors(30000);
  compare_divisors(180,5);
  compare_divisors(70,7);
  compare_order_traces(4000,3,1000);
  compare_order_traces(1500,5,1000);
  compare_order_traces(480,7,1000);
  compare_order_traces(120,9,1000);
  compare_order_traces(32768,9,4);
  compare_order_traces(400,15,4);
  compare_order_traces(30000,25,2);
  compare_order_traces(30000,27,2);
  conductor_one_fields(4000,3);
  conductor_one_fields(12000,3);
  conductor_one_fields(4000,5);
  conductor_one_fields(262144,3);
  conductor_one_fields(1048576,3);
  print("PASS critical torsion norms")
};
run_critical_checks();
