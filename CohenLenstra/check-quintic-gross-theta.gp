\\ Gross's two level-11 ternary theta series and the exact 5-class group.
\\ Run with: gp -q -s 128M check-quintic-gross-theta.gp
demand(ok,msg)=if(!ok,error(msg));

\\ Keep y,z nonnegative. Sign change of (x,y) preserves both congruences.
\\ The signed x loop and the two multiplicities count all lattice points.
theta_shells(bound,which)={
  my(out=vector(bound),scale=if(which==1,1,3),cz=if(which==1,11,33));
  for(z=0,sqrtint(scale*bound\cz),
    my(afterz=scale*bound-cz*z^2);
    forstep(y=if(which==1,0,z%2),sqrtint(afterz\11),if(which==1,1,2),
      my(fixed=11*y^2+cz*z^2,xmax=sqrtint(scale*bound-fixed));
      my(step=if(which==1,2,3),start=-xmax+(y+xmax)%step);
      my(weight=(1+(z>0))*(1+(y>0)));
      forstep(x=start,xmax,step,
        my(n=(fixed+x^2)/scale);
        if(n,out[n]+=weight)
      )
    )
  );
  demand(vecmin(apply(n->(n%2==0),out)),"lattice sign pairs");
  out/2
};

\\ Independent representation count at a single index, using square tests.
theta_at(n,which)={
  my(scale=if(which==1,1,3),cz=if(which==1,11,33),s=0);
  for(z=-sqrtint(scale*n\cz),sqrtint(scale*n\cz),
    my(remz=scale*n-cz*z^2);
    for(y=-sqrtint(remz\11),sqrtint(remz\11),
      if(which==2 && (y-z)%2,next);
      my(t=remz-11*y^2,x);
      if(!issquare(t,&x),next);
      my(step=if(which==1,2,3));
      if((x-y)%step==0,s++);
      if(x && (-x-y)%step==0,s++)
    )
  );
  demand(s%2==0,"square test sign pairs");
  s/2
};

\\ An independent count of primitive reduced binary forms gives h(D).
class_numbers(bound)={
  my(fund=vector(bound,j,isfundamental(-j)),counts=vector(bound));
  for(a=1,sqrtint(bound\3),for(b=-a+1,a,
    for(c=a+(b<0),(bound+b^2)\(4*a),
      my(n=4*a*c-b^2);
      if(fund[n] && gcd(gcd(a,b),c)==1,counts[n]++)
    )
  ));
  counts
};
primary5(cyc)=select(t->t>1,apply(t->5^valuation(t,5),cyc));

\\ Count 3u^2-2uv+15v^2 independently by enumerating both signed variables.
binary_parity(bound)={
  my(out=vector(bound));
  for(v=-sqrtint(3*bound\44),sqrtint(3*bound\44),
    my(tmax=sqrtint(3*bound-44*v^2));
    forstep(t=-tmax+(-v+tmax)%3,tmax,3,
      my(u=(t+v)/3,n=3*u^2-2*u*v+15*v^2);
      if(n,out[n]++)
    )
  );
  out/2
};

check_parity(bound,a,b,h)={
  my(g=x^3-x^2+x+1,f=x^3-2*x^2-40*x-158,E=ellinit([0,-1,1,-10,-20]));
  my(cubic=bnfinit(g,1),sextic=bnfinit(polredabs(polcompositum(g,x^2+1)[1]),1));
  demand(subst(f,x,Mod(3*x^2-7*x+4,g))==0 && polisirreducible(g) && cubic.disc==-44,"two-division cubic");
  demand(bnfcertify(cubic) && cubic.no==1 && bnfcertify(sextic) && sextic.no==1 && sextic.disc==-30976,"residual field certificates");
  demand(apply(P->[P.e,P.f],idealprimedec(cubic,2))==[[3,1]] && apply(P->[P.e,P.f],idealprimedec(sextic,2))==[[6,1]],"unique dyadic prime");
  my(Q=Qfb(3,-2,15),id=Qfb(1,0,44));
  demand(qfbclassno(-176)==6 && Q^6==id && Q^3!=id && Q^2!=id,"ring class and inverse");
  my(bin=binary_parity(bound),evenTraceDivisors=vector(bound),primeCount=0);
  my(fixedPrecision=vector(4),witness=[],largest=-1);
  forprime(q=3,bound,
    if(q==5 || q==11,next);
    my(irred=polisirreducible(Mod(1,q)*g));
    demand((ellap(E,q)%2)==irred,"odd trace and irreducible cubic");
    primeCount++;
    if(!irred,forstep(n=q,bound,q,evenTraceDivisors[n]++))
  );
  my(fund=0,oddFund=0,eligible=0,oddEligible=0,eligiblePrime=0,oddPrime=0);
  my(allLocal=0,bytype=matrix(2,3));
  demand(isprime(97) && 97%24==1 && kronecker(97,5)==-1 && polisirreducible(Mod(1,97)*g),"fixed factor for every lift depth");
  for(n=12,bound,
    if(!h[n],next);
    fund++;
    my(parity=(b[n]-a[n])%2);
    demand(bin[n]%2==parity,"ternary parity from one binary form");
    if(kronecker(-n,5)==-1 && kronecker(-n,11)!=1,
      my(s=if(n%4,n,n/4),t=if(s%11,s,s/11));
      my(predicted=(s%2 && !evenTraceDivisors[t]));
      demand(predicted==parity,"all local splitting and 2-adic types");
      my(m=b[n]-a[n],k=evenTraceDivisors[n],ramified=(n%11==0));
      demand((2^(1+ramified)*m^2)%2^k==0,"integral modular-symbol divisibility");
      if(m,
        for(j=0,3,if(m%2^(j+1),fixedPrecision[j+1]++));
        if(k>largest,largest=k;witness=[-n,k,m,ramified])
      );
      allLocal++;
      bytype[1+(s%11==0),if(n%2,1,if(s%2,2,3))]+=parity
    );
    if(gcd(n,110)!=1,next);
    oddFund++;
    demand((evenTraceDivisors[n]==0)==parity,"all prime factors have odd Frobenius trace");
    if(kronecker(-n,5)!=-1 || kronecker(-n,11)!=-1,next);
    eligible++;oddEligible+=parity;
    if(isprime(n),eligiblePrime++;oddPrime+=parity)
  );
  print("Residual cubic and sextic discriminants / class numbers / dyadic indices: ",[cubic.disc,sextic.disc,cubic.no,sextic.no,3,6]);
  print("Binary parity / squarefree prime-factor parity / good prime traces: ",[fund,oddFund,primeCount]);
  print("Eligible odd fields / odd coefficient / eligible prime fields / odd coefficient: ",[eligible,oddEligible,eligiblePrime,oddPrime]);
  print("All local tests above 11 / odd counts by 11 and 2: ",[allLocal,bytype]);
  print("Counts detected modulo 2,4,8,16 / witness [D,k,m,11 ramified]: ",[fixedPrecision,witness])
};

audit(bound)={
  my(a=theta_shells(bound,1),b=theta_shells(bound,2),h=class_numbers(bound));
  my(table=[[3,1],[4,-1],[11,-1],[12,-1],[15,1],[16,2],[20,1],[23,-1],[27,-1],[31,-1],[36,0],[44,1],[47,0],[48,0],[55,1],[56,2],[59,-1],[60,-3],[64,-2],[67,3],[71,1]]);
  foreach(table,row,my(n=row[1]);demand(b[n]-a[n]==row[2] && a[n]==theta_at(n,1) && b[n]==theta_at(n,2),"Gross section 13 and independent norm enumeration"));
  check_parity(bound,a,b,h);
  my(total=0,scope=0,cert=0,unit=0,once=0,deep=0,zero=0,order25=0,excludes=0,planes=0,hit0=0);
  my(bygroup=Map(),records=Map(),collision=Map(),cycex=Map(),planeex=Map(),opposite=Map());
  for(n=3,bound,
    if(!h[n],next);
    total++;
    my(D=-n,k11=kronecker(D,11),w=if(n==3,3,if(n==4,2,1)));
    my(m=b[n]-a[n]);
    demand(w*(3*a[n]+2*b[n])==3*(1-k11)*h[n],"exact Gross Eisenstein mass including exceptional units");
    if(kronecker(D,5)!=-1 || k11==1,next);
    scope++;
    my(g=[]);
    if(h[n]%5==0,
      my(K=bnfinit(quadpoly(D),1));demand(bnfcertify(K)==1 && K.no==h[n],"certified class number and basis");
      cert++;g=primary5(K.cyc)
    );
    my(r=#g);
    demand(m%5^r==0,"rank divisibility of theta coefficient");
    demand((m%5==0)==(r>0),"Gross's first congruence");
    if(m==0,zero++,if(m%5,unit++,if(m%25,once++,deep++)));
    if(m%5==0 && m%25,demand(r==1,"cyclic detection"));
    if(m && r==1,
      my(f2=(g[1]>=25),genuine=(valuation(m,5)>=2));
      if(f2!=genuine && !mapisdefined(opposite,f2),
        mapput(opposite,f2,[D,h[n],k11,a[n],b[n],g])
      )
    );
    if(h[n]%25==0 && h[n]%125,
      order25++;
      if(m%25,excludes++;demand(g==[25],"cyclic exclusions from the order-25 slice"));
      if(g==[5,5],planes++;if(!m,hit0++));
      my(key=[k11,a[n],b[n]]);
      if(mapisdefined(records,key),
        my(prev=mapget(records,key));
        if(prev[2]!=g && !mapisdefined(collision,sign(m)),mapput(collision,sign(m),[prev,[D,g],key,h[n]]))
      ,mapput(records,key,[D,g]))
    );
    if(m && m%25==0,
      if(r==2,
        if(!mapisdefined(planeex,r),mapput(planeex,r,[D,h[n],a[n],b[n],g])),
        if(!mapisdefined(cycex,r),mapput(cycex,r,[D,h[n],a[n],b[n],g]))
      )
    );
    mapput(bygroup,r,if(mapisdefined(bygroup,r),mapget(bygroup,r),0)+1)
  );
  print("Bound / fundamental fields / local slice / certified nontrivial: ",[bound,total,scope,cert]);
  print("Theta unit / valuation one / finite valuation at least two / zero: ",[unit,once,deep,zero]);
  print("Exact order 25 / excluded by nondivisibility by 25 / exact [5,5] / those with zero coefficient: ",[order25,excludes,planes,hit0]);
  print("Rank census: ",Mat(bygroup));
  print("Theta collisions (including splitting type at 11 and full h): ",Mat(collision));
  print("Nonzero multiples of 25 in cyclic and noncyclic cases: ",[Mat(cycex),Mat(planeex)]);
  print("Opposite lift behavior, keyed by whether the class-group lift exists: ",Mat(opposite));
  demand(scope==unit+once+deep+zero && cert==scope-unit && excludes+planes<=order25,"census partitions");
  demand(mapget(opposite,0)==[-37987,35,-1,32,57,[5]],"genuine lift only");
  demand(mapget(opposite,1)==[-2887,25,-1,28,33,[25]],"class-group lift only")
};

\\ The minus modular symbol is odd. Reflection pairs j with |D|-j.
\\ Normalizing by D=-3 removes the period and orientation convention.
twisted_symbol(data,D)={
  my(n=-D);
  2*sum(j=1,(n-1)\2,my(c=kronecker(D,j));if(c,c*mseval(data[1],data[2],[oo,j/n]),0))
};

\\ Sum an integral minus symbol over all units, allowing an imprimitive character.
integral_symbol(data,M,D)={
  2*sum(j=1,M,if(gcd(j,M)==1,kronecker(D,j)*mseval(data[1],data[2],[oo,j/M]),0))
};

check_hecke_symbols()={
  my(E=ellinit([0,-1,1,-10,-20]),data=msfromell(E,-1),relations=0,compared=0);
  demand(2*mseval(data[1],data[2])==[0,1,-1],"integral values on all Manin generators");
  demand(integral_symbol(data,3,-3)==2,"primitive discriminant -3 calibration");
  foreach([-3,-4,-7,-8,-11,-15,-20,-23,5,8,13],D,
    foreach([1,5,7],u,
      if(gcd(abs(D),u)>1,next);
      my(M=abs(D)*u,old=integral_symbol(data,M,D));
      foreach([3,5,7,13,17],q,
        if(M%q==0,next);
        my(factor=ellap(E,q)-2*kronecker(D,q));
        demand(integral_symbol(data,M*q,D)==factor*old,"imprimitive Hecke recurrence");
        relations++
      )
    )
  );
  for(n=3,2000,
    if(!isfundamental(-n) || kronecker(-n,5)!=-1 || kronecker(-n,11)==1,next);
    my(m=theta_at(n,2)-theta_at(n,1));
    demand(integral_symbol(data,n,-n)==2^(1+(n%11==0))*m^2,"all small primitive central symbols");
    compared++
  );
  print("Hecke recurrences / primitive integral symbols through 2000: ",[relations,compared])
};

check_witnesses()={
  my(E=ellinit([0,-1,1,-10,-20]),data=msfromell(E,-1),baseline=twisted_symbol(data,-3));
  demand(baseline!=0,"nonzero calibration");
  my(rows=[[-2887,25,28,33,[25]],[-37987,35,32,57,[35]],[-432323,175,200,225,[175]],[-449003,175,200,225,[35,5]]]);
  foreach(rows,row,
    my(D=row[1],n=-D,K=bnfinit(quadpoly(D),1),a=theta_at(n,1),b=theta_at(n,2));
    demand(isfundamental(D) && kronecker(D,11)==-1 && kronecker(D,5)==-1,"both inert local characters");
    demand(isprime(n) && bnfcertify(K) && K.no==row[2] && K.cyc==row[5],"prime discriminant and full certified class group");
    demand(a==row[3] && b==row[4] && a/2+b/3==K.no,"independent enumeration and class mass");
    my(m=b-a,ratio=twisted_symbol(data,D)/baseline);
    demand(ratio==m^2,"exact modular-symbol sum versus signed ternary counts");
    my(twist=ellminimalmodel(elltwist(E,D)),red=ellglobalred(twist));
    demand(red[1]%5 && red[3]%5 && elltors(twist)[1]%5,"good reduction at 5, unit Tamagawa product and no rational 5-torsion");
    print("Prime witness [D,h,a,b,m,normalized modular symbol,class factors]: ",[D,K.no,a,b,m,ratio,K.cyc])
  );
  print("All Gross theta checks passed.")
};

\\ Slice each ternary lattice by z. The first binary form is the norm form of Q(sqrt(-11)).
even_norm_counts(s)={
  my(A=0,B=0,hform=Qfb(1,1,3),qform=Qfb(3,2,4));
  demand(s>1 && s%2 && s%11 && issquarefree(s),"positive odd squarefree norm parameter coprime to 11");
  for(z=0,sqrtint(s\11),
    my(t=s-11*z^2,count=sumdiv(t,d,kronecker(-11,d)));
    if(count!=#qfbsolve(hform,t,3),error("principal binary norm"));
    A+=(1+(z>0))*count
  );
  for(z=0,sqrtint(4*s\11),
    my(t=4*s-11*z^2,rep=if(z%2,t,t/4));
    if(!rep,error("axis"));
    B+=(1+(z>0))*#qfbsolve(qform,rep,3)
  );
  [A,B]
};
check_deep_witnesses()={
  my(g=x^3-x^2+x+1,expected=Map([-36588788,[2440,[610,2,2],2914,2949];-442506628,[3200,[800,2,2],3782,3927];-338794228,[4000,[1000,2,2],4782,4827]]));
  foreach([[181,521],[181,6301],[661,1321]],pq,
    my(s=97*pq[1]*pq[2],d=-4*s,K=bnfinit(quadpoly(d),1));
    if(!bnfcertify(K) || !isfundamental(d) || kronecker(d,5)!=-1 || kronecker(d,11)!=-1,error("field check"));
    foreach(pq,q,if(!isprime(q) || q%20!=1 || !polisirreducible(Mod(1,q)*g),error("prime condition")));
    my(v=even_norm_counts(s),a=v[1],b=v[2],m=b-a);
    demand(3*a+2*b==6*K.no && m%2==1 && valuation(m,5)==1,"mass, parity and 5-adic valuation");
    demand(mapget(expected,d)==[K.no,K.cyc,a,b],"three full class groups and both coefficients");
    print("Deep witness: ",[d,K.no,K.cyc,a,b,m,valuation(m,5)])
  )
};

\\ The same 97q1q2 family also contains the exact elementary group of order 25.
check_fixed_elementary()={
  my(p=881,q=19661,s=97*p*q,D=-4*s,g=x^3-x^2+x+1);
  foreach([p,q],v,demand(isprime(v) && v%20==1 && polisirreducible(Mod(1,v)*g),"elementary witness primes"));
  my(K=bnfinit(quadpoly(D),1),theta=even_norm_counts(s),m=theta[2]-theta[1]);
  demand(bnfcertify(K) && K.no==21800 && K.cyc==[1090,10,2],"full class certificate");
  demand(theta==[26070,26295] && m==225 && 3*theta[1]+2*theta[2]==6*K.no,"elementary witness theta coefficients");
  demand(kronecker(D,5)==-1 && kronecker(D,11)==-1 && K.zk==[1,x],"field and coordinate basis");
  my(rows=[[40126,161,[208019555708,6013116]~],[38773,13766,[-98334561385,-6811722]~]]);
  my(forms=List(),neutral=Qfb(1,0,s));
  for(i=1,2,
    my(A=rows[i][1],u=rows[i][2],I=idealhnf(K,[A,u;0,1]),v=bnfisprincipal(K,I,0));
    demand(v==if(i==1,[218,0,0]~,[0,2,0]~) && idealpow(K,I,5)==idealhnf(K,rows[i][3]),"independent ideal coordinates and principal powers");
    my(F=Qfb(A,2*u,(u^2+s)/A));demand(F^5==neutral,"order five under form composition");listput(forms,F)
  );
  my(products=Set(concat(vector(5,i,vector(5,j,qfbred(forms[1]^(i-1)*forms[2]^(j-1)))))));
  demand(#products==25,"all 25 products have distinct reduced forms");
  print("Elementary 97-family witness [D,h,a,b,m,distinct form products]: ",[D,K.no,theta[1],theta[2],m,#products])
};

check_fixed_elementary();
check_deep_witnesses();
check_hecke_symbols();
audit(100000);
check_witnesses();
