\\ Load check-mirror-trace-powers.gp, check-trace-form-classes.gp, and
\\ check-eisenstein-class-symbol.gp first. All group and Frobenius tests are exact.
sc_polynomial(t) = {my(h=3*t-3); x^3-h*x^2-(h+3)*x-1};

sc_conductor(t) = {
  my(fac=factor(t^2-t+1),f=if(t%9==5,1,9));
  for(j=1,matsize(fac)[1],
    my(p=fac[j,1]);
    if(p!=3 && fac[j,2]%3,
      if(p%3!=1,error("unexpected tame conductor prime"));
      f*=p
    )
  );
  return(f)
};

\\ Compare the three Frobenius images in the complete cubic residue algebra.
\\ The exponent of the Dirichlet character is minus the rotation exponent.
sc_prime_reading(t,q) = {
  if((3*(t^2-t+1))%q==0,error("prime divides the polynomial discriminant"));
  my(one=Mod(1,q),z=Mod(one*x,one*sc_polynomial(t)),F=z^q);
  if(F==z,return(0));
  if(F==-(z+1)/z,return(2));
  if(F==-1/(z+1),return(1));
  error("unknown Shanks Frobenius ",[t,q])
};

sc_family(limit,largestPrime) = {
  my(w=Mod(x,x^2+x+1),families=0,unram3=0,primeTests=0,periods=0,vals=vector(3));
  for(t=-limit,limit,
    my(P=sc_polynomial(t),M=t^2-t+1,f=sc_conductor(t));
    if(!polisirreducible(P) || poldisc(P)!=(9*M)^2 || nfdisc(P)!=f^2,
      error("field, polynomial, or conductor ",[t,M,f]));
    families++;unram3+=(f%3!=0);
    forprime(q=2,largestPrime,if((3*M)%q,
      my(v=sc_prime_reading(t,q));
      if(v!=ei_jacobi(t+w,q) || v!=ei_factored(t+w,q),error("prime reading ",[t,q,v]));
      vals[v+1]++;primeTests++
    ));
    for(a=1,31,if(gcd(a*(a+f),3*M)==1,
      if(ei_jacobi(t+w,a)!=ei_jacobi(t+w,a+f),error("conductor period ",[t,a,f]));
      periods++
    ))
  );
  print("Shanks parameters = ",families,", unramified at three = ",unram3,", equal-residue comparisons = ",periods);
  print("prime Frobenius tests = ",primeTests,", exponents [0,1,2] = ",vals);
  print("PASS primitive cubic character")
};

sc_matches(t,primes,labels) = {
  my(M=t^2-t+1);
  for(j=1,#primes,
    if(M%primes[j]==0 || sc_prime_reading(t,primes[j])!=labels[j],return(0))
  );
  return(1)
};

sc_class_census(bound) = {
  my(neg=vector(bound,D,List()),pos=vector(bound,D,List()));
  my(npol=nflist("S3",[1,bound],1),rpol=nflist("S3",[1,27*bound],0));
  for(i=1,#npol,
    my(D=-nfdisc(npol[i]));
    if(D>4 && isfundamental(-D),listput(neg[D],cubic_orientation_data(nfinit(npol[i]))))
  );
  for(i=1,#rpol,
    my(d=nfdisc(rpol[i]),D=0);
    if(d%27==0 && d/27<=bound && isfundamental(-d/27),D=d/27,
      if(d%3==0 && d/3<=bound && (d/3)%3 && isfundamental(-d/3),D=d/3,
        if(d%3 && 3*d<=bound && isfundamental(-3*d),D=3*d)));
    if(D>4,my(T=trace_lattice(nfinit(rpol[i])));listput(pos[D],qfbpow(qfbred(T[3]),2)))
  );
  my(w=Mod(x,x^2+x+1),cache=Map(),used=Map(),fields=0,pairs=0,reps=0,localTests=0);
  my(rankOne=0,lifts=0,cut=[1,5,10,20,50,100],below=vector(#cut),maxShort=0,maxF=0,examples=List());
  for(D=5,bound,if(isfundamental(-D),
    fields++;my(n=#neg[D],mat=matrix(n,n));
    if(n!=#pos[D],error("mirror count ",D));
    for(i=1,n,
      my(row=neg[D][i],s=row[2],h=row[3],u=s^2-3*h,v=2*s^3-9*s*h-27*polcoef(row[1],0),idx=row[5]);
      for(j=1,n,
        my(Q=pos[D][j],exclude=abs(3*u*D*idx),firstNorm=0);
        for(k=1,2,
          my(form=ei_coprime_form(Q,exclude,firstNorm),a=form[1],b=form[2]);
          my(slope=lift(Mod((v+3*idx*b)/2,a)/Mod(3*idx*b,a)));
          my(reads=cubic_form_reading(row,D,a,b),terms=reads[2],qs=apply(z->z[1],terms));
          my(labels=apply(z->(2*z[3])%3,terms),short=0,key=[qs,labels],e=(2*reads[1])%3);
          if(!sc_matches(slope,qs,labels),error("initial slope and local Artin readings ",[D,a,slope]));
          if(!mapisdefined(cache,key,&short),
            while(!sc_matches(short,qs,labels),short++;if(short>slope,error("no short representative")));
            mapput(cache,key,short)
          );
          if(short>slope || !sc_matches(short,qs,labels),error("cached representative ",[D,a,short]));
          if(ei_jacobi(short+w,a)!=e || ei_jacobi(slope+w,a)!=e,error("entire class ",[D,a,e]));
          localTests+=#qs;reps++;mapput(used,short,1);
          for(c=1,#cut,below[c]+=(short<=cut[c]));
          maxShort=max(maxShort,short);maxF=max(maxF,sc_conductor(short));
          if(k==1,
            firstNorm=a;mat[i,j]=e;pairs++;
            if(n==1 && (D==335 || D==671),listput(examples,[D,a,slope,qs,labels,short,sc_conductor(short),e])),
            if(mat[i,j]!=e,error("changed ideal representative"))
          )
        )
      )
    );
    my(K=bnfinit(quadpoly(-D)));
    if(!bnfcertify(K),error("quadratic certification ",D));
    my(r1=sum(j=1,#K.cyc,K.cyc[j]%3==0),r2=sum(j=1,#K.cyc,K.cyc[j]%9==0));
    my(zeroCols=sum(j=1,n,mat[,j]==vector(n)~));
    if(2*n+1!=3^r1 || 2*zeroCols+1!=3^r2 || (n && matrank(Mod(1,3)*mat)!=r1-r2),
      error("Shanks data versus certified class group ",D));
    if(n==1,rankOne++;lifts+=zeroCols)
  ));
  print("D <= ",bound,", certified fields = ",fields,", cubic pairs = ",pairs,", ideal representatives = ",reps);
  print("matched local prime readings = ",localTests,", distinct prime-label patterns = ",#cache);
  print("rank one = ",rankOne,", lifts = ",lifts,", signed total = ",3*lifts-rankOne);
  print("distinct least nonnegative slopes = ",#used,", largest = ",maxShort,", largest primitive conductor among them = ",maxF);
  print("representatives with short slope <= ",cut," = ",below);
  print("examples [D,a,initial slope,primes,exponents,least slope,conductor,total exponent] = ",Vec(examples));
  print("PASS Shanks class comparison")
};

\\ Three homogeneous invariants of the integral generators x*B2+y*B3.
\\ At a finite direction use (x,y)=(1,k). The leading homogeneous coefficient
\\ gives (0,1). Interpolation takes place over the rationals before reduction.
sc_direction_forms(E) = {
  my(B=matid(3),values=matrix(4,3));
  for(k=0,3,
    my(theta=B[,2]+k*B[,3],sq=nfeltmul(E,theta,theta),s=nfelttrace(E,theta));
    my(h=(s^2-nfelttrace(E,sq))/2);
    values[k+1,1]=s^2-3*h;values[k+1,2]=2*s^3-9*s*h+27*nfeltnorm(E,theta);
    values[k+1,3]=matdet(matconcat([B[,1],theta,sq]))
  );
  my(F=vector(3,j,polinterpolate([0,1,2,3],Vec(values[,j]),'y)));
  if(denominator(F)!=1 || poldegree(F[1])>2,error("nonintegral direction form"));
  return(F)
};

sc_zero_directions(F,q,b) = {
  my(one=Mod(1,q),p=one*(F[2]+3*b*F[3]));
  if(!p,error("constant zero slope map"));
  my(roots=polrootsmod(p,q),count=0);
  for(j=1,#roots,if(subst(F[1]*F[3],y,roots[j])!=0,count++));
  if(polcoef(p,3)==0 && (polcoef(F[1],2)*polcoef(F[3],3))%q,count++);
  return(count)
};

sc_fixed_nine(bound) = {
  my(neg=vector(bound,D,List()),pos=vector(bound,D,List()));
  my(npol=nflist("S3",[1,bound],1),rpol=nflist("S3",[1,27*bound],0));
  for(i=1,#npol,my(D=-nfdisc(npol[i]));if(D>4 && isfundamental(-D),listput(neg[D],npol[i])));
  for(i=1,#rpol,
    my(d=nfdisc(rpol[i]),D=0);
    if(d%27==0 && d/27<=bound && isfundamental(-d/27),D=d/27,
      if(d%3==0 && d/3<=bound && (d/3)%3 && isfundamental(-d/3),D=d/3,
        if(d%3 && 3*d<=bound && isfundamental(-3*d),D=3*d)));
    if(D>4 && #neg[D]==1,listput(pos[D],rpol[i]))
  );
  my(matched=0,represented=0,maxq=0,maxD=0,vals=vector(9),lifts=0,examples=List());
  for(D=5,bound,if(#neg[D]==1,
    if(#pos[D]!=1,error("ambiguous real cubic ",D));
    my(E=nfinit(neg[D][1]),F=sc_direction_forms(E),row=cubic_orientation_data(E));
    my(Q=qfbpow(qfbred(trace_lattice(nfinit(pos[D][1]))[3]),2),Qinv=qfbpow(Q,-1));
    my(q=3,b=0,dirs=0,sign=0);
    while(!dirs,
      q=nextprime(q+1);if(kronecker(-D,q)!=1,next);
      b=lift(sqrt(Mod(-D,q)));if((b+D)%2,b+=q);
      my(primeClass=qfbred(Qfb(q,b,(b^2+D)/(4*q))));
      if(primeClass==Qinv,b=-b,if(primeClass!=Q,next));
      represented++;dirs=sc_zero_directions(F,q,b);
      sign=cubic_prime_sign(row,D,b,q);
      if(dirs!=if((2*sign)%3==((q^2-1)/3)%3,3,0),error("fixed slope fiber ",[D,q,b,dirs,sign]))
    );
    my(K=bnfinit(quadpoly(-D)),yes=(q%9==1 || q%9==8));
    if(!bnfcertify(K) || sum(j=1,#K.cyc,K.cyc[j]%3==0)!=1 || yes!=(K.no%9==0),
      error("fixed modulus against certified class group ",[D,q]));
    if(q>maxq,maxq=q;maxD=D);vals[q%9+1]++;lifts+=yes;matched++;
    if(D==335 || D==671,listput(examples,[D,q,b,dirs,q%9,yes]))
  ));
  print("fixed conductor 9, D <= ",bound,", rank-one fields = ",matched,", represented prime tests = ",represented);
  print("order nine = ",lifts,", signed total = ",3*lifts-matched,", largest least matching prime = ",maxq," at D = ",maxD);
  print("least primes by residue 0 through 8 mod 9 = ",vals);
  print("examples [D,prime,middle coefficient,good directions,residue mod 9,lift] = ",Vec(examples));
  print("PASS single fixed character")
};

\\ The norm of the slope-zero equation defines a sextic field. Compute its
\\ absolute discriminant independently, before imposing any expected factors.
sc_sextic_census(bound,localBound=10000) = {
  my(polys=nflist("S3",[1,bound],1),num=0,ram=0,examples=List(),maxCoef=0);
  my(cuts=[10^12,10^15,10^18],counts=matrix(#cuts,2),primes=[5,7,17,19]);
  my(localCounts=matrix(#primes,4),unramTests=0);
  for(j=1,#polys,
    my(E=nfinit(polys[j]),D=-E.disc);
    if(D<=4 || !isfundamental(-D),next);
    my(F=sc_direction_forms(E),raw=F[2]^2+9*D*F[3]^2,P=raw/content(raw));
    my(wanted=-D^3*(81/gcd(D,9))^2);
    if(poldegree(P)!=6 || !polisirreducible(P) || nfdisc(P)!=wanted,
      error("integral sextic field discriminant ",[D,P,wanted]));
    num++;ram+=(D%3==0);maxCoef=max(maxCoef,vecmax(apply(abs,Vec(P))));
    for(k=1,#cuts,if(abs(wanted)<=cuts[k],counts[k,1+(D%3==0)]++));
    if(D<=localBound,
      my(L=nfinit(polredbest(subst(P,y,x))));
      for(k=1,#primes,
        my(q=primes[k]);
        if(D%q==0,localCounts[k,4]++;next);
        my(cubic=vecsort(apply(z->z.f,idealprimedec(E,q))));
        my(sextic=vecsort(apply(z->z.f,idealprimedec(L,q))),i=#cubic);
        my(expect=if(q%9==1 || q%9==8,[[3,3],[2,2,2],[1,1,1,1,1,1]],
                     [[1,1,1,3],[6],[3,3]]));
        if(sextic!=expect[i],error("sextic prime splitting ",[D,q,cubic,sextic]));
        localCounts[k,4-i]++;unramTests++
      )
    );
    if(D==23 || D==335 || D==671,
      my(Q=polredbest(subst(P,y,x)),sub=nfsubfields(Q,2));
      if(#sub!=1 || nfdisc(sub[1][1])!=-D,error("quadratic subfield ",[D,Q]));
      my(H=polcompositum(E.pol,quadpoly(-D))[1],N=polcompositum(H,sc_polynomial(0))[1]);
      if(poldegree(N)!=18 || #nfisincl(Q,N)!=6 || nfisisom(Q,H)!=0,error("sextic closure ",[D,Q]));
      listput(examples,[D,Q,wanted])
    )
  );
  print("fundamental complex cubics with D <= ",bound," = ",num,", three ramified in K = ",ram);
  print("largest primitive sextic coefficient in absolute value = ",maxCoef);
  print("examples [D,reduced sextic,signed absolute field discriminant] = ",Vec(examples));
  for(k=1,#cuts,if(cuts[k]<=729*bound^3,
    print("sextics through absolute field discriminant ",cuts[k],", [3 unramified in K, 3 ramified in K] = ",Vec(counts[k,]))));
  print("independent unramified sextic prime decompositions = ",unramTests,", D <= ",min(bound,localBound));
  print("primes = ",primes,", rows [cubic split, mixed, inert, ramified] = ",localCounts);
  print("PASS sextic twist")
};
