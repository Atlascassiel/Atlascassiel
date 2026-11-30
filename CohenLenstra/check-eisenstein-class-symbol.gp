\\ Load check-mirror-trace-powers.gp and check-trace-form-classes.gp first.
\\ The cubic Jacobi procedure implements the Williams--Holte Euclidean algorithm
\\ in the convention of Bach and Sandlund, section 3. Return the exponent of w,
\\ or -1 if the numerator and denominator have a common prime.
ei_coordinates(z) = [polcoef(lift(z),0),polcoef(lift(z),1)];

ei_jacobi(U,V) = {
  my(w=Mod(x,x^2+x+1),num=U+0*w,den=V+0*w,answer=0);
  while(den!=1 && den!=-1,
    my(cd=ei_coordinates(den),c=cd[1],d=cd[2]);
    if(c%3==0 || d%3,error("denominator not primary"));
    my(q=apply(round,ei_coordinates(num/den)),rem=num-(q[1]+q[2]*w)*den);
    if(rem==0,return(-1));
    if(norm(rem)>=norm(den),error("nondecreasing Euclidean norm"));
    my(ef=ei_coordinates(rem),m=0,k=0);
    while((ef[1]+ef[2])%3==0,
      rem/=1-w;m++;ef=ei_coordinates(rem)
    );
    while(ef[2]%3,
      rem/=w;k++;ef=ei_coordinates(rem);
      if(k>2,error("primary normalization"))
    );
    answer=(answer-m*(c^2-1)/3+k*(c^2-c*d-1)/3)%3;
    num=den;den=rem
  );
  return(answer)
};

\\ Independent reference definition. Factor the rational denominator and apply
\\ the finite-field Euler criterion separately at every Eisenstein prime above q.
ei_factored(U,n) = {
  my(w=Mod(x,x^2+x+1),f=factor(n),ef=ei_coordinates(U+0*w),total=0);
  for(j=1,matsize(f)[1],
    my(q=f[j,1],power=f[j,2],roots,degree);
    if(q==3,error("denominator at three"));
    if(q%3==1,roots=polrootsmod(x^2+x+1,q);degree=1,
      roots=[Mod(Mod(1,q)*x,Mod(1,q)*(x^2+x+1))];degree=2);
    for(k=1,#roots,
      my(z=roots[k],v=ef[1]+ef[2]*z);
      if(v==0,return(-1));
      v=v^((q^degree-1)/3);
      if(v==1,next);
      if(v==z,total+=power,if(v==z^2,total+=2*power,error("Euler criterion")))
    )
  );
  return(total%3)
};

ei_local_checks(limit=90) = {
  my(w=Mod(x,x^2+x+1),counts=vector(4));
  for(n=1,limit,if(n%3,
    for(e=-5,5,for(f=-5,5,
      my(u=e+f*w,v=ei_jacobi(u,n));
      if(v!=ei_factored(u,n),error("symbol comparison ",[e,f,n,v]));
      counts[v+2]++
    ))
  ));
  print("independent Euclidean/Euler comparisons [common divisor,1,w,w^2] = ",counts)
};

\\ For every rational denominator sum the three roots of unity by exponents.
\\ The complete sum over slopes is an integer, equal to a product of local sums.
ei_slope_checks(limit=900) = {
  my(w=Mod(x,x^2+x+1),trials=0,denominators=0);
  for(n=1,limit,if(n%3,
    my(counts=vector(3),fac=factor(n),expect=1,good=1);
    for(t=0,n-1,if(gcd(t^2-t+1,n)==1,
      my(v=ei_jacobi(t+w,n));counts[v+1]++;trials++));
    for(k=1,matsize(fac)[1],
      my(q=fac[k,1],e=fac[k,2],allowed=q-1-kronecker(-3,q),lifts=q^(e-1));
      good*=lifts*allowed;expect*=lifts*if(e%3,-1,allowed)
    );
    if(vecsum(counts)!=good || counts[2]!=counts[3] || counts[1]-counts[2]!=expect,
      error("complete slope sum ",[n,counts,good,expect]));
    denominators++
  ));
  print("complete slope distributions: denominators = ",denominators,", admissible slopes = ",trials)
};

\\ Enumerate the q+1 generator directions in each split or inert cubic algebra.
\\ The root order and b=1 orient the discriminant square root. For the two
\\ nontrivial rotations reverse the root order to realize the other sign.
ei_generator_fibers(limit=47) = {
  my(w=Mod(x,x^2+x+1),tests=0,triples=0);
  forprime(q=5,limit,
    for(kind=0,2,
      my(u0=if(kind,ffgen(ffinit(q,3),'z),Mod(1,q)),one=u0^0);
      my(X0,Y0,Z0,X1,Y1,Z1);
      if(!kind,
        X0=one;Y0=0*one;Z0=0*one;X1=0*one;Y1=one;Z1=0*one,
        X0=u0;Y0=u0^q;Z0=u0^(q^2);
        if(kind==2,my(tmp=Y0);Y0=Z0;Z0=tmp);
        X1=X0^2;Y1=Y0^2;Z1=Z0^2
      );
      my(hist=vector(q),target=(2*kind)%3);
      for(k=0,q,
        my(a=if(k==q,0,1),b=if(k==q,1,k));
        my(X=a*X0+b*X1,Y=a*Y0+b*Y1,Z=a*Z0+b*Z1);
        my(s=X+Y+Z,t=X*Y+X*Z+Y*Z,h=X*Y*Z,idx=(Y-X)*(Z-X)*(Z-Y));
        my(u=s^2-3*t,v=2*s^3-9*s*t+27*h);
        if(u==0 || idx==0,next);
        my(slope=(v+3*idx)/(6*idx),j=0);
        while(j<q && slope!=j*one,j++);
        if(j==q,error("slope outside the prime field"));
        hist[j+1]++;triples++
      );
      for(j=0,q-1,
        my(exponent=ei_jacobi(j+w,q));
        if(hist[j+1]!=if(exponent==target,3,0),
          error("generator fibers ",[q,kind,j,exponent,hist[j+1]]))
      );
      tests++
    )
  );
  print("projective generator fibers: oriented local algebras = ",tests,", valid directions = ",triples)
};

\\ Find a properly equivalent primitive form with norm prime to M. A second
\\ call can require a different norm, which checks representative independence.
ei_coprime_form(Q,M,avoid=0,q=1,residue=-1) = {
  my(v=Vec(Q),A=v[1],B=v[2],C=v[3],disc=B^2-4*A*C);
  if(q!=1 && (q<=3 || gcd(M,q)!=1 || kronecker(disc,q)!=1),error("invalid fixed prime"));
  if(A!=avoid && gcd(A,M)==1 && (q==1 || valuation(A,q)==1) && (residue<0 || B%q==residue),return(v));
  if(q!=1 && A%q==0 && residue==B%q,
    my(tmp=A);A=C;C=tmp;B=-B
  );
  my(y=if(C%2==0 && (A+B+C)%2==0,2,1),t=0,base=0);
  if(q!=1,
    while(base<q && ((A*base^2+B*base*y+C*y^2)%q || (residue>=0 && (2*A*base+(B+residue)*y)%q)),base++);
    if(base==q,error("missing isotropic direction"))
  );
  while(1,
    my(x0=base+q*if(t%2,(t+1)/2,-t/2));t++;
    if(gcd(x0,y)!=1,next);
    my(a=A*x0^2+B*x0*y+C*y^2);
    if(a==avoid || gcd(a,M)!=1 || (q!=1 && valuation(a,q)!=1),next);
    my(x1=if(y==1,-1,(x0-1)/2),y1=if(y==1,0,1));
    if(x0*y1-x1*y!=1,error("basis orientation"));
    my(b=2*A*x0*x1+B*(x0*y1+x1*y)+2*C*y*y1);
    b=(b+a)%(2*a)-a;
    my(c=(b^2-disc)/(4*a));
    if(denominator(c)!=1 || qfbred(Qfb(a,b,c))!=Q || (residue>=0 && b%q!=residue),error("proper equivalence"));
    return([a,b,c])
  )
};

ei_class_census(bound) = {
  my(w=Mod(x,x^2+x+1),fund=vector(bound,D,isfundamental(-D)));
  my(rows=vector(bound,i,List()),cols=vector(bound,i,List()));
  my(neg=nflist("S3",[1,bound],1),pos=nflist("S3",[1,27*bound],0));
  for(i=1,#neg,
    my(D=-nfdisc(neg[i]));
    if(D>4 && fund[D],listput(rows[D],cubic_orientation_data(nfinit(neg[i]))))
  );
  for(i=1,#pos,
    my(d=nfdisc(pos[i]),D=0);
    if(d%27==0 && d/27<=bound && fund[d/27],D=d/27,
      if(d%3==0 && d/3<=bound && (d/3)%3 && fund[d/3],D=d/3,
        if(d%3 && 3*d<=bound && fund[3*d],D=3*d)));
    if(D>4,my(T=trace_lattice(nfinit(pos[i])));listput(cols[D],qfbpow(qfbred(T[3]),2)))
  );
  my(fields=0,pairs=0,rankOne=0,lifts=0,byExp=vector(3),changed=0,even=0);
  my(primary=0,maxDen=0,examples=List());
  for(D=5,bound,if(fund[D],
    fields++;my(n=#rows[D],M=matrix(n,n),zeros=0);
    if(n!=#cols[D],error("mirror line count ",D));
    for(i=1,n,
      my(row=rows[D][i],s=row[2],t=row[3],h=-polcoef(row[1],0),idx=row[5]);
      my(u=s^2-3*t,v=2*s^3-9*s*t+27*h,exclude=abs(3*u*idx*D));
      if(!u || v^2-27*D*idx^2!=4*u^3,error("cubic discriminant ",D));
      for(j=1,n,
        my(Q=cols[D][j],least=Vec(Q),f=ei_coprime_form(Q,exclude),g=ei_coprime_form(Q,exclude,f[1]));
        my(reading=cubic_form_reading(row,D,least[1],least[2])[1],symbol=-1);
        for(k=1,2,
          my(z=if(k==1,f,g),a=z[1],b=z[2],c=z[3]);
          my(U=(v+3*idx*b)/2+3*idx*b*w);
          if(denominator(ei_coordinates(U))!=1 || norm(U)!=u^3+27*idx^2*a*c,error("numerator norm ",[D,z]));
          my(value=ei_jacobi(U,a));
          if(value!=ei_factored(U,a) || value!=(2*reading)%3,
            error("oriented class symbol ",[D,row,least,z,U,value,reading]));
          my(ef=ei_coordinates(U),slope=lift(Mod(ef[1],a)/Mod(ef[2],a)));
          if(ei_jacobi(slope+w,a)!=value || gcd(slope^2-slope+1,a)!=1,
            error("normalized slope ",[D,a,slope,value]));
          if(k==1,
            symbol=value;changed+=(a!=least[1]);even+=(a%2==0);
            primary+=(v%3!=0);maxDen=max(maxDen,a);
            if(n==1 && (D==335 || D==671 || D==199 || D==23),
              listput(examples,[D,row[1],least,z,ei_coordinates(U),slope,value]))
          )
        );
        M[i,j]=symbol;byExp[symbol+1]++;pairs++
      )
    );
    for(j=1,n,if(M[,j]==vector(n)~,zeros++));
    if(n==1,rankOne++;lifts+=zeros);
    my(K=bnfinit(quadpoly(-D)));
    if(!bnfcertify(K),error("class group certification ",D));
    my(r1=sum(k=1,#K.cyc,K.cyc[k]%3==0),r2=sum(k=1,#K.cyc,K.cyc[k]%9==0));
    if(2*n+1!=3^r1 || 2*zeros+1!=3^r2 || (n && matrank(Mod(1,3)*M)!=r1-r2),
      error("matrix against certified class group ",D))
  ));
  print("D <= ",bound,", certified quadratic fields = ",fields,", cubic pairs = ",pairs);
  print("class symbols [1,w,w^2] = ",byExp,", two representatives per entry");
  print("rank one = ",rankOne,", order nine = ",lifts,", twice the real-part sum = ",3*lifts-rankOne);
  print("first denominators changed from least norm = ",changed,", even = ",even,", largest = ",maxDen);
  print("first numerators already primary = ",primary);
  print("examples [D, cubic, least form, coprime form, Eisenstein coefficients, slope, exponent] = ",Vec(examples));
  print("PASS Eisenstein class symbol")
};

\\ Get an integral cubic generator with unit resolvent and index at this prime.
ei_fixed_generator(E,q) = {
  my(B=matid(3));
  for(k=0,q,
    my(theta=if(k==q,B[,3],B[,2]+k*B[,3]),square=nfeltmul(E,theta,theta));
    my(s=nfelttrace(E,theta),t=(s^2-nfelttrace(E,square))/2,u=s^2-3*t);
    my(idx=matdet(matconcat([B[,1],theta,square])));
    if((u*idx)%q,
      my(v=2*s^3-9*s*t+27*nfeltnorm(E,theta));
      if(v^2+27*E.disc*idx^2!=4*u^3,error("new generator discriminant"));
      return([u,v,idx,k])
    )
  );
  error("good generator does not exist at ",q)
};

ei_fixed_prime_census(bound,primes) = {
  my(fund=vector(bound,D,isfundamental(-D)),neg=vector(bound,D,List()),pos=vector(bound,D,List()));
  my(npol=nflist("S3",[1,bound],1),rpol=nflist("S3",[1,27*bound],0));
  for(i=1,#npol,my(D=-nfdisc(npol[i]));if(D>4 && fund[D],listput(neg[D],npol[i])));
  for(i=1,#rpol,
    my(d=nfdisc(rpol[i]),D=0);
    if(d%27==0 && d/27<=bound && fund[d/27],D=d/27,
      if(d%3==0 && d/3<=bound && (d/3)%3 && fund[d/3],D=d/3,
        if(d%3 && 3*d<=bound && fund[3*d],D=3*d)));
    if(D>4 && #neg[D]==1,listput(pos[D],rpol[i]))
  );
  my(w=Mod(x,x^2+x+1),stats=matrix(#primes,5),eligible=0,rankOne=0,lifts=0,maxDen=0);
  my(tables=vector(#primes,j,matrix(3,3)));
  for(D=5,bound,if(#neg[D]==1,
    if(#pos[D]!=1,error("rank-one mirror count"));
    my(E=nfinit(neg[D][1]),Q=qfbpow(qfbred(trace_lattice(nfinit(pos[D][1]))[3]),2),K=bnfinit(quadpoly(-D)));
    if(!bnfcertify(K),error("class group certification"));
    my(lifted=(K.no%9==0),weight=3*lifted-1);
    rankOne++;lifts+=lifted;
    for(j=1,#primes,
      my(q=primes[j],leg=kronecker(-D,q));
      if(!leg,stats[j,5]+=weight);
      stats[j,4]+=leg*weight;
      if(leg!=1,next);
      my(data=ei_fixed_generator(E,q),u=data[1],v=data[2],i=data[3]);
      my(f=ei_coprime_form(Q,abs(3*D*u*i),0,q),a=f[1],b=f[2],m=a/q);
      my(slope=lift(Mod((v+3*i*b)/2,a)/Mod(3*i*b,a)),atq=ei_jacobi(slope+w,q),other=ei_jacobi(slope+w,m));
      if(atq<0 || other<0 || (atq+other)%3!=ei_factored(slope+w,a),error("factorized slope"));
      if(((atq+other)%3==0)!=lifted,error("fixed prime against certified order nine"));
      my(conj=ei_coprime_form(Q,abs(3*D*u*i),0,q,(-b)%q),a2=conj[1],b2=conj[2]);
      my(s2=lift(Mod((v+3*i*b2)/2,a2)/Mod(3*i*b2,a2)),u2=ei_jacobi(s2+w,q),v2=ei_jacobi(s2+w,a2/q));
      if(u2!=(-atq)%3 || v2<0 || (u2+v2-atq-other)%3,error("other prime above q"));
      for(k=1,2,
        my(aa=if(k==1,a,a2),bb=if(k==1,b,b2),ss=if(k==1,atq,u2),vv=if(k==1,other,v2));
        my(inverse=lift(Mod((v-3*i*bb)/2,aa)/Mod(-3*i*bb,aa)));
        if(ei_jacobi(inverse+w,q)!=(-ss)%3 || ei_jacobi(inverse+w,aa/q)!=(-vv)%3,error("inverse class"));
        tables[j][ss+1,vv+1]++;tables[j][(-ss)%3+1,(-vv)%3+1]++
      );
      eligible++;stats[j,1]++;stats[j,2]+=weight;stats[j,3]+=data[4]!=0;maxDen=max(maxDen,a)
    )
  ));
  my(S=3*lifts-rankOne);
  for(j=1,#primes,if(2*stats[j,2]-S!=stats[j,4]-stats[j,5],error("split-test transfer")));
  print("fixed-prime D <= ",bound,", rank one = ",rankOne,", signed total = ",S,", prime-field pairs = ",eligible);
  print("fixed primes = ",primes,", largest constructed norm = ",maxDen);
  print("rows [split fields, signed total, changed generator, weighted Legendre sum, ramified signed total] = ",stats);
  for(j=1,#primes,
    my(T=tables[j],hits=sum(i=0,2,T[i+1,(-i)%3+1]),total=vecsum(concat(Vec(T))));
    if(total!=4*stats[j,1] || 3*hits-total!=4*stats[j,2],error("marked joint table"))
  );
  print("joint tables at the first and last fixed primes (four orientations per field) = ",[tables[1],tables[#primes]]);
  print("PASS fixed-prime transfer")
};

\\ Independent multi-prime construction. First divide the class by the specified
\\ prime ideals. Represent the remaining class at a coprime norm, then combine
\\ the middle coefficients by CRT to reconstruct a single primitive ideal.
ei_tuple_census(bound,primes) = {
  my(k=#primes,w=Mod(x,x^2+x+1),P=vecprod(primes),neg=vector(bound,i,List()));
  if(k<1 || #Set(primes)!=k || !prod(j=1,k,isprime(primes[j]) && primes[j]>3),error("distinct test primes required"));
  my(pol=nflist("S3",[1,bound],1));
  for(i=1,#pol,my(D=-nfdisc(pol[i]));if(D>4 && isfundamental(-D),listput(neg[D],pol[i])));
  my(rankOne=0,eligible=0,lifts=0,hist=vector(3^(k+1)),maxNorm=0);
  for(D=5,bound,if(#neg[D]==1,
    rankOne++;if(!prod(j=1,k,kronecker(-D,primes[j])==1),next);
    my(E=nfinit(neg[D][1]),original=cubic_orientation_data(E),basis=matid(3));
    my(choices=vector(k,j,ei_fixed_generator(E,primes[j])[4]));
    if(sum(j=1,k,choices[j]==primes[j]),error("missing finite good generator direction"));
    my(h=lift(chinese(vector(k,j,Mod(choices[j],primes[j])))),theta=basis[,2]+h*basis[,3]);
    my(s=nfelttrace(E,theta),sq=nfeltmul(E,theta,theta),p=(s^2-nfelttrace(E,sq))/2);
    my(u=s^2-3*p,v=2*s^3-9*s*p+27*nfeltnorm(E,theta),idx=matdet(matconcat([basis[,1],theta,sq])));
    if(gcd(P,u*idx)!=1 || v^2-27*D*idx^2!=4*u^3,error("simultaneous generator"));
    my(K=bnfinit(quadpoly(-D)),classdata=quadclassunit(-D));
    if(!bnfcertify(K) || K.no!=classdata.no,error("quadratic group"));
    my(unit=Qfb(1,D%2,(D+D%2)/4),Q=unit);
    for(j=1,#classdata.cyc,if(classdata.cyc[j]%3==0,Q=qfbpow(classdata.gen[j],classdata.cyc[j]/3)));
    if(Q==unit || qfbpow(Q,3)!=unit,error("wrong cubic line"));
    my(target=cubic_form_reading(original,D,Vec(Q)[1],Vec(Q)[2])[1]);
    if((target==0)!=(K.no%9==0),error("order nine comparison"));
    eligible++;lifts+=(target==0);
    my(mark=vector(k,j,Vec(qfbprimeform(-D,primes[j]))),exclude=abs(3*D*u*idx)*P);
    for(mask=0,2^k-1,
      my(remClass=Q,bs=vector(k));
      for(j=1,k,
        bs[j]=if(bittest(mask,j-1),-mark[j][2],mark[j][2]);
        remClass=qfbcomp(remClass,Qfb(primes[j],-bs[j],mark[j][3]))
      );
      my(rem=ei_coprime_form(qfbred(remClass),exclude),m=rem[1],a=P*m);
      my(roots=vector(k,j,Mod((bs[j]-D%2)/2,primes[j])));
      my(b=D%2+2*lift(chinese(concat(roots,[Mod((rem[2]-D%2)/2,m)]))));
      my(c=(b^2+D)/(4*a));
      if(denominator(c)!=1 || qfbred(Qfb(a,b,c))!=Q,error("joint ideal reconstruction"));
      maxNorm=max(maxNorm,a);
      for(orient=0,1,
        my(B=if(orient,-b,b),tau=lift(Mod((v+3*idx*B)/2,a)/Mod(3*idx*B,a)));
        my(z=vector(k+1,j,ei_jacobi(tau+w,if(j<=k,primes[j],m))));
        for(j=1,k,if(z[j]!=(2*cubic_prime_sign(original,D,B,primes[j]))%3,error("wrong local rotation")));
        if(vecmin(z)<0 || vecsum(z)%3!=(if(orient,-2,2)*target)%3 || vecsum(z)%3!=ei_factored(tau+w,a),
          error("joint cofactor ",[D,primes,z,orient,target]));
        hist[1+sum(j=1,k+1,z[j]*3^(j-1))]++
      )
    )
  ));
  my(N=2^(k+1)*eligible,hits=0,maxDev=vector(k+1));
  for(i=0,#hist-1,
    my(sumDigits=sum(j=0,k,(i\3^j)%3));
    if(sumDigits%3==0,hits+=hist[i+1])
  );
  if(vecsum(hist)!=N || hits!=2^(k+1)*lifts,error("total or zero cells"));
  for(drop=0,k,
    my(margin=vector(3^k));
    for(i=0,#hist-1,
      my(project=(i%3^drop)+(i\3^(drop+1))*3^drop);margin[project+1]+=hist[i+1]
    );
    maxDev[drop+1]=vecmax(apply(t->abs(3^k*t-N),margin))
  );
  print("fixed tuple ",primes,", D <= ",bound,", rank one = ",rankOne,", all split = ",eligible,", order nine among them = ",lifts);
  print("oriented tuples = ",N,", zero-sum tuples = ",hits,", largest reconstructed norm = ",maxNorm);
  print("maximum absolute value of 3^k times a marginal cell minus the oriented total, by omitted coordinate = ",maxDev);
  print("PASS fixed tuple")
};
