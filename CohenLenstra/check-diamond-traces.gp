\\ A Frobenius eigenvalue modulo an auxiliary prime selects ordinary traces.
\\ Load the independent quadratic class-number and reduced-form routines.
read("check-frobenius-orbits.gp");

cdt_parameters(q,p,e,l) = {
  if(!isprime(q) || !isprime(p) || !isprime(l) || q<5 || p<5 || q==l || e<1,error("invalid primes or exponent"));
  if(valuation(l-1,p)!=1,error("need exactly one factor p in l-1"));
  my(k=p^e,lambda=znprimroot(l)^((l-1)/p),det=Mod(q,l)^k);
  if(det!=1 && det!=-1,error("extension must make the cusps rational"));
  my(s=lift(lambda+det/lambda));
  if(!s || lambda^2==det,error("trace zero or repeated eigenvalue"));
  return([k,lift(lambda),s])
};

cdt_direct(q,p,e,l,{oddTrace=0}) = {
  my(param=cdt_parameters(q,p,e,l),k=param[1],s=param[3],Q=q^k);
  my(seen=Map(),mass=0,orders=0,cyclic=0);
  for(t=1,sqrtint(4*Q),if(t%q && (!oddTrace || t%2) && (t%l==s || t%l==l-s),
    my(D=-quaddisc(t^2-4*Q),f=sqrtint((4*Q-t^2)/D));
    if(D<=4 || mapisdefined(seen,D) || kronecker(-D,l)!=1 || D*f^2!=4*Q-t^2,error("discriminant"));
    mapput(seen,D,1);
    my(C=qfbprimeform(-D,q),unit=qfbpow(C,0),h=qfbclassno(-D));
    if(qfbpow(C,k)!=unit || qfbpow(C,k/p)==unit,error("ideal class order"));
    if(valuation(h,p)==e,cyclic++);
    foreach(divisors(f),a,my(hf=cfo_class_number(D,a,h));
      if(hf!=qfbclassno(-D*a^2),error("order class number"));
      mass+=hf;orders++)
  ));
  if(mass%k || (mass%(p*k) && !cyclic),error("Sylow extraction"));
  return([mass,#seen,orders,cyclic])
};

cdt_find(q,p,e,l,limit,{oddTrace=0}) = {
  my(params=cdt_parameters(q,p,e,l),k=params[1],s=params[3],Q=q^k);
  for(D=5,limit,if(isfundamental(-D) && kronecker(-D,q)==1 && kronecker(-D,l)==1,
    my(C=qfbprimeform(-D,q),unit=qfbpow(C,0));
    if(qfbpow(C,k)!=unit || qfbpow(C,k/p)==unit,next);
    my(h=qfbclassno(-D));if(valuation(h,p)!=e,next);
    my(sol=qfbsolve(unit,Q));if(!#sol,error("missing primitive norm"));
    my(t=abs(2*sol[1]+component(unit,2)*sol[2]),f=abs(sol[2]));
    if(t^2+D*f^2!=4*Q || t%q==0,error("bad norm representation"));
    if((t%l!=s && t%l!=l-s) || (oddTrace && t%2==0),next);
    my(G=quadclassunit(-D));
    if(G.no!=h || cfo_reduced_count(D)!=h || sum(i=1,#G.cyc,G.cyc[i]%p==0)!=1,error("class group"));
    return([D,h,Vec(G.cyc),t%l])
  ));
  error("search bound exhausted")
};

\\ Rebuild the Hecke characteristic polynomial independently from trace forms.
cdt_trace_polynomial(NK,q,dim,c,z0) = {
  my(F=mftraceform(NK,1),powers=vector(dim+1),elem=vector(dim+1));
  powers[1]=dim;elem[1]=1;
  for(i=1,dim,
    my(a=mfcoef(F,q^i));if(type(a)=="t_POLMOD",a=subst(lift(a),t,z0));
    powers[i+1]=a-sum(j=1,i\2,(-1)^j*binomial(i-j,j)*c^j*powers[i-2*j+1]);
    elem[i+1]=sum(j=1,i,(-1)^(j-1)*elem[i-j+1]*powers[j+1])/i
  );
  return(sum(i=0,dim,(-1)^i*elem[i+1]*x^(dim-i)))
};

\\ Cache integral Frobenius polynomials by diamond character and their action.
\\ The total characteristic polynomial gives a finite period bound modulo p.
cdt_data(q,p,l,{traceForms=0},{twoLevel=1}) = {
  my(params=cdt_parameters(q,p,1,l),lambda=params[2],b=(l-1)/2);
  my(z=Mod(t,polcyclo(b,t)),G=znstar(l,1),blocks=List(),full=(x-1)*(x-q));
  if(!setsearch([1,2,4],twoLevel),error("expected a two-part level of 1, 2 or 4"));
  for(m=1,l-1,
    my(chi=znconreychar(G,m));if(chareval(G,chi,-1)!=0,next);
    my(label=if(twoLevel==1,Mod(m,l),chinese(Mod(m,l),Mod(1,twoLevel))));
    my(NK=[l*twoLevel,2,label],S=mfinit(NK,1),dim=mfdim(S));if(!dim,next);
    my(ord=charorder(G,chi),c=q*z^(b*chareval(G,chi,q)));
    my(T=if(traceForms,cdt_trace_polynomial(NK,q,dim,c,z^(b/ord)),charpoly(mfheckemat(S,q))));
    my(P=0,deck=(-b*chareval(G,chi,lambda))%b);
    for(i=0,dim,
      my(coef=polcoef(T,i));
      if(!traceForms && type(coef)=="t_POLMOD",coef=subst(lift(coef),t,z^(b/ord)));
      P+=coef*(x^2+c)^i*x^(dim-i)
    );
    full*=P;listput(blocks,[deck,lift(P,t)])
  );
  full=lift(full,t);
  for(i=0,poldegree(full),if(poldegree(polcoef(full,i),t)>0,error("nonrational full Frobenius polynomial")));
  full=subst(full,t,0);
  for(i=0,poldegree(full),if(type(polcoef(full,i))!="t_INT",error("nonintegral full Frobenius polynomial")));
  my(factors=factormod(full,p),period=1,maxmult=0);
  for(i=1,matsize(factors)[1],period=lcm(period,poldegree(factors[i,1]));maxmult=max(maxmult,factors[i,2]));
  my(s=0);while(p^s<maxmult,s++);
  return([q,p,l,Vec(blocks),period,s,full])
};

cdt_fixed(data,k) = {
  my(q=data[1],b=(data[3]-1)/2,z=Mod(t,polcyclo(b,t)),total=q^k+1);
  foreach(data[4],block,total-=z^block[1]*polsym(subst(block[2],t,z),k)[k+1]);
  total=lift(total);
  if(poldegree(total,t)>0,error("nonrational twisted fixed-point count"));
  return(polcoef(total,0,t))
};

cdt_modular(q,p,e,l) = {
  my(b=(l-1)/2,fixed=cdt_fixed(cdt_data(q,p,l),p^e));
  if(type(fixed)!="t_INT" || fixed%b,error("deck fiber size"));
  return(fixed/b)
};

\\ Compute only the first potentially nonzero p-adic digit of the class mass.
cdt_digit(data,e) = {
  my(q=data[1],p=data[2],l=data[3],blocks=data[4],b=(l-1)/2,k=p^e,M=p^(e+2));
  my(z=Mod(Mod(1,M)*t,Mod(1,M)*polcyclo(b,t)),total=0);
  foreach(blocks,block,
    my(P=Mod(1,M)*subst(block[2],t,z),d=poldegree(P),sums=polsym(P,d-1));
    my(rem=lift(Mod(x,P)^k));
    total+=z^block[1]*sum(i=0,d-1,polcoef(rem,i)*sums[i+1])
  );
  my(fixed=lift(Mod(q,M)^k+1-total));
  if(poldegree(fixed)>0,error("nonrational modular residue"));
  fixed=lift(polcoef(fixed,0));
  if(fixed%(p*k),error("wrong p-divisibility in twisted point count"));
  return(lift(Mod(fixed/(p*k),p)/Mod(b/p,p)))
};

\\ An ordinary integer recurrence for all twisted fixed-point counts at this base.
\\ Output polynomial coefficients in increasing powers, then counts at n=0,...,d-1.
cdt_linear(data) = {
  my(q=data[1],b=(data[3]-1)/2,z=Mod(t,polcyclo(b,t)),d=poldegree(data[7]));
  my(counts=vector(d,i,1+q^(i-1)));
  foreach(data[4],block,
    my(P=subst(block[2],t,z),sums=polsym(P,d-1));
    for(i=1,d,counts[i]-=z^block[1]*sums[i])
  );
  for(i=1,d,
    my(a=lift(counts[i]));if(poldegree(a,t)>0,error("nonrational initial count"));
    counts[i]=polcoef(a,0,t);
    if(type(counts[i])!="t_INT",error("nonintegral initial count"))
  );
  return([Vecrev(data[7]),counts])
};

\\ Use the permutation of the three nonzero 2-torsion points to select odd trace.
\\ Its irreducible-cubic indicator is 1 - number of fixed points + 2*[identity].
cdt_odd_digits(q,p,l) = {
  my(ds=vector(3,j,cdt_data(q,p,l,0,2^(j-1))));
  my(tau=lcm(vector(3,j,ds[j][5])),s=vecmax(vector(3,j,ds[j][6])));
  my(digits=vector(max(1,2*s)+tau-1,e,
    lift(Mod(cdt_digit(ds[1],e)-cdt_digit(ds[2],e),p)+Mod(cdt_digit(ds[3],e),p)/3)));
  return([tau,s,digits])
};

\\ Coefficients at finite precision are sufficient for all the required digits.
cdt_linear_mod(data,M) = {
  my(q=data[1],b=(data[3]-1)/2,d=poldegree(data[7]));
  my(z=Mod(Mod(1,M)*t,Mod(1,M)*polcyclo(b,t)),counts=vector(d,i,1+Mod(q,M)^(i-1)));
  foreach(data[4],block,
    my(P=Mod(1,M)*subst(block[2],t,z),powers=polsym(P,d-1),weight=z^block[1]);
    for(i=1,d,counts[i]-=weight*powers[i])
  );
  for(i=1,d,my(a=lift(counts[i]));if(poldegree(a,t)>0,error("nonrational bounded count"));
    counts[i]=lift(polcoef(a,0,t)));
  return([lift(Vecrev(data[7])*Mod(1,M)),counts])
};

cdt_odd_linear(q,p,l) = {
  my(ds=vector(3,j,cdt_data(q,p,l,0,2^(j-1))));
  my(tau=lcm(vector(3,j,ds[j][5])),s=vecmax(vector(3,j,ds[j][6])));
  my(last=max(1,2*s)+2*tau-1,M=p^(last+2));
  return([[q,p,l],tau,s,last,vector(3,j,cdt_linear_mod(ds[j],M))])
};

cdt_odd_exact(q,p,e,l) = {
  my(b=(l-1)/2,k=p^e,counts=vector(3,j,cdt_fixed(cdt_data(q,p,l,0,2^(j-1)),k)));
  my(mass=(3*counts[1]-3*counts[2]+counts[3])/(3*b));
  if(type(mass)!="t_INT" || mass%k,error("odd trace mass divisibility"));
  return(mass)
};
