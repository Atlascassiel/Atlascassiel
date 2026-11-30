\\ Two explicit ideals for y^2 = x^(2m) - (k+2)*x^m + 1.
\\ Each certificate uses the maximal quadratic order and all m^2 products.

odd_pair(m,k,a,b) = {
  if(m<3 || m%2==0 || gcd(a,b)!=1 || gcd(a*b,2*k*(k+4))!=1,error("input"));
  if(!issquarefree(k) || !issquarefree(k+4) || gcd(k,k+4)!=1,error("fixed factors"));
  my(A=a^m,B=b^m,F=A^2-(k+2)*A*B+B^2);
  if(F>=0 || (A-B)%k || (A+B)%(k+4),error("sign or ramification"));
  my(factors=factor(-F),d= -1,s=1);
  for(i=1,matsize(factors)[1],
    my(l=factors[i,1],e=factors[i,2]);
    if(!isprime(l),error("uncertified factor"));
    if(e%2,d*=l);s*=l^(e\2)
  );
  if(F!=d*s^2 || d%4!=3 || d%(k*(k+4)),error("fundamental discriminant or conductor"));
  my(D=4*d,N=a*b,I=vector(2),J=vector(2),ram=[k+4,k],sgn=[1,-1]);
  for(i=1,2,
    my(u=lift(Mod(-A-sgn[i]*B,N)/s),v=(u^2-d)/N);
    if(denominator(v)!=1 || (A+sgn[i]*B)^2-F!=ram[i]*A*B,error("norm identity"));
    I[i]=qfbred(Qfb(N,2*u,v));
    my(R=qfbred(Qfb(ram[i],0,-d/ram[i])));
    J[i]=qfbred(I[i]*R);
    if(J[i]^m!=qfbpow(J[i],0),error("m-th power"));
  );
  my(seen=Map());
  for(i=0,m-1,for(j=0,m-1,mapput(seen,Vec(qfbred(J[1]^i*J[2]^j)),1)));
  if(#seen!=m^2,error("dependent ideals ",[m,k,a,b,D,#seen]));
  print("m=",m," k=",k," parameters=",[a,b]," D=",D," field classes=",#seen,
        " m-th powers principal, factor primes certified");
}

curve_checks(m,k) = {
  my(f=x^(2*m)-(k+2)*x^m+1);
  if(!polisirreducible(f),error("branch polynomial reducible ",[m,k]));
  if(abs(poldisc(f))!=m^(2*m)*(k*(k+4))^m,error("branch discriminant"));
  for(i=1,2,
    my(c=if(i==1,1,-1),r=if(i==1,k+4,k));
    if((x^m+c)^2-f!=r*x^m,error("torsion function"))
  );
  if(subst(f,x,1)!= -k || subst(f,x,-1)!=k+4,error("prescribed local signs"));
  print("m=",m," k=",k," irreducible degree ",2*m," discriminant and torsion functions verified");
}

small_field_census(X) = {
  my(ms=[7,9,11,15,21,25,27], counts=vector(#ms),first=vector(#ms),fields=0,certified=0);
  for(n=3,X,
    if(!isfundamental(-n),next);
    fields++;
    my(h=qfbclassno(-n),candidate=select(i->h%ms[i]^2==0,[1..#ms]));
    if(!#candidate,next);
    my(K=bnfinit(quadpoly(-n),1));
    if(K.no!=h || !bnfcertify(K),error("small field certificate ",-n));certified++;
    for(j=1,#candidate,
      my(i=candidate[j]);
      if(#select(t->t%ms[i]==0,K.cyc)>=2,counts[i]++;if(!first[i],first[i]= -n))
    )
  );
  print("Small-field census ",X," fields=",fields," group certificates=",certified);
  print("Target exponents=",ms," fields=",counts," first discriminants=",first)
}

default(parisizemax,"256M");
for(i=1,9,curve_checks([3,5,7,9,11,15,21,25,27][i],105));
small_field_census(400000);
odd_pair(3,105,253,193);
odd_pair(5,105,1409,989);
odd_pair(7,105,1409,989);
odd_pair(9,105,253,193);
odd_pair(3,1,17,13);
odd_pair(5,1,27,23);
odd_pair(7,1,37,33);
odd_pair(9,1,47,43);
odd_pair(11,1,57,53);
odd_pair(15,1,67,63);
odd_pair(21,1,97,93);
odd_pair(25,1,107,103);
odd_pair(27,1,117,113);
quit
