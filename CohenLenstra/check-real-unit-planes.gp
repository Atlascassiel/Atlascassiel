\\ Reproduce the two families with PARI/GP. Run gp -fq check-real-unit-planes.gp.
need(test, message) = if(!test, error(message));

rank3(B) = #select(v -> v%3==0, B.cyc);
cube_at_three(R,z,local_group) = {
  my(coords=lift(nfalgtobasis(R,z^8-1)*Mod(1,9)));
  my(logs=ideallog(R,z,local_group)*Mod(1,3));
  need((coords==[0,0]~)==(logs==0*logs),"two local tests disagree");
  coords==[0,0]~
}

example(k,q,t) = {
  my(b=q*(t-1)/k,g=k*(t^2+t+1)/q,B=g-b);
  need(denominator(b)==1 && denominator(g)==1 && gcd(t,q^2-k^2)==1,"integrality and trace");
  my(R=bnfinit(y^2-B*y+1,1),u=Mod(y,R.pol),a=u+b,d=R.disc,D=quaddisc(-3*d));
  my(K=bnfinit(quadpoly(D,y),1),local_group=idealstar(R,9,2,3));
  need(bnfcertify(R) && bnfcertify(K),"quadratic class-group certificates");
  need(D==-3*d && #idealprimedec(R,3)==1 && idealprimedec(R,3)[1].f==2,"three inert");
  need(nfeltnorm(R,u)==1 && nfeltnorm(R,a)==t^3 && nfelttrace(R,a)==g+b,"norms and trace");
  need(idealadd(R,a,B-u+b)==idealhnf(R,1),"conjugate ideals are coprime");
  my(fac=idealfactor(R,a));
  need(denominator(fac[,2]/3)==1,"virtual unit ideal exponents");
  my(J=idealfactorback(R,fac[,1],fac[,2]/3),v=bnfisprincipal(R,J,0));
  need(idealpow(R,J,3)==idealhnf(R,a) && v!=0*v,"nonprincipal ideal of order three");
  need(cube_at_three(R,u,local_group) && cube_at_three(R,R.fu[1],local_group),"unit at three");
  my(passes=cube_at_three(R,a,local_group),s=rank3(R),r=rank3(K));
  need(passes==(k==3) && s==1 && r==s+passes,"local test and independently certified ranks");
  my(f=x^3-3*x-B,h=x^3-3*t*x-(B+2*b));
  need(polisirreducible(f) && polisirreducible(h) && !nfisisom(f,h),"distinct cubic fields");
  need(poldisc(f)==-27*(B^2-4) && poldisc(h)==poldisc(f),"polynomial discriminants");
  need(nfdisc(f)==D && nfdisc(h)==if(passes,D,9*D),"field discriminants");
  if(passes,
    my(com=polcompositum(f,h));
    need(#com==1 && poldegree(com[1])==9 && nfdisc(com[1])==D^4,"degree-nine reflection-fixed subfield")
  );
  my(rec=[k,q,t,B,d,D,s,r,passes,nfdisc(f),nfdisc(h)]);
  print("Certified [k,q,t,B,d,D,s,r,ideal generator passes,disc(f),disc(h)]: ",rec);
  rec
}

parameter_sieve(k,tlo,thi,qlo,qhi) = {
  my(total=0,used=0,first=0,m=if(k==1,90,8370),fixed=Mod(if(k==1,67,163),m));
  forprime(q=qlo,qhi,if((q-7)%15==0 && (k==1 || (q-7)%31==0),
    my(before=total,root=znprimroot(q)^((q-1)/3));
    for(i=1,2,
      my(res=lift(chinese(fixed,root^i)),step=m*q);
      forstep(t=tlo+(res-tlo)%step,thi,step,
        if(gcd(t,q^2-k^2)!=1,next);
        my(b=q*(t-1)/k,g=k*(t^2+t+1)/q,B=g-b);
        if(B<=2,next);
        need(B%9==0 && B%5==4 && b*g==t^3-1 && gcd(t,g+b)==1,"parameter test");
        need(b%9==if(k==1,3,0),"local translation");
        if(k==3,need([B%31,b%31]==[12,6],"split-prime residue"));
        total++;if(!first,first=[q,t,B])
      )
    );
    if(total>before,used++)
  ));
  need(total>0,"parameter sieve empty");
  print("Congruence sieve [k,tlo,thi,primes used,pairs,first]: ",[k,tlo,thi,used,total,first]);
  [used,total]
}

plane_census(bound) = {
  my(small=Map(),rows=vector(2,i,vector(4)),D,d);
  for(a=1,3*bound,forstep(sign=-1,1,2,
    if(sign==1 && a<=2,next);
    d=quaddisc(a^2-4*sign);
    if(d<=1 || d>3*bound,next);
    if((sign==1 && a<=d) || (sign==-1 && a<d),mapput(small,d,1))
  ));
  for(absD=4,bound,if(isfundamental(-absD),
    D=-absD;d=quaddisc(-3*D);
    my(R=bnfinit(quadpoly(d,y),1),K=bnfinit(quadpoly(D,y),1),u=R.fu[1]);
    need(bnfcertify(R) && bnfcertify(K),"census quadratic class certificate");
    my(s=rank3(R),r=rank3(K),norm=nfeltnorm(R,u),a=abs(nfelttrace(R,u)));
    my(low=if(norm==1,a<=d,a<d));
    need(low==mapisdefined(small,d),"independent Pell trace enumeration");
    my(power=if(d%3,8,2),modulus=if(d%3,9,3));
    my(e=(lift(nfalgtobasis(R,u^power-1)*Mod(1,modulus))==[0,0]~),j=r-e);
    need(r>=s && r<=s+1 && j>=0 && j<=s,"ranks and projection");
    my(mixed=e*(3^j-1)/2,other=3^(2*e)*(3^j-1)*(3^j-3)/48);
    need(mixed+other==(3^r-1)*(3^r-3)/48,"independent imaginary plane count");
    my(add=[1,mixed,other,if(e && r==s,(3^s-1)/2,0)]);
    rows[1]+=add;if(low,rows[2]+=add)
  ));
  need(rows==if(bound==10000,[[3042,7,0,53],[606,3,0,23]],[[30391,207,7,761],[2714,44,4,164]]),"complete field and regulator census");
  need(rows[1][2]+rows[1][3]==if(bound==10000,7,214),"earlier independent plane census");
  print("Census [bound, all fields and small-regulator fields as (fields,unit planes,other planes,false-positive real cubics)]: ",[bound,rows]);
  rows
}

run_checks() = {
  need(Set(vector(5,i,((i-1)^3-3*(i-1))%5))==[0,2,3],"cube trace mod five");
  my(cubes=Set(vector(30,i,i^3%31)));
  need(setsearch(cubes,4) && !setsearch(cubes,10) && (4^2-12*4+1)%31==0 && (2*4-12)%31!=0,"cubes mod 31");
  need(example(1,7,67)==[1,7,67,189,35717,-107151,1,1,0,-107151,-964359],"first example");
  need(example(3,7,163)==[3,7,163,11079,122744237,-368232711,1,2,1,-368232711,-368232711],"second example");
  need(parameter_sieve(1,2,20000,7,20000)[2]==81,"small first family");
  need(parameter_sieve(3,2,20000,7,20000)[2]==1,"small second family");
  forstep(k=1,3,2,need(parameter_sieve(k,10^10,2*10^10,25000,33333)[1]>=4,"growing-prime interval"));
  my(failed=0);
  forstep(h=3,99,6,
    my(R=y^2-3*h*y+3,w=Mod(y,R),u=w^2/3,b=9*h+9);
    need(u+b==u*(1+3*h-w)^3,"dependent short-discriminant specialization");
    failed++
  );
  print("Dependent shortcut verified at ",failed," parameters.");
  plane_census(10000);plane_census(100000);
  for(e=0,1,for(j=0,9,
    my(a=3^j,c=3^e);
    need((c*a-1)*(c*a-3)/48==e*(a-1)/2+c^2*(a-1)*(a-3)/48,"plane partition")
  ));
  print("All family checks passed.")
}

default(parisizemax,450000000);
iferr(run_checks(),err,print("FAILED: ",err);quit(1));
quit(0);
