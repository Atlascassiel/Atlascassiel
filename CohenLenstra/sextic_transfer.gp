\\ Run in the CohenLenstra directory with gp -q sextic_transfer.gp.
read("check-trace-form-classes.gp");
read("sextic_full_groups.gp");
default(factor_proven,1);

transfer_rotation(q,m,n,l,k) = {
  my(B=m^2+m*n+n^2, b=m*n*l, u=-k*l, h=2*k*B-b);
  my(P=x^3-3*u*x-h, t=Mod(Mod(1,q)*x,Mod(1,q)*P), fr=t^q);
  if(Mod(poldisc(P)-(9*b)^2,q)!=0 || (3*b)%q==0,error("singular specialization"));
  my(roots=#polrootsmod(P,q));
  if(fr==t,if(roots!=3,error("split Frobenius"));return(0));
  if(roots!=0,error("cyclic Frobenius"));
  my(w=lift(t^2*fr), tr=3*polcoef(w,0)+6*u*polcoef(w,2));
  if(2*tr==Mod(-3*h-9*b,q),return(1));
  if(2*tr==Mod(-3*h+9*b,q),return(-1));
  error("signed Frobenius trace");
};

transfer_table(n,q) = {
  my(m=3*n+10,C=m+n,B=m^2+m*n+n^2,rr=lift(polrootsmod(x^2-C*x+B,q)));
  if(#rr!=2,error("auxiliary quadratic does not split"));
  vector(2,j,[rr[j],transfer_rotation(q,m,n,rr[j],n),transfer_rotation(q,m,n,rr[j],m)])
};

\\ The class-number routine only proposes an exponent. The verifier establishes
\\ the lower bound using exact form powers and 27 distinct reduced forms.
transfer_subgroup(D,R) = {
  my(h=quadclassunit(D).no, e=valuation(h,3), w=h/3^e);
  my(one=qfbpow(R,0), P=qfbpow(qfbprimeform(D,2),w), Q=qfbpow(qfbprimeform(D,5),w));
  if(e<1 || P^(3^e)!=one || Q^(3^e)!=one || R^3!=one,error("3-power order"));
  my(seen=Map());
  for(i=0,2,for(j=0,2,for(k=0,2,mapput(seen,Vec(qfbred(R^i*P^j*Q^k)),1))));
  if(#seen!=27,error("independent subgroup certificate"));
  [e,w,#seen]
};

transfer_check(n,s,v,d) = {
  my(m=3*n+10,C=m+n,B=m^2+m*n+n^2,a=s^2+C*s*v+B*v^2);
  my(b=s^3+2*C*s^2*v+2*B*s*v^2+C*B*v^3,D=-3*d,R=Qfb(3*a,3*b,a^2));
  if(!isfundamental(D) || 4*a^3-3*b^2!=d || a%4!=2 || R^3!=R^0 || qfbred(R)==R^0,
    error("discriminant or exact order of R"));
  my(F=vector(2,j,
    my(k=if(j==1,n,m),u=s*k*v,h=s^3+if(j==1,n^3-m^3,m^3-n^3)*v^3);
    my(P=x^3-3*u*x-h);
    if(nfdisc([P,[3]])!=D || #polrootsmod(P,2)!=0 ||
       #polrootsmod(P,5)!=if(j==1,0,3),error("field discriminant or marked primes"));
    [P,0,-3*u,-3*h,3]));
  my(row=apply(f->cubic_form_reading(f,-D,3*a,3*b)[1],F));
  my(primes=apply(q->Vec(qfbprimeform(D,q)),[2,5]));
  my(marks=matrix(2,2,i,j,cubic_form_reading(F[i],-D,primes[j][1],primes[j][2])[1]));
  if(!marks[1,1] || marks[1,1]!=marks[2,1] || !marks[1,2] || marks[2,2],
    error("character orientations at two and five"));
  if(row!=[0,0],my(j=if(row[1]!=row[2],1,2));
    if((row[2]*marks[1,j]-row[1]*marks[2,j])%3==0,error("selected prime")));
  row
};

transfer_run(with_groups) = {
  my(expect=[[[1,1,0],[6,0,0]],[[14,1,0],[23,-1,1]]]);
  for(j=0,7,my(n=101+3190*j);
    for(i=1,2,my(q=[11,29][i],table=transfer_table(n,q));
      if(table!=expect[i] || q^4%30!=1,error("rational transfer witness"));
      if(j==0,print("prime ",q," [lambda, first, second] ",table))));
  my(counts=matrix(3,3),first=[],n=101,m=313,C=m+n,B=m^2+m*n+n^2);
  forstep(v=3,33,30,for(s=n*v,12*n*v\5,
    if(s%6!=1 || (s+n*v)%5 || gcd(s,v)!=1,next);
    my(d=s^6-2*(m^3+n^3)*s^3*v^3+(m^3-n^3)^2*v^6);
    if(!issquarefree(d),next);
    my(row=transfer_check(n,s,v,d));counts[row[1]+1,row[2]+1]++;
    if(with_groups,
      my(A=3*d,G=quadclassunit(-A),h=full_certificate(A,G.cyc,apply(q->Vec(q),G.gen)));
      if(G.no!=h,error("subgroup presentation"));
      print("CERT ",[A,s,v,row,G.cyc,full_marked_orders(A,h)]));
    if(!#first && row==[0,0],
      my(a=s^2+C*s*v+B*v^2,b=s^3+2*C*s^2*v+2*B*s*v^2+C*B*v^3);
      first=[s,v,-3*d,transfer_subgroup(-3*d,Qfb(3*a,3*b,a^2))])));
  if(!#first || vecmin(Vec(concat(Vec(counts))))<1,error("missing reading pair"));
  print("counts by first and second reading ",counts);
  print("first zero [s,v,D,[exponent,cofactor,distinct 3-power forms]] ",first)
};

if(transfer_library!=1, iferr(transfer_run(emit_transfer_groups==1),e,print("FAIL ",e);quit(1));quit(0));
