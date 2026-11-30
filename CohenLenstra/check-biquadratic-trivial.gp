\\ Run with PARI/GP. Cubic fields independently check all quadratic 3-ranks.
cubic_table(X,signature) = {
  my(counts=vector(X),fs=nflist("S3",[1,X],signature));
  foreach(fs,f,my(D=nfdisc(f));if(isfundamental(D),counts[abs(D)]++));
  return(counts)
};

quadratic_tables(X) = {
  my(neg=cubic_table(X,1),pos=cubic_table(X,0),parts=matrix(X,2));
  forstep(n=3,X,2,
    my(D=if(n%4==3,-n,n));if(!isfundamental(D),next);
    my(G=quadclassunit(D),tors=prod(i=1,#G.cyc,gcd(3,G.cyc[i])));
    my(m=if(D<0,neg[n],pos[n]));
    if(2*m!=tors-1,error("cubic count ",D));
    parts[n,1]=tors;parts[n,2]=3^valuation(G.no,3)
  );
  return(parts)
};

direct(t,a,b,parts) = {
  my(P=polredabs(polcompositum(quadpoly(-t*a),quadpoly(t*b))[1]));
  my(B=bnfinit(P,1));
  if(poldegree(P)!=4 || nfdisc(P)!=(t*a*b)^2 || !bnfcertify(B),error("quartic field ",[t,a,b]));
  my(three=3^valuation(B.no,3),tors=prod(i=1,#B.cyc,gcd(3,B.cyc[i])));
  if(three!=parts[t*a,2]*parts[a*b,2]*parts[t*b,2] || tors!=parts[t*a,1]*parts[a*b,1]*parts[t*b,1],
    error("3-part decomposition ",[t,a,b]));
  print("certified ",[t,a,b],": [quartic discriminant,class group,3-part order] ",[nfdisc(P),B.cyc,three])
};

triple_census(X,parts) = {
  my(total=0,small_good=0,all_good=0,profile=vector(8),examples=vector(3));
  forstep(t=1,sqrtnint(X,3),4,
    if(!issquarefree(t),next);
    forstep(a=t+2,sqrtint(X\t),4,
      if(!issquarefree(a) || gcd(t,a)>1,next);
      forstep(b=a+2,X\(t*a),4,
        if(!issquarefree(b) || gcd(t*a,b)>1,next);
        my(i=parts[t*a,1]>1,j=parts[a*b,1]>1,k=parts[t*b,1]>1);
        if(gcd(t*a,a*b)!=a || gcd(a*b,t*b)!=b || gcd(t*a,t*b)!=t,error("triple reconstruction"));
        total++;small_good+=!i;all_good+=!(i+j+k);profile[1+4*i+2*j+k]++;
        my(kind=if(i+j+k==0,1,if(parts[t*a,2]*parts[a*b,2]*parts[t*b,2]>=9,3,2)));
        if(t>1 && examples[kind]==0,examples[kind]=[t,a,b])
      )
    )
  );
  if(vecsum(profile)!=total || profile[1]!=all_good || sum(i=1,4,profile[i])!=small_good,error("profile"));
  print("product cutoff ",X,": [triples,small imaginary trivial,all three trivial] ",[total,small_good,all_good]);
  print("binary profile (small imaginary,large imaginary,real) ",profile);
  return(examples)
};

marked_census(X,parts) = {
  my(T=vector(sqrtint(X)),U=vector(sqrtint(X)),K=vector(sqrtint(X)),rows=matrix(4,3));
  my(total=0,nonzero=0,genus=0,weighted=0);
  forstep(n=3,X,4,
    if(!issquarefree(n),next);
    my(T3=parts[n,1],h2=2^(omega(n)-1),ds=divisors(n),seen=0);
    genus+=h2;weighted+=h2*(T3-1);
    foreach(ds,q,
      if(q*q>=n,next);
      seen++;T[q]++;U[q]+=T3-1;K[q]+=T3==1;
      if(q%4==3,
        my(b=n/q,small=parts[q,1],real=if(b==1,1,parts[b,1]));
        rows[1,1]++;rows[1,2]+=T3-1;rows[1,3]+=T3==1;
        if(small==1,rows[2,1]++;rows[2,2]+=T3-1;rows[2,3]+=T3==1);
        if(real>1,rows[3,1]++;rows[3,2]+=T3-1;rows[3,3]+=T3==1);
        if(small==1 && real==1,rows[4,1]++;rows[4,2]+=T3-1;rows[4,3]+=T3==1)
      )
    );
    if(seen!=h2,error("genus marks ",n))
  );
  total=vecsum(T);nonzero=vecsum(U);
  if(total!=genus || nonzero!=weighted,error("independent genus totals"));
  my(tv=sum(q=1,#T,abs(T[q]*nonzero-U[q]*total))/(2*total*nonzero));
  if(sum(q=1,#T,if(T[q]*nonzero>=U[q]*total,T[q]/total-U[q]/nonzero,0))!=tv,error("total variation"));
  print("negative odd discriminants through ",X,": [genus marks,marks with nonzero character counted,TV] ",[total,nonzero,tv]);
  print("smaller negative constituent: [marks,nonzero characters,trivial target]; rows all/small trivial/real nontrivial/both constituents trivial ",rows)
};

run() = {
  my(X=100000,parts=quadratic_tables(X),examples=triple_census(X,parts));
  foreach(examples,e,if(e==0,error("missing example"));direct(e[1],e[2],e[3],parts));
  marked_census(X,parts);
  print("All biquadratic and marked-genus checks passed.")
};

default(nbthreads,2);
default(parisizemax,512000000);
iferr(run(),e,print("FAIL ",e);quit(1));
quit
