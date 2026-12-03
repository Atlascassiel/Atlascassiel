\\ Unrestricted imaginary quadratic fields, both local descent spaces at 11,
\\ and independent 2-descent rank bounds on every exact C5 x C5 example.
require(test,message)=if(!test,error(message));
five_rank(invariants)=#select(n->n%5==0,invariants);

\\ Coordinates (valuation, discrete logarithm of unit residue) modulo five.
local_vector(K,P,alpha)={
  my(v=idealval(K,alpha,P),u=nfmodpr(K,alpha/11^v,P));
  for(j=0,9,if(u==Mod(2,11)^j,return([v%5,j%5]~)));
  error("missing nonzero residue at 11")
};

virtual_vectors(K,P)={
  my(out=List());
  for(j=1,#K.cyc,
    if(K.cyc[j]%5,next);
    my(ans=bnfisprincipal(K,idealpow(K,K.gen[j],K.cyc[j]),3));
    require(ans[1]==0*ans[1],"class relation not principal");
    my(local=local_vector(K,P,ans[2]));
    require(local[1]==0,"valuation of fifth-power ideal");
    listput(out,local)
  );
  Vec(out)
};

\\ If the class of P is a fifth power, construct B with [P]=5[B].
\\ The generator of P/B^5, divided by its conjugate, adds the missing
\\ S-virtual unit with valuation one modulo five.
extra_kummer(K,P,Pbar,c)={
  my(B=1);
  for(j=1,#c,
    my(n=K.cyc[j],k=if(n%5,lift(Mod(c[j],n)/5),c[j]\5));
    require((5*k-c[j])%n==0,"fifth-root class coordinates");
    B=idealmul(K,B,idealpow(K,K.gen[j],k))
  );
  my(ans=bnfisprincipal(K,idealdiv(K,P,idealpow(K,B,5)),3));
  require(ans[1]==0*ans[1],"missing S-virtual generator");
  my(local=(local_vector(K,P,ans[2])-local_vector(K,Pbar,ans[2]))%5);
  require(local[1]==1,"anti-invariant valuation");
  local
};

\\ Artin coordinates on uniformizer 11 and residue generator 2 of Q_11.
\\ For each, subtract the conjugate idelic class to generate the minus part.
anti_artin(R,K,primes,is_uniformizer)={
  my(P=primes[1],Q=primes[2],power=if(is_uniformizer,2,1));
  my(crt=[P,power;Q,1],value=if(is_uniformizer,11,2));
  my(z=idealchinese(K,crt,[value,1]),I=idealhnf(K,z));
  if(is_uniformizer,I=idealdiv(K,I,P));
  my(conj=nfgaloisconj(K),Ibar);
  for(j=1,#conj,if(conj[j]!=variable(K.pol),Ibar=nfgaloisapply(K,conj[j],I);break));
  bnrisprincipal(R,idealdiv(K,I,Ibar),0)
};

plane_rank(cols)=if(#cols,matrank(Mod(Mat(cols),5)),0);

split_descent(K,R,r)={
  my(pr=idealprimedec(K,11),P=pr[1],Q=pr[2],c=bnfisprincipal(K,P,0));
  my(a=0);
  for(j=1,#c,if(K.cyc[j]%5==0 && c[j]%5,a=1));
  my(V=virtual_vectors(K,P),e=plane_rank(V),W=V);
  if(!a,W=concat(W,[extra_kummer(K,P,Q,c)]));
  my(au=anti_artin(R,K,pr,1),ag=anti_artin(R,K,pr,0),U=List());
  for(j=1,#R.cyc,if(R.cyc[j]%5==0,listput(U,[ag[j]%5,(-au[j])%5]~)));
  U=Vec(U);
  my(u=five_rank(R.cyc)-1,w=r+1-a,lu=plane_rank(U),lw=plane_rank(W));
  require(u==r+1-e,"ray rank versus virtual-unit residue");
  require(w-lw==r-e && u-lu==r-a,"two strict local kernels");
  for(i=1,#U,for(j=1,#W,
    require((U[i][1]*W[j][2]-U[i][2]*W[j][1])%5==0,"global reciprocity on local images")));
  require(lu+lw==2,"local complementary dimensions");
  my(sel=u+w-plane_rank(concat(U,W)));
  require(sel==2*r+if(!a && !e,1,-1),"full local matching versus formula");
  [a,e,sel]
};

class_numbers(bound)={
  my(fund=vector(bound,i,isfundamental(-i)),h=vector(bound));
  for(a=1,sqrtint(bound\3),for(b=-a+1,a,for(c=a+(b<0),(bound+b^2)\(4*a),
    my(n=4*a*c-b^2);
    if(fund[n] && gcd(gcd(a,b),c)==1,h[n]++)
  )));
  h
};

rank_bounds(T,n)={
  setrand(n);
  my(ans=ellrank(T),lo=ans[1],hi=ans[2]);
  for(k=1,3,
    if(lo==hi,break);
    setrand(n+k);ans=ellrank(T,2*k);
    lo=max(lo,ans[1]);hi=min(hi,ans[2])
  );
  require(lo<=hi,"inconsistent two-descent bounds");[lo,hi]
};

census(bound)={
  my(h=class_numbers(bound),E=ellinit([0,-1,1,-10,-20]));
  my(tab=matrix(2,5),orbit=matrix(2,4),ranks=Map(),proofs=0,ambiguous=0,nonsplit=0);
  my(low=0,high=0,firstzero=0,comparisons=Map(),matched=[],types=vector(3));
  require(ellcard(ellinit([0,-1,1,-10,-20],2))==5 && #polrootsmod(x^2+2*x+2,3)==0,"no rational 3-isogeny");
  for(n=3,bound,
    if(!h[n],next);
    types[2+kronecker(-n,11)]++;
    if(h[n]%25 || h[n]%125==0,next);
    my(d=-n,K=bnfinit(quadpoly(d),1));
    require(bnfcertify(K)==1 && K.no==h[n],"independent certified class number");
    my(r=five_rank(K.cyc),R=bnrinit(K,11,1),sp=(kronecker(d,11)==1));
    my(s=if(sp,split_descent(K,R,r),[0,0,2*r]));
    if(!sp,require(five_rank(R.cyc)==r+1,"nonsplit ray rank"));
    my(v=s[3]);
    tab[r,v]++;
    if(sp,orbit[r,1+2*s[1]+s[2]]++);
    require((v%2)==sp,"Selmer parity");
    my(T=ellminimalmodel(elltwist(E,d)));
    require(ellrootno(T)==(-1)^v,"independent root number");
    if(r!=2 && v!=3,next);
    my(rankdata=rank_bounds(T,n),lo=rankdata[1],hi=rankdata[2]);
    require(lo<=v,"rational rank lower bound exceeds the full Selmer dimension");
    if(v==3 && lo==hi,
      my(key=Str([K.no,lo]),pair=if(mapisdefined(comparisons,key),mapget(comparisons,key),[0,0]));
      if(!pair[r],pair[r]=d);mapput(comparisons,key,pair);
      if(!#matched && pair[1] && pair[2],matched=[pair,K.no,lo])
    );
    if(r!=2,next);
    proofs++;
    my(tag=Str([sp,s[1],s[2],v,lo,hi]));
    mapput(ranks,tag,if(mapisdefined(ranks,tag),mapget(ranks,tag)+1,1));
    if(hi<2,low++,high++);
    if(!sp,nonsplit++);
    if(lo!=hi,ambiguous++);
    if(!hi && !firstzero,firstzero=d);
    print("FIELD ",[d,kronecker(d,11),s[1],s[2],v,lo,hi])
  );
  print("Slice rows C25 and C5^2 by full Selmer dimension 1..5: ",tab);
  print("Split rows by (a,e)=(0,0),(0,1),(1,0),(1,1): ",orbit);
  print("Exact C5^2 totals [fields,nonsplit,rank upper <2,other upper,unresolved rank,first rank zero]: ",[proofs,nonsplit,low,high,ambiguous,firstzero]);
  print("By splitting, two bits, Selmer dimension and rational rank bounds: ",Mat(ranks));
  print("First matching pair [cyclic and elementary discriminants, class number, rational rank] with Selmer dimension three: ",matched);
  print("All fields [inert, ramified, split] at 11: ",types,", sum of isogeny ratios: ",vecsum(types)+4*types[3]);
  if(bound==100000,
    require(types==[13930,2531,13931],"all three local populations");
    require(tab==[442,470,20,0,0;0,0,17,20,0] && orbit==[20,56,70,316;0,0,0,17],"complete slice tables");
    require([proofs,nonsplit,low,high,ambiguous,firstzero]==[37,20,9,28,0,-33531],"independent two-descent totals");
    require(matched==[[-25747,-12451],25,1],"same class number, rational rank and full Selmer size")
  )
};

check_split_examples()={
  my(E=ellinit([0,-1,1,-10,-20]));
  for(i=1,2,
    my(d=[-7,-1143188][i],K=bnfinit(quadpoly(d),1),R=bnrinit(K,11,1),r=five_rank(K.cyc));
    require(bnfcertify(K)==1 && kronecker(d,11)==1,"chosen split examples");
    my(local=split_descent(K,R,r));require(local==[0,0,2*r+1],"two zero local tests");
    if(i==2,
      require(quaddisc(18796^2-4*11^8)==d && gcd(18796,11)==1,"split prime of order dividing eight");
      require(K.cyc==[40,10] && R.cyc==[40,10,10,5],"certified ordinary and ray groups");
      my(bounds=rank_bounds(ellminimalmodel(elltwist(E,d)),-d));require(bounds==[3,3],"rank three");
      print("Both local tests vanish at D=",d,". Class group ",K.cyc,", ray group ",R.cyc,", full Selmer dimension 5, rational rank 3.")
    )
  )
};
\\ Four explicit classes in Sha[5] when D=-33531. Two come from ideals
\\ and two from different unramified cyclic extensions of the quadratic field.
four_torsors()={
  my(d=-33531,K=bnfinit(quadpoly(d,y),1),w=Mod(y,K.pol));
  require(bnfcertify(K)==1 && K.cyc==[10,5] && K.zk==[1,y],"class group and integral basis of the seed");
  my(I=[[25,18;0,1],[13,11;0,1]],alpha=[2453+21*w,489-4*w]);
  for(j=1,2,
    require(idealhnf(K,alpha[j])==idealpow(K,I[j],5),"two explicit fifth powers");
    require(bnfisprincipal(K,I[j],0)==[[2,0]~,[0,1]~][j],"independent classes of order five")
  );
  my(F=[x^5-2*x^4+20*x^3+41*x^2-366*x+1044,x^5-x^4-29*x^3-161*x^2-775*x-1775]);
  for(j=1,2,
    my(f=F[j],C=polcompositum(subst(K.pol,y,x),f)[1]);
    require(polisirreducible(f) && nfdisc(f)==d^2,"quintic subfield");
    require(poldegree(C)==10 && #nfgaloisconj(C)==10 && nfdisc(C)==d^5,"Galois closure unramified over K")
  );
  for(j=1,2,
    my(q=[97,137][j],degrees=apply(f->vecsort(Vec(apply(poldegree,factormod(f,q)[,1]))),F));
    require(kronecker(d,q)==1 && poldisc(F[1])*poldisc(F[2])%q!=0,"good split witness prime");
    require(degrees==[[[1,1,1,1,1],[5]],[[5],[1,1,1,1,1]]][j],"two independent quintic characters")
  );
  print("Four explicit descent classes at D=-33531: two independent ideal fifth powers and two quintic characters distinguished at 97 and 137.")
};
setrand(20261203);
iferr(census(100000);check_split_examples();four_torsors(),err,print("FAIL ",err);quit(1));
print("All five-descent checks passed.");
quit;
