\\ PARI/GP. Certify the seeds, auxiliary-prime tests and independent Hurwitz identities.

certified_h(D) = {
  if(D>=0 || !isfundamental(D),error("expected negative fundamental discriminant ",D));
  my(pol=if(D%4==0,x^2-D/4,x^2-x+(1-D)/4),b=bnfinit(pol,1));
  if(b.disc!=D || !bnfcertify(b) || b.no!=qfbclassno(D),error("class number mismatch ",D));
  return(b.no)
}

signs(D,ps) = vector(#ps,j,kronecker(D,ps[j]));

content_witness(r,ps,pattern,oddonly,want,limit) = {
  my(g=0,found=List());
  for(k=1,limit,
    my(D=-r*k);
    if((oddonly && D%2==0) || !isfundamental(D) || signs(D,ps)!=pattern,next);
    my(h=qfbclassno(D),newg=gcd(g,h));
    if(newg!=g,
      if(certified_h(D)!=h,error("candidate class number"));
      listput(found,[D,h]);g=newg;
      if(g==want,break)
    )
  );
  if(g!=want,error("witness not found ",[r,g,want]));
  print("r=",r," certified discriminant/class-number witnesses=",Vec(found)," gcd=",g);
}

main() = {
  my(seeds=[7,11,19,43,67,163],mixed=[3,13,19,43],pattern=[-1,1,1,1]);
  my(A=prod(j=1,#mixed,mixed[j]),M=6*prod(j=1,#mixed,mixed[j]*(mixed[j]+1))/8);
  if(A!=31863 || 4*A^2!=4061003076 || M!=1177656480,error("level or Sturm bound"));
  for(j=1,#seeds,
    if(!isprime(seeds[j]) || certified_h(-seeds[j])!=1,error("class number one seed ",seeds[j]))
  );
  my(qs=[1177657519,1177660207],hs=[27165,14093]);
  for(j=1,2,
    if(!isprime(qs[j]) || qs[j]<=M+2 || signs(-qs[j],mixed)!=pattern ||
      certified_h(-qs[j])!=hs[j],error("mixed seed ",qs[j]))
  );
  if(gcd(hs)!=1,error("mixed seeds share a factor"));
  print("mixed level=",4*A^2," base Sturm factor=",M," seeds=",qs," certified h=",hs);
  print("class-number-one seeds=",seeds);
  my(examples=[13,19,31,37,61,73,97,103,109,127,193,241],identities=0);
  for(j=1,#examples,
    my(r=examples[j]);
    if(!isprime(r) || r%3!=1 || r<=3,next);
    if(vecmin(vector(#seeds,i,kronecker(-seeds[i],r)))!=-1,next);
    content_witness(r,[],[],1,if(r%4==1,2,1),3*(r+1));
    forstep(u=1,151,2,
      if(u%4!=3 || u%r==0,next);
      my(D=quaddisc(-u));
      if(qfbhclassno(r^2*u)-r*qfbhclassno(u)!=(1-kronecker(D,r))*qfbhclassno(u),
        error("Hurwitz identity ",[r,u]));
      identities++
    )
  );
  for(j=1,3,
    my(r=[17,41,73][j]);
    content_witness(r,mixed,pattern,0,2,15000)
  );
  print("Hurwitz prime-square identities=",identities)
}

iferr(main(),E,print(E);quit(1));
quit(0)
