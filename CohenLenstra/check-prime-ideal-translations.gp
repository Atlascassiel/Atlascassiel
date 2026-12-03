\\ Run in this directory with gp -q -f -s 150M check-prime-ideal-translations.gp.
\\ The imported verifier first checks the ordinary Hessian representatives independently.
read("check-cubic-hessian.gp");

translated_visible(d, form, T, primes, exponents) = {
  my(identity=qfbpow(form,0), multipliers=[identity]);
  if(d<=4*(T*component(form,1))^2,return(1));
  for(i=1,#primes,
    my(p=primes[i],symbol=kronecker(-d,p),old=multipliers,options=List());
    if(symbol<0,next);
    my(primeform=qfbprimeform(-d,p));
    for(e=1,if(symbol==0,1,exponents[i]),
      listput(options,qfbpow(primeform,e));
      if(symbol==1,listput(options,qfbpow(primeform,-e))));
    foreach(Vec(options),factor,
      multipliers=concat(multipliers,vector(#old,j,qfbcomp(old[j],factor)))));
  foreach(multipliers,factor,
    my(translated=qfbred(qfbcomp(form,factor)));
    if(d<=4*(T*component(translated,1))^2,
      if(qfbred(qfbcomp(translated,qfbpow(factor,-1)))!=qfbred(form),error("inverse correction"));
      return(1)));
  0
};

predicted_visible(d,a,T,primes,exponents) = {
  my(gain=1);
  for(i=1,#primes,
    my(p=primes[i],symbol=kronecker(-d,p));
    if(symbol==1,gain*=p^exponents[i],if(symbol==0 && a%p,gain*=p)));
  d<=4*(T*a*gain)^2
};

single_prime_window(d,form) = {
  my(a=component(form,1),z=12,ratio=7/5);
  if(d<4*(a*z)^2,return([0,0,0]));
  while(4*(a*z*ratio)^2<=d,z*=ratio);
  forprime(p=floor(z/ratio)+1,floor(z),
    if(kronecker(-d,p)!=1,next);
    my(f=qfbprimeform(-d,p));
    foreach([f,qfbpow(f,-1)],factor,
      my(q=qfbred(qfbcomp(form,factor)),b=component(q,1));
      if(b==a*p && 4*b^2<=d && d<=4*(ratio^2*b)^2,
        if(qfbred(qfbcomp(q,qfbpow(factor,-1)))!=qfbred(form),error("single-prime correction"));
        return([1,1,qfbred(qfbpow(form,2))!=qfbpow(form,0)])));
    error("chosen prime had no working orientation ",[d,form,z,p]));
  [1,0,0]
};

all_classes(bound) = {
  my(fields=0,classes=0,checks=0,by_split_powers=0,one_prime=[0,0,0]);
  for(d=5,bound,
    if(!isfundamental(-d),next);
    my(h=0);
    for(a=1,sqrtint(d\3),for(b=0,a,
      my(n=b^2+d); if(n%(4*a),next);
      my(c=n/(4*a)); if(c<a,next);
      my(q=Qfb(a,b,c)); h+=if(b==0 || a==b || a==c,1,2);
      one_prime+=single_prime_window(d,q);
      foreach([[2,[2],[1]],[3,[2,3],[1,1]],[3,[2,3],[3,2]]],spec,
        if(translated_visible(d,q,spec[1],spec[2],spec[3])!=predicted_visible(d,a,spec[1],spec[2],spec[3]),
          error("finite multiplier test ",[d,q,spec]));
        checks++);
      if(kronecker(-d,2)==1 && d>16*a^2,
        my(k=0); while(d>16*(a*2^k)^2,k++);
        if(!translated_visible(d,q,2,[2],[k]),error("split power did not recover class"));
        by_split_powers++)));
    my(bnf=bnfinit(quadpoly(-d),1));
    if(!bnfcertify(bnf) || h!=bnf.no,error("full group order ",d));
    fields++; classes+=h);
  print("all-class check through ",bound," fields ",fields," classes ",classes,
        " inverse-pair cutoff comparisons ",checks," split-power recoveries ",by_split_powers);
  print("height at least 12, first split prime recovered, recovered classes of order above two ",one_prime)
};

rank_census(X) = {
  my(rows=hessian_rows(X),specs=[[2,[2]],[3,[2,3]],[5,[2,3,5]]]);
  my(fields=0,occupied=Map(),counters=vector(#specs,i,vector(5)),fullrank=0);
  for(d=X+1,2*X,fields+=isfundamental(-d));
  foreach(rows,row,
    my(d=row[1],a=row[2],b=row[3],form=Qfb(a,b,(d+b^2)/(4*a)));
    my(t=if(mapisdefined(occupied,d),mapget(occupied,d),vector(1+2*#specs)));
    t[1]++;
    for(i=1,#specs,
      my(T=specs[i][1],primes=specs[i][2],e=vector(#primes,j,1));
      my(plain=d<=4*(T*a)^2,pred=predicted_visible(d,a,T,primes,e));
      if(!plain && pred!=translated_visible(d,form,T,primes,e),error("translated Hessian class ",[d,a,b,T]));
      t[2*i]+=plain;t[2*i+1]+=pred);
    mapput(occupied,d,t));
  foreach(Vec(occupied),d,
    my(t=mapget(occupied,d));fullrank+=(t[1]>=2);
    for(i=1,#specs,
      counters[i][1]+=t[1]-t[2*i];counters[i][2]+=t[1]-t[2*i+1];
      counters[i][3]+=(t[1]>=2 && t[2*i]<2);counters[i][4]+=(t[1]>=2 && t[2*i+1]<2);
      counters[i][5]+=(t[1]>0 && t[2*i+1]==0)));
  print("dyadic lower bound ",X," fields ",fields," marks ",#rows," rank at least two ",fullrank);
  for(i=1,#specs,
    if(counters[i][2]>counters[i][1] || 3*counters[i][4]>counters[i][2],error("rank bound"));
    print("T=",specs[i][1]," ordinary and translated missed marks, ordinary and translated missed rank two, translated missed positive rank ",counters[i]))
};

worked_example() = {
  my(d=31271, primeform=qfbprimeform(-d,2), identity=qfbpow(primeform,0));
  my(original=[Qfb(20,13,393),Qfb(24,11,327)], corrected=[Qfb(40,-27,200),Qfb(48,-37,170)]);
  for(i=1,2,
    my(factor=qfbpow(primeform,if(i==1,1,-1)));
    if(qfbpow(original[i],3)!=identity || qfbred(qfbcomp(original[i],factor))!=corrected[i],
       error("worked class or product ",i));
    if(qfbred(qfbcomp(corrected[i],qfbpow(factor,-1)))!=original[i],error("worked correction ",i)));
  if(original[1]==original[2] || original[1]==qfbred(qfbpow(original[2],-1)),error("dependent worked classes"));
  print("worked D=-31271, ordinary and translated representatives ",original," ",corrected)
};

worked_example();
all_classes(4096);
rank_census(24000);
rank_census(250000);
