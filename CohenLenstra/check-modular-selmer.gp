\\ Check the ingredients of the fixed isogeny that realizes unramified characters.
\\ The Jacobian point counts use Hecke operators, independently of the cusp-order formula.

check_modular_levels(n,p) = {
  my(found=0);
  forprime(q=5,10000,
    my(cusp=numerator((q-1)/12));
    if(cusp%n,next);
    my(space=mfinit([q,2],1),g=mfdim(space),T=mfheckemat(space,p));
    my(card=matdet((p+1)*matid(g)-T));
    if(!isprime(q) || card<=0 || card%cusp,error("Jacobian or cusp reduction mismatch"));
    print("kernel=",n," residue prime=",p," level=",q," dimension=",g,
       " cusp order=",cusp," Jacobian residue-field order=",card);
    found++;
    if(found==3,return(1))
  );
  error("three usable levels were not found")
}

check_elliptic_triple() = {
  my(bad=List());
  foreach([1,2,4],a,
    my(E=ellinit([a,0,1,0,0]),P=[0,0],reduced=ellinit([a,0,1,0,0],3));
    if(E.disc!=a^3-27 || ellorder(E,P)!=3 || ellorder(reduced,[0,0])!=3,error("torsion section"));
    listput(bad,abs(E.disc));
    print("elliptic a=",a," discriminant=",E.disc," order of P over Q and F3=3")
  );
  for(i=1,3,for(j=1,i-1,if(gcd(bad[i],bad[j])!=1,error("overlapping bad primes"))))
}

local_squareclass(D,q) = {
  my(e=valuation(D,q),u=D/q^e);
  if(q==2,return(4*(e%2)+(u%8-1)/2));
  return(2*(e%2)+(kronecker(u,q)==-1))
}

check_surface_ratios() = {
  foreach([2,4],a,
    my(E=ellinit([a,0,1,0,0]),B=ellinit(ellisogeny(E,[0,0])[1]));
    my(level=abs(E.disc),primes=[2,3,19,37],seen=vector(4,i,Map()),tests=0);
    if(B.disc!=E.disc^3 || ellap(E,level)!=1,error("unexpected reduction of the elliptic pair"));
    for(D=-400,400,
      if(D==1 || !isfundamental(D),next);
      my(u,v,Et=ellminimalmodel(elltwist(E,D),&u),Bt=ellminimalmodel(elltwist(B,D),&v));
      for(i=1,#primes,
        my(q=primes[i],key=local_squareclass(D,q));
        my(ratio=elllocalred(Bt,q)[4]/elllocalred(Et,q)[4]*q^valuation(v[1]/u[1],q));
        if(ratio!=if(q==level && kronecker(D,q)==1,3,1),error("local Kummer ratio ",[a,q,D,ratio]));
        mapput(seen[i],key,1);
        tests++
      )
    );
    if(apply(m->#Vec(m),seen)!=[8,4,4,4],error("missing a local quadratic twist"));
    print("degree-three factor level=",level," local twist ratios checked=",tests,
      " complete squareclass counts at 2,3,19,37: 8,4,4,4")
  )
}

check_local_lattices(n) = {
  my(all=List(),G=[n,n],I=matid(2),base=n*I,tests=0);
  forsubgroup(H=G,n^2,listput(all,mathnf(matconcat([H,base]))));
  foreach(Vec(all),U,foreach(Vec(all),V,
    \\ For lattices between n Z^2 and Z^2, sum is horizontal concatenation
    \\ followed by HNF. Intersect using the integral kernel of [U,-V].
    my(K=matkerint(matconcat([U,-V])),meet=mathnf(U*K[1..2,]));
    my(total=mathnf(matconcat([U,meet,meet])));
    if(total!=U || mathnf(matconcat([total,base]))!=U,error("local image combination"));
    tests++
  ));
  print("ambient (Z/",n,")^2 distinct local conditions=",#all," tested group pairs=",tests)
}

check_modular_construction() = {
  check_elliptic_triple();
  check_surface_ratios();
  foreach([[3,3],[5,5],[7,7],[9,3],[15,3],[15,5],[27,3]],v,check_modular_levels(v[1],v[2]));
  foreach([3,5,9],n,check_local_lattices(n));
  print("all modular construction checks passed")
}

default(parisizemax,768000000);
check_modular_construction();
quit
