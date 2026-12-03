\\ Run with gp -fq -s 160M check-quintic-direct-factor.gp.
need(condition, message) = if(!condition, error(message));
quartic(a,b) = b*(4*a^3-4*a^2*b-40*a*b^2-79*b^3);
isog_num(z) = z^5-2*z^4+3*z^3-2*z+1;
fiber_poly(t,z) = isog_num(z)-t*z^2*(z-1)^2;
reading(a) = {
  for(k=0,4, if((a-2^k)%11==0 || (a+2^k)%11==0, return(k)));
  error("the numerator must be a unit at eleven")
};

\\ Arithmetic Frobenius acting on an actual point of the isogeny fiber.
frobenius_reading(q, t, ordinate) = {
  my(v=ffgen(q^5,'v), source=ellinit([0,-1,1,0,0],v));
  my(phi=ellisogeny(source,[0,0])[2], roots=polrootsmod(fiber_poly(t,x),v));
  need(#roots>0,"the x-coordinate of a lift was missing");
  for(i=1,#roots,
    my(z=roots[i], ys=ellordinate(source,z));
    for(j=1,#ys,
      my(point=[z,ys[j]]);
      if(ellisogenyapply(phi,point)==[t+0*v,ordinate+0*v],
        my(action=ellsub(source,[z^q,ys[j]^q],point));
        for(k=0,4, if(ellmul(source,[0,0],k)==action, return(k)))
      )
    )
  );
  error("the points above the given target did not give a kernel translation")
};

\\ Recover the unramified character on independent class generators using
\\ split rational primes. The class of the marked ideal is not used to fit it.
recover_character(K, a, b, ordinate) = {
  my(cyc=K.cyc, indices=select(i->cyc[i]%5==0,vector(#cyc,i,i)));
  my(candidates=List(), rows=List(), extra=0);
  for(code=0,5^#indices-1,
    my(w=vector(#cyc));
    for(i=1,#indices,w[indices[i]]=code\5^(i-1)%5);
    listput(candidates,w)
  );
  forprime(q=2,251,
    if(q==11 || quartic(a,b)%q==0 || kronecker(K.disc,q)!=1, next);
    my(pr=idealprimedec(K,q)[1], t=lift(Mod(a,q)/b));
    my(ys=polrootsmod(x^2+x-(t^3-t^2-10*t-20),q), found=0);
    for(i=1,#ys,
      my(y0=lift(ys[i]));
      if(nfmodpr(K,ordinate-y0,pr)==0,
        my(action=frobenius_reading(q,t,y0), coords=bnfisprincipal(K,pr,0));
        if(#candidates==1,extra++);
        candidates=List(select(w->(w*coords-action)%5==0,Vec(candidates)));
        listput(rows,[q,action]); found=1; break
      )
    );
    need(found && #candidates>0,"prime ideal and Frobenius character disagree");
    if(#candidates==1 && extra>=3,return([candidates[1],Vec(rows)]))
  );
  error("the sampled primes did not determine the character")
};

class_data(a,b) = {
  my(raw=quartic(a,b), D=quaddisc(raw), t=a/b, s);
  need(raw<0 && b>0 && b%11==0 && gcd(a,b)==1,"admissible reduced parameter");
  my(eq=quadpoly(D), K=bnfinit(eq,1));
  need(bnfcertify(K)==1,"unconditional class group certification");
  my(factors=select(z->z>1,apply(n->5^valuation(n,5),K.cyc)));
  need(issquare(raw/D,&s),"quadratic basis multiplier");
  my(yy=(s*(2*Mod(x,eq)+polcoef(eq,1))/b^2-1)/2);
  my(f=(t-4)*yy-(4*t^2-30*t+55), fac=idealfactor(K,f));
  need(yy^2+yy==t^3-t^2-10*t-20 && nfeltnorm(K,f)==-(t-5)^5,"norm identity");
  need(denominator(fac[,2]/5)==1,"every ideal valuation is a multiple of five");
  my(I=idealfactorback(K,fac[,1],fac[,2]/5), coords=bnfisprincipal(K,I,0));
  need(idealpow(K,I,5)==idealhnf(K,f),"ideal fifth power");
  my(root=1, ord=1);
  for(i=1,#coords,
    ord=lcm(ord,K.cyc[i]/gcd(coords[i],K.cyc[i]));
    if(coords[i]%gcd(K.cyc[i],5),root=0)
  );
  need(ord==1 || ord==5,"class order divides five");
  my(certificate=recover_character(K,a,b,yy), chi=certificate[1], lifts=1);
  need((chi*coords)%5==reading(a),"independent Artin evaluation on the marked class");
  for(i=1,#chi,if(valuation(K.cyc[i],5)==1 && chi[i]!=0,lifts=0));
  [factors,ord,root,lifts,Vec(coords),chi,certificate[2]]
};

field_example(a,b,group5,expected_root,expected_lift) = {
  my(t=a/b,D=quaddisc(quartic(a,b)),data=class_data(a,b));
  need(data[1]==group5 && data[2]==5,"full 5-primary group and exact order of the marked ideal");
  need(data[3]==expected_root && data[4]==expected_lift && data[6]!=vector(#data[6]),"root and character lift");
  need(polisirreducible(fiber_poly(t,x)) && nfdisc(fiber_poly(t,x))==D^2,
       "irreducible quintic and its field discriminant");
  print([a,b]," D=",D,", 5-part=",data[1],", reading=",reading(a),
        ", ideal has fifth root=",data[3],", character lifts=",data[4],
        ", coordinates=",data[5],", character=",data[6],", checking primes=",data[7])
};

field_census(bound,expected,with_classes=0) = {
  my(counts=vector(5), fields=Map(), repeated=0, conflicts=0);
  my(stats=matrix(5,8));
  my(bmax=sqrtint(sqrtint(bound\847)));
  forstep(b=11,bmax,22,
    if(b%121==0,next);
    for(a=-7*b+1,-6*b-1,
      my(d=quartic(a,b));
      if(-d>bound || !issquarefree(d),next);
      need(gcd(a,b)==1 && d%4==1,"squarefree quartic gives a fundamental discriminant");
      my(k=reading(a),previous);
      if(mapisdefined(fields,d,&previous),
        repeated++; if(previous!=k,conflicts++),
        mapput(fields,d,k);counts[k+1]++;
        if(with_classes,
          my(data=class_data(a,b),factors=data[1],root=data[3],lifts=data[4]);
          my(row=[1,#factors>=2,factors==[5],prod(i=1,#factors,factors[i])%25==0,
                  root,lifts,root && lifts,data[2]==1 || data[6]==vector(#data[6])]);
          if(k!=0,need(!root && !lifts && !row[8],"nonzero branch"));
          if(k==0 && !row[8],need(row[4],"zero reading with both marks nonzero"));
          for(j=1,#row,stats[k+1,j]+=row[j])
        )
      )
    )
  );
  print("X=",bound,", distinct fields per reading 0..4=",counts,
        ", repeated representations=",repeated,", conflicting readings=",conflicts);
  need(counts==expected && repeated==0,"repeatable sector census");
  if(with_classes,
    print("Each row is [fields, rank >= 2, exact C5, 25 divides h, ideal root, character lift, both, trivial mark].");
    for(i=1,5,print("reading ",i-1,": ",stats[i,]))
  )
};

local_completions() = {
  my(tests=0);
  forprime(q=2,47,
    my(modulus=if(q==2,8,q),units=if(q==2,[1,3,5,7],[1,lift(znprimroot(q))]));
    for(k=1,4, for(parity=0,1, for(i=1,#units,
      my(a=if(q==11,2^k,1), unit=lift(Mod(a,modulus)/units[i]));
      my(b=q^(6+parity)*unit, value=quartic(a,b), v=valuation(value,q));
      my(residue=lift(Mod(value/q^v,modulus)));
      need(v%2==parity,"prescribed valuation parity");
      if(q==2,need(residue==units[i],"prescribed dyadic unit"),
         need(kronecker(residue,q)==kronecker(units[i],q),"prescribed odd unit class"));
      if(q==11,need(reading(a)==k,"reading fixed independently of local algebra"));
      tests++
    )))
  );
  print(tests," checks of the local parameter choices across primes through 47.")
};

test_second_mark() = {
  for(i=1,2,
    my(t=[2/3,-1/3][i],A=-(2*t^2-2*t+1)*(4*t^4-12*t^3+6*t^2+2*t-1));
    my(B=16*(t^2-3*t+1)*(t-1)^5*t^5,E=ellinit([0,A,0,B,0]));
    my(degrees=apply(poldegree,Vec(factor(elldivpol(E,5))[,1])));
    need(elltors(E)[2]==[10] && degrees==[1,1,10],"no complementary cyclotomic line");
    print("Genus-two elliptic quotient at ",t,": rational torsion [10], 5-division factor degrees ",degrees)
  )
};

run_checks() = {
  my(E=ellinit([0,-1,1,-10,-20]), source=ellinit([0,-1,1,0,0]));
  my(phi=ellisogeny(source,[0,0]), d=4*x^3-4*x^2-40*x-79);
  need(E.disc==-11^5 && source.disc==-11 && ellorder(E,[5,5])==5,"curve and marked point");
  need(phi[1]==[0,-1,1,-10,-20] && phi[2][1]==isog_num(x) && phi[2][3]==x*(x-1),"Velu isogeny");
  need(poldisc(d)==-16*11^5 && polisirreducible(Mod(1,3)*d),"rational automorphisms of quartic");
  my(T=fiber_poly(5,x));
  need(polisirreducible(T) && nfdisc(T)==11^4 && nfisisom(T,polsubcyclo(11,5))!=0,
       "the fiber at the marked point is the real cyclotomic quintic");
  forprime(q=2,199, if(q!=11,need(frobenius_reading(q,5,5)==reading(q),"cyclotomic orientation")));
  print("Curve, isogeny, cyclotomic fiber and Frobenius at all good primes through 199 verified.");
  field_example(-75,11,[5],0,0);
  field_example(-76,11,[25],1,1);
  field_example(-205,33,[25,5],0,0);
  field_example(-342,55,[5,5],0,0);
  need(quaddisc(quartic(-207,121))==-103 && kronecker(-103,11)==-1,"inert example");
  need(quaddisc(quartic(-13,121))==-11567 && kronecker(-11567,11)==1,"split example");
  field_example(-207,121,[5],0,0);
  field_example(-13,121,[5],0,0);
  local_completions();
  test_second_mark();
  field_census(10^9,[2,2,1,1,2]);
  field_census(10^12,[63,64,63,64,63],1);
  field_census(10^15,[2391,2396,2396,2396,2406]);
  print("All quintic direct-factor checks passed.")
};
iferr(run_checks(), err, print("FAIL ",err); quit(1));
quit;
