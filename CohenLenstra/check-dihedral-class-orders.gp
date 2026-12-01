\\ Ordered by the imaginary quadratic discriminant. Verify complete
\\ quintic fibers and one septic fiber with certified class numbers.

check_dihedral_order(p,D) = {
  my(K=bnfinit(quadpoly(D),1),r=#select(z->z%p==0,Vec(K.cyc)));
  if(K.disc!=D || !bnfcertify(K) || r<1,error("quadratic data at ",D));
  my(e=(p-1)/2,fs=nflist(Str("D",p),abs(D)^e,e));
  if(#fs!=(p^r-1)/(p-1),error("fiber size at ",D));
  my(v=valuation(K.no,p),obs=List());
  foreach(fs,f,
    my(F=bnfinit(f,1),work=polredbest(nfsplitting(f)),L=bnfinit(work,1));
    if(F.disc!=(-1)^e*abs(D)^e || L.disc!=D^p || !bnfcertify(F) || !bnfcertify(L),
      error("certification or discriminant at ",D));
    my(a=valuation(F.no,p),s=valuation(L.no,p),rf=#select(z->z%p==0,Vec(F.cyc)));
    if(p*L.no!=K.no*F.no^2 || s+1!=v+2*a || rf<r-1 || rf>e*(r-1),
      error("dihedral input at ",D));
    for(k=1,3,if((s==k-1)!=(r==1 && v==k),error("cyclic target at ",D)));
    if((a>0 && s==2*a+1)!=(r==2 && v==2),error("split target at ",D));
    listput(obs,[F.no,L.no])
  );
  print("p=",p," D=",D," quadratic class number=",K.no," p-rank=",r,
    " certified pairs=",#fs," [degree-p and degree-2p class numbers]=",Vec(obs));
};

default(parisizemax,600000000);
iferr(check_dihedral_order(5,-47);check_dihedral_order(5,-479);check_dihedral_order(7,-71);check_dihedral_order(5,-11199),err,print(err);quit(1));
print("PASS all dihedral class-number tests");
quit
