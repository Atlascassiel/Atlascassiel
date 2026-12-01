\\ Read the first three nontrivial cyclic quadratic 3-groups from h(L) alone.

sextic_record(f,D,A) = {
  my(F=bnfinit(f,1),L=bnfinit(polredbest(nfsplitting(f)),1));
  if(!bnfcertify(F) || !bnfcertify(L),error("class number uncertified at ",D));
  my(h=qfbclassno(D),v=valuation(h,3),a=valuation(F.no,3),s=valuation(L.no,3));
  if(L.disc!=D^3 || 3*L.no!=h*F.no^2,error("class number relation at ",D));
  my(r=#select(x->x%3==0,A),rf=#select(x->x%3==0,Vec(F.cyc)));
  if(r!=rf+1 || s+1!=v+2*a,error("rank or valuation relation at ",D));
  for(k=1,3,if((s==k-1)!=(r==1 && v==k),error("low sextic test at ",D)));
  if((v==2 && r==2)!=(a>0 && s==2*a+1),error("split-nine test at ",D));
  if(s==3 && !((r==1 && v==4) || (r==2 && v==2 && a==1)),
    error("boundary classification at ",D," rank and valuations ",[r,v,a,s]));
  return([a,s,r,v,F.no,L.no])
};

sextic_order_census(X) = {
  my(group=vector(X),ordinary=vector(4),readback=vector(4),nq=0,nc=0);
  my(examples=Map(),boundary=0);
  for(d=3,X,if(isfundamental(-d),
    my(A=Vec(quadclassunit(-d)[2]),v=valuation(qfbclassno(-d),3));
    my(r=#select(x->x%3==0,A));group[d]=A;nq++;
    if(r==1 && v<=3,ordinary[v]++);
    if(r==2 && v==2,ordinary[4]++)
  ));
  foreach(nflist("S3",[1,X],1),f,
    my(D=nfdisc(f));if(!isfundamental(D),next);
    my(t=sextic_record(f,D,group[-D]),a=t[1],s=t[2]);
    if(s<=2,readback[s+1]++);
    if(a>0 && s==2*a+1,readback[4]++);
    nc++;
    if(s<=3 && !mapisdefined(examples,s),
      print("example v3(hL)=",s," D=",D," polynomial=",f," values=",t);
      mapput(examples,s,1));
    if(s==3 && t[3]==2 && !boundary,
      print("noncyclic boundary D=",D," polynomial=",f," values=",t);boundary=1)
  );
  if(readback[4]%4,error("split-nine fibers"));
  readback[4]/=4;
  if(ordinary!=readback,error("independent field counts disagree"));
  print("cutoff=",X," quadratic=",nq," certified cubic/sextic pairs=",nc,
    " counts C3,C9,C27,C3xC3=",ordinary);
  if(!boundary,error("no noncyclic boundary example"));
  for(d=3,150000,
    if(!isfundamental(-d) || valuation(qfbclassno(-d),3)!=4,next);
    my(A=Vec(quadclassunit(-d)[2]));if(#select(x->x%3==0,A)!=1,next);
    my(fs=nflist("S3",[d,d],1));
    if(#fs!=1,error("cyclic boundary fiber at ",-d));
    my(t=sextic_record(fs[1],-d,A));
    if(t[2]!=3 || t[3]!=1,error("cyclic boundary failure"));
    print("cyclic boundary D=",-d," polynomial=",fs[1]," values=",t);
    print("PASS all exact field comparisons");return()
  );
  error("cyclic boundary witness unavailable")
};

default(parisizemax,512000000);
iferr(sextic_order_census(5000),err,print(err);quit(1));
quit
