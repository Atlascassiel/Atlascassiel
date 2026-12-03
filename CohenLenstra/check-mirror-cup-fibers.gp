\\ Four local tests for the minus part of the sextic 3-class group.
\\ Run with PARI/GP and galdata. All group and residue operations are exact.

as_element(K,u) = nfbasistoalg(K,u);
minus_unit(K,bar,u) = as_element(K,u)/as_element(K,nfgaloisapply(K,bar,u));
three_rank(cyc) = sum(i=1,#cyc,cyc[i]%3==0);

local_unit(K,u,places) = {
  my(vals=vector(#places,k,nfeltval(K,u,places[k])));
  if(select(v->v%3,vals)!=[],error("nonvirtual input"));
  if(vals!=vector(#places),
    my(spec=matrix(#places,2,i,j,if(j==1,places[i],vals[i]/3)));
    my(v=as_element(K,idealappr(K,spec)));
    u=u/v^3
  );
  if(sum(i=1,#places,abs(nfeltval(K,u,places[i]))),error("valuation correction"));
  u
}

mirror_record(pol,D,certify=1,detail=0) = {
  my(F=nfinit(pol),C=polcompositum(pol,y^2+y+1,1)[1],K=bnfinit(C[1],1));
  if(certify && !bnfcertify(K),error("sextic class certificate at ",D));
  my(base=C[2],zeta=C[3],s=1+2*zeta,pr=idealprimedec(K,3));
  if(K.sign!=[0,3] || sum(i=1,#pr,pr[i].f)!=3 || select(p->p.e!=2,pr)!=[],error("wild ramification indices"));
  my(autos=select(a->as_element(K,nfgaloisapply(K,a,base))==base && as_element(K,nfgaloisapply(K,a,zeta))==zeta^2,nfgaloisconj(K)));
  if(#autos!=1,error("sextic involution"));my(bar=autos[1]);
  my(B=idealstar(K,s^3,2,3));
  if(B.cyc!=[3,3,3,3,3,3],error("wrong local cube quotient ",B.cyc));
  my(logz=ideallog(K,zeta,B)*Mod(1,3));
  my(res=List([logz]));
  for(i=1,#B.gen,listput(res,ideallog(K,minus_unit(K,bar,B.gen[i]),B)*Mod(1,3)));
  my(loc=matconcat(Vec(res)),idx=matindexrank(loc)[2]);
  if(#idx!=3 || idx[1]!=1,error("minus local dimension or cyclotomic class"));
  my(basis=matrix(6,3,i,j,loc[i,idx[j]]),units=List([logz]));
  for(i=1,#K.fu,listput(units,ideallog(K,minus_unit(K,bar,K.fu[i]),B)*Mod(1,3)));
  my(unitrank=matrank(matconcat(Vec(units))),cols=List(Vec(units)),clcols=List());
  my(threes=select(i->K.cyc[i]%3==0,[1..#K.cyc]));
  for(i=1,#threes,
    my(j=threes[i],I=idealpow(K,K.gen[j],K.cyc[j]/3),J=idealdiv(K,I,nfgaloisapply(K,bar,I)));
    my(ex=bnfisprincipal(K,J,0),v=vector(#threes));
    for(k=1,#threes,
      my(g=threes[k],stride=K.cyc[g]/3);
      if(ex[g]%stride,error("order-three ideal coordinate"));
      v[k]=(ex[g]/stride)%3
    );
    if(sum(k=1,#K.cyc,if(K.cyc[k]%3,ex[k],0)),error("prime-to-three coordinate"));
    listput(clcols,v~*Mod(1,3));
    my(principal=bnfisprincipal(K,idealpow(K,I,3),3));
    if(principal[1]!=vector(#K.cyc,k,0)~,error("class cube"));
    my(u=local_unit(K,minus_unit(K,bar,as_element(K,principal[2])),pr));
    listput(cols,ideallog(K,u,B)*Mod(1,3))
  );
  my(r=if(#clcols,matrank(matconcat(Vec(clcols))),0));
  my(loccols=matconcat(Vec(cols)),image_rank=matrank(loccols));
  my(coord=matrix(3,#cols));
  for(i=1,#cols,
    my(v=matinverseimage(basis,cols[i]));
    if(#v!=3 || basis*v!=cols[i],error("minus coordinates"));
    coord[,i]=v
  );
  my(rows=coord[2..3,],normals=[[1,0],[0,1],[1,1],[1,-1]],pass=vector(4));
  for(i=1,4,pass[i]=(lift(normals[i]*rows)==vector(#cols)));
  my(m=vecsum(pass),e=2-unitrank,ob=image_rank-unitrank);
  if(!setsearch([0,1,4],m) || !setsearch([0,1],e) || ob>1+e || r<ob,error("rank constraints"));
  my(total=3^r*(1+2*m));
  my(Fcheck=bnfinit(pol,1));if(certify && !bnfcertify(Fcheck),error("cubic class certificate"));
  my(rF=three_rank(Fcheck.cyc));
  if(three_rank(K.cyc)!=r+rF || total!=3^(1+rF),error("independent cubic rank at ",D));
  if((total/3-1)/2!=e+3^e*(3^(r-ob)-1)/2,error("unit and ideal field counts"));
  if(detail,print("F=",pol," D=",D," minus rank=",r," local m=",m," unit e=",e," obstruction=",ob," signs=",pass," quadratic T=",total));
  [r,m,e,ob,total,pass]
}

certified_rank(D) = {
  my(B=bnfinit(quadpoly(D,y),1));
  if(!bnfcertify(B),error("quadratic class certificate at ",D));
  three_rank(B.cyc)
}

check_fiber(D,records) = {
  my(r=certified_rank(D),s=certified_rank(quaddisc(-3*D)),z=0,unitlines=0);
  if(#records!=(3^r-1)/2,error("cubic field fiber at ",D));
  for(i=1,#records,
    my(v=records[i]);if(v[5]!=3^r || (v[1]!=s && v[1]!=s-1),error("mirror rank at ",D));
    if(v[1]==s,z++);unitlines+=v[3]
  );
  my(u=2*z+1,dim=valuation(u,3),b=r-dim);
  if(u!=3^dim || b<0 || b>min(r,s),error("cup-kernel fiber count at ",D));
  [r,s,b,z,unitlines]
}

complete_scan(bound) = {
  my(cubics=nflist("S3",[1,bound],1),fib=Map(),bins=Map(),types=Map(),nF=0,principal=0,idcount=0,totalT=0,uncorrected=0,affected=0);
  my(firsts=Map());
  for(i=1,#cubics,
    my(D=nfdisc(cubics[i]));if(!isfundamental(D),next);
    my(F=subst(cubics[i],x,y),v=mirror_record(F,D),data);
    if(!mapisdefined(fib,D,&data),data=List());listput(data,v);mapput(fib,D,data);
    my(key=[v[1],v[2],v[3],v[4]]);mapput(bins,key,if(mapisdefined(bins,key),mapget(bins,key),0)+1);
    if(!mapisdefined(firsts,key),mapput(firsts,key,[D,F]));
    nF++;uncorrected+=3^v[1];affected+=(v[2]>0);totalT+=v[5];principal+=v[3];idcount+=(v[5]/3-1)/2-v[3]
  );
  my(bounded_sum=0,quadratic_difference=0);
  foreach(Vec(fib),D,
    my(rows=Vec(mapget(fib,D)),v=check_fiber(D,rows),key=v[1..3],sub=0);
    for(j=1,#rows,
      my(row=rows[j],wild=1+2*row[2],cup_rank=v[2]-row[1]);
      my(g=3^row[1]*(wild-3^cup_rank)/(row[5]-1));
      if(g<0 || g>1 || (row[2]==0 && g!=0),error("bounded weight"));
      sub+=g
    );
    if(2*sub!=3^v[1]-3^v[2],error("finite reflected mean"));
    bounded_sum+=sub;
    mapput(types,key,if(mapisdefined(types,key),mapget(types,key),0)+1)
  );
  for(d=4,bound,if(isfundamental(-d),
    quadratic_difference+=3^certified_rank(-d)-3^certified_rank(quaddisc(3*d))
  ));
  if(2*bounded_sum!=quadratic_difference || (bound==10000 && bounded_sum!=818),error("all quadratic fields"));
  print("Bounded weight sum, cubic count, independent quadratic difference: ",[bounded_sum,nF,quadratic_difference]);
  print("Bound, cubic fields, quadratic discriminants with cubic fields, sum of corrected mirror sizes, unit extensions, nonunit extensions: ",
        [bound,nF,#Vec(fib),totalT,principal,idcount]);
  print("Uncorrected minus sizes and fields with nontrivial correction: ",[uncorrected,affected]);
  if(bound==10000 && [nF,#Vec(fib),totalT,principal,idcount,uncorrected,affected]!=[1062,1041,3354,22,6,1200,1000],error("complete census"));
  print("Field counts by [minus rank, passing lines, unit bit, residual rank]: ",Mat(bins));
  print("Discriminant counts by [imaginary rank, mirror real rank, pairing rank]: ",Mat(types));
  print("First field in each local class: ",Mat(firsts));
  [nF,#Vec(fib),totalT,principal,idcount]
}


cup_ideal(D,f,B,verbose=0) = {
  my(C=polcompositum(quadpoly(D,y),y^2+y+1,1)[1],r=C[2],zeta=C[3]);
  if(B.pol!=C[1],error("common class basis"));
  my(NK=rnfisnorminit(B,f,1),nt=rnfisnorm(NK,zeta^-1));
  if(nt[2]!=1,error("relative norm equation"));
  my(R=rnfinit(B,f),L=nfinit(R),a=rnfeltreltoabs(R,nt[1]),Y=rnfeltup(R,Mod(y,B.pol)));
  if(rnfeltnorm(R,nt[1])!=zeta^-1,error("norm verification"));
  my(autos=select(g->as_element(L,nfgaloisapply(L,g,Y))==Y && Mod(g,L.pol)!=Mod(x,L.pol),nfgaloisconj(L)));
  if(#autos!=2,error("relative cyclic generators"));
  my(g=autos[1],fac=idealfactor(L,a),vals=Map(),visited=Map(),I=matid(12));
  for(i=1,matsize(fac)[1],mapput(vals,Str(idealhnf(L,fac[i,1])),fac[i,2]));
  for(i=1,matsize(fac)[1],
    my(H0=idealhnf(L,fac[i,1]),key0=Str(H0));if(mapisdefined(visited,key0),next);
    my(H1=idealhnf(L,nfgaloisapply(L,g,H0)),H2=idealhnf(L,nfgaloisapply(L,g,H1)));
    my(k1=Str(H1),k2=Str(H2),v0=fac[i,2],v1=if(mapisdefined(vals,k1),mapget(vals,k1),0),v2=if(mapisdefined(vals,k2),mapget(vals,k2),0));
    if(H1==H0 || v0+v1+v2!=0,error("norm-one divisor orbit"));
    mapput(visited,key0,1);mapput(visited,k1,1);mapput(visited,k2,1);
    I=idealmul(L,I,idealmul(L,idealpow(L,H1,-v1),idealpow(L,H2,v0)))
  );
  if(idealdiv(L,nfgaloisapply(L,g,I),I)!=idealhnf(L,a),error("ideal Hilbert 90 equation"));
  my(J=rnfidealnormrel(R,rnfidealabstorel(R,I)));
  my(c=select(g->as_element(B,nfgaloisapply(B,g,r))==r && as_element(B,nfgaloisapply(B,g,zeta))==zeta^2,nfgaloisconj(B))[1]);
  my(ex=bnfisprincipal(B,idealdiv(B,J,nfgaloisapply(B,c,J)),0));
  my(threes=select(k->B.cyc[k]%3==0,[1..#B.cyc]),v=vector(#threes,k,ex[threes[k]]%3));
  my(nonzero=(v!=vector(#v)));
  if(verbose,print("Cup ideal D=",D," F=",f," primes in the norm solution=",matsize(fac)[1]," projected norm class coordinates=",v," nonzero=",nonzero));
  if(nonzero,for(i=1,#v,if(v[i],if(v[i]==2,v=vector(#v,k,(2*v[k])%3));break)));
  v
}

test_cup_fiber(D) = {
  my(C=polcompositum(quadpoly(D,y),y^2+y+1,1)[1],B=bnfinit(C[1],1));
  if(!bnfcertify(B),error("biquadratic class certificate"));
  my(fs=nflist("S3",-D,1),s=certified_rank(quaddisc(-3*D)),r=certified_rank(D));
  my(tally=Map(),cols=List(),zero=0);
  for(j=1,#fs,
    my(v=cup_ideal(D,fs[j],B,0),nonzero=(v!=vector(#v)),m=mirror_record(subst(fs[j],x,y),D));
    if(m[1]!=s-nonzero,error("explicit ideal disagrees with the sextic group"));
    listput(cols,v~*Mod(1,3));
    if(nonzero,mapput(tally,v,if(mapisdefined(tally,v),mapget(tally,v),0)+1),zero++)
  );
  my(b=matrank(matconcat(Vec(cols))));
  if(zero!=(3^(r-b)-1)/2 || #Vec(tally)!=(3^b-1)/2,error("projective image"));
  foreach(Vec(tally),v,if(mapget(tally,v)!=3^(r-b),error("projective multiplicity")));
  print("Direct cup ideal test ",[D,r,s,b,zero,Mat(tally)]);
  [b,zero,#Vec(tally)]
}

real_mirror_test(disc,detail=0) = {
  my(R=bnfinit(quadpoly(disc,y),1));
  if(!bnfcertify(R),error("real quadratic class certificate at ",disc));
  my(places=idealprimedec(R,3));
  my(modulus=if(disc%3,9,idealpow(R,places[1],3)),loc=idealstar(R,modulus,2,3));
  my(cols=List(),u=as_element(R,R.fu[1]));
  my(integer_mod=if(disc%3,9,3),power=if(disc%3,8,2),basis=List([u]));
  listput(cols,ideallog(R,u,loc)*Mod(1,3));
  my(unit_ok=(cols[1]==0*cols[1]),classes=select(i->R.cyc[i]%3==0,[1..#R.cyc]));
  for(i=1,#classes,
    my(j=classes[i],J=idealpow(R,R.gen[j],R.cyc[j]),principal=bnfisprincipal(R,J,3));
    if(principal[1]!=vector(#R.cyc,k,0)~,error("real ideal power"));
    u=local_unit(R,as_element(R,principal[2]),places);
    listput(basis,u);
    listput(cols,ideallog(R,u,loc)*Mod(1,3))
  );
  for(i=1,#basis,
    my(coords=lift(nfalgtobasis(R,basis[i])*Mod(1,integer_mod)));
    my(w=as_element(R,coords),res=lift(nfalgtobasis(R,w^power-1)*Mod(1,integer_mod)));
    if((res==[0,0]~)!=(cols[i]==0*cols[i]),error("integer congruence at ",disc));
    if(detail,print("Real generator [power, modulus, input, residue of powered input minus one]: ",
       [power,integer_mod,coords,res]))
  );
  my(rho=matrank(matconcat(Vec(cols))));
  if(rho>1,error("more than one real obstruction"));
  [#classes,1-rho,unit_ok]
}

check_real_average(bound) = {
  my(real_fields=0,base_weight=0,extra_weight=0,nonics=0,negative_cubics=0,g_sum=0);
  my(real_disc=Map(),false_positive=0,first=0,tested=0);
  for(d=4,bound,if(isfundamental(-d),
    my(dp=quaddisc(3*d),v=real_mirror_test(dp),r=certified_rank(-d),s=v[1],jump=v[2]);
    if(r!=s+jump,error("real local test at ",dp));
    my(S=3^s,T=3^r,n=(S-1)/2);
    if(n,
      my(base=(S/3-1)/2,extra=4*(S/3)*jump);
      if(denominator(base)!=1 || n*(base+extra)!=(T-1)*(T-3)/12,error("real cubic weight"));
      mapput(real_disc,dp,n);base_weight+=n*base;extra_weight+=n*extra;
      if(v[3] && !jump,false_positive+=n;if(!first,first=[-d,dp,n]))
    );
    real_fields+=n;nonics+=(T-1)*(T-3)/12;negative_cubics+=(T-1)/2;g_sum+=(T-S)/2;tested++
  ));
  if(nonics!=base_weight+extra_weight || negative_cubics-real_fields!=g_sum,error("real count totals"));
  my(cubics=nflist("S3",[1,3*bound],0),found=Map());
  for(i=1,#cubics,
    my(dp=nfdisc(cubics[i]));if(!isfundamental(dp) || (dp%3 && 3*dp>bound),next);
    mapput(found,dp,1+if(mapisdefined(found,dp),mapget(found,dp),0))
  );
  if(Mat(found)!=Mat(real_disc),error("independent real cubic field list"));
  print("Real test [cutoff, quadratic pairs excluding -3, real cubics, baseline nonics, jump nonics, unit-only false positives]: ",
        [bound,tested,real_fields,base_weight,extra_weight,false_positive]);
  print("First positive-rank mirror passing the unit but failing a virtual unit: ",first);
  print("Independent cubic counts [negative, paired real, difference]: ",[negative_cubics,real_fields,g_sum]);
  if(bound==10000 && [negative_cubics,real_fields,g_sum,nonics,false_positive,first]!=[1062,244,818,28,53,[-107,321,1]],error("real census"));
  if(bound==100000 && [tested,negative_cubics,real_fields,base_weight,extra_weight,false_positive]!=[30391,12142,3337,28,828,761],error("larger real census"));
  my(big=real_mirror_test(quaddisc(3*3321607)));
  if(big[1]!=2 || big[2]!=1,error("real higher-rank test"));
  if((3^big[1]-1)/2*((3^(big[1]-1)-1)/2+4*3^(big[1]-1)*big[2])!=52,error("52 nonics"));
  print("Higher-rank real test [rank, jump, fundamental unit passes]: ",big)
}

run_mirror_checks() = {
  complete_scan(10000);
  check_real_average(10000);
  check_real_average(100000);
  if(real_mirror_test(321,1)!=[1,0,1],error("unit-only negative control"));
  for(i=1,4,
    my(D=[-687,-3299,-4027,-34603][i],v=test_cup_fiber(D));
    if(v!=[[1,0,1],[1,1,1],[1,1,1],[2,0,4]][i],error("direct cup fiber at ",D))
  );
  my(D=-3321607,fs=nflist("S3",-D,1),v=List());
  for(i=1,#fs,listput(v,mirror_record(subst(fs[i],x,y),D)));
  my(big=check_fiber(D,Vec(v)));
  if(big!=[3,2,2,1,12],error("rank-three field fiber"));
  print("Higher-rank check [imaginary rank, mirror rank, pairing rank, zero rows, unit lines]: ",big)
}

default(realprecision,75);
default(parisizemax,850000000);
iferr(run_mirror_checks(),err,print("FAILED: ",err);quit(1));
quit(0);
