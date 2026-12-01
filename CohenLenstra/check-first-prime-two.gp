\\ Run from CohenLenstra with gp -q check-first-prime-two.gp.
read("check-diamond-traces.gp");

fpt_blocks(level,lambda,traceForms) = {
  my(b=(level-1)/2,G=znstar(level,1),z=Mod(t,polcyclo(b,t)));
  my(full=(x-1)*(x-2),blocks=List());
  for(m=1,level-1,
    my(chi=znconreychar(G,m));if(chareval(G,chi,-1),next);
    my(NK=[level,2,Mod(m,level)],space=mfinit(NK,1),d=mfdim(space));if(!d,next);
    my(ord=charorder(G,chi),z0=z^(b/ord),c=2*z^(b*chareval(G,chi,2)));
    my(T=if(traceForms,cdt_trace_polynomial(NK,2,d,c,z0),charpoly(mfheckemat(space,2))),P=0);
    for(i=0,d,my(a=polcoef(T,i));if(!traceForms && type(a)=="t_POLMOD",a=subst(lift(a),t,z0));
      P+=a*(x^2+c)^i*x^(d-i));
    full*=P;listput(blocks,[(-b*chareval(G,chi,lambda))%b,lift(P,t)])
  );
  full=lift(full,t);
  for(i=0,poldegree(full),if(poldegree(polcoef(full,i),t)>0,error("nonrational polynomial")));
  full=subst(full,t,0);
  for(i=0,poldegree(full),if(type(polcoef(full,i))!="t_INT",error("noninteger polynomial")));
  return([2,3,level,Vec(blocks),0,0,full])
};

fpt_direct(n) = {
  my(Q=2^n,mass=0,fields=0,terms=0,seen=Map());
  forstep(t=1,sqrtint(4*Q),2,if(t%31==7 || t%31==24,
    my(D=-quaddisc(t^2-4*Q),f=sqrtint((4*Q-t^2)/D));
    if(D*f^2!=4*Q-t^2 || D%8!=7 || kronecker(-D,31)!=1 || f%31==0,error("discriminant"));
    if(mapisdefined(seen,D),error("same quadratic field twice"));mapput(seen,D,1);fields++;
    my(C=qfbprimeform(-D,2),unit=qfbpow(C,0),h=qfbclassno(-D));
    if(qfbpow(C,n)!=unit,error("marked power"));
    foreach([3,5],p,if(n%p==0 && qfbpow(C,n/p)==unit,error("unsaturated order")));
    foreach(divisors(f),a,my(hf=cfo_class_number(D,a,h));
      if(hf!=qfbclassno(-D*a^2),error("ring class formula"));mass+=hf;terms++)
  ));
  return([mass,fields,terms])
};

fpt_example(e,j,limit) = {
  my(n=3^e*5^j,Q=2^n);
  forstep(D=7,limit,8,if(isfundamental(-D) && kronecker(-D,31)==1,
    my(C=qfbprimeform(-D,2),unit=qfbpow(C,0));
    if(qfbpow(C,n)!=unit || qfbpow(C,n/3)==unit || qfbpow(C,n/5)==unit,next);
    my(h=qfbclassno(-D));if(valuation(h,3)!=e,next);
    my(sol=qfbsolve(unit,Q));if(!#sol,error("missing primitive representation"));
    my(t=abs(2*sol[1]+component(unit,2)*sol[2]),f=abs(sol[2]));
    if(t^2+D*f^2!=4*Q || t%2==0,error("norm identity"));
    if(t%31!=7 && t%31!=24,next);
    my(G=quadclassunit(-D));
    if(G.no!=h || cfo_reduced_count(D)!=h || sum(i=1,#G.cyc,G.cyc[i]%3==0)!=1,error("class group"));
    my(B=bnfinit(x^2-x+(1+D)/4,1));
    if(bnfcertify(B)!=1 || B.cyc!=G.cyc,error("unconditional group certificate"));
    my(cubics=nflist("S3",D,1));
    if(#cubics!=1,error("expected one Hasse cubic"));
    my(K=nfinit(cubics[1]),places=idealprimedec(K,2));
    if(K.disc!=-D || #places!=1 || places[1].f!=3,error("cubic discriminant or inertia"));
    return([-D,h,Vec(G.cyc),n,t,f,cubics[1]])
  ));error("example search exhausted")
};

fpt_verify() = {
  my(data=fpt_blocks(31,3,0));if(data!=fpt_blocks(31,3,1),error("independent Hecke trace forms"));
  my(degree=poldegree(data[7]));if(degree!=54,error("degree"));
  my(row=cdt_linear(data));print("polynomial=",row[1]);print("initial=",row[2]);
  foreach([5,10,15,20,25,30],n,my(vals=fpt_direct(n),modular=cdt_fixed(data,n));
    if(15*vals[1]!=modular,error("modular and class counts disagree"));print("direct n=",n," [mass,fields,orders] ",vals));
  foreach([[1,1],[2,1],[2,2],[3,1]],ij,print("example [e,j] ",ij," [D,h,group,order,t,f,cubic] ",fpt_example(ij[1],ij[2],400000)));
  my(low=fpt_blocks(13,2,0));if(low!=fpt_blocks(13,2,1),error("level 13 trace forms"));
  if(#low[4]!=2 || vecsort(vector(2,i,low[4][i][1]))!=[1,5],error("level 13 diamond characters"));
  foreach(low[4],block,my(z=Mod(t,polcyclo(6,t)),P=subst(block[2],t,z));
    if(poldegree(P)!=2 || polsym(P,12)[13]!=-7 || polcoef(P,0)^12!=4096,error("level 13 Frobenius at degree 12")));
  print("level 13 degree-12 Frobenius traces -7, determinants 4096 in both character spaces");
};
iferr(fpt_verify(),err,print("FAIL ",err);quit(1));
quit(0);
