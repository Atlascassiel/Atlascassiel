\\ Frobenius counts for a point of order seven with additional 2-power marks.
read("check-diamond-traces.gp");

\\ Each unit group here has exponent six. The optional kernel specifies
\\ the subgroup of diamond operators by which the curve is quotiented.
tac_curve(q,N,kernel,{traceForms=0}) = {
  if(!setsearch([14,28,56],N) || !isprime(q) || gcd(q,N)!=1,error("bad level or prime"));
  my(G=znstar(N,1),z=Mod(t,polcyclo(6,t)),full=(x-1)*(x-q),blocks=List());
  for(m=1,N-1,if(gcd(m,N)!=1,next);
    my(chi=znconreychar(G,m));
    if(chareval(G,chi,-1)!=0 || chareval(G,chi,kernel)!=0,next);
    my(NK=[N,2,Mod(m,N)],S=mfinit(NK,1),d=mfdim(S));if(!d,next);
    my(ord=charorder(G,chi),c=q*z^(6*chareval(G,chi,q)));
    my(T=if(traceForms,cdt_trace_polynomial(NK,q,d,c,z^(6/ord)),charpoly(mfheckemat(S,q))));
    my(P=0,weight=(-6*chareval(G,chi,9))%6);
    for(i=0,d,my(coef=polcoef(T,i));
      if(!traceForms && type(coef)=="t_POLMOD",coef=subst(lift(coef),t,z^(6/ord)));
      P+=coef*(x^2+c)^i*x^(d-i)
    );
    full*=P;listput(blocks,[weight,P])
  );
  full=lift(full,t);
  for(i=0,poldegree(full),if(poldegree(polcoef(full,i),t)>0,error("nonrational polynomial")));
  full=subst(full,t,0);
  my(degree=poldegree(full),vals=vector(degree,i,1+q^(i-1)));
  foreach(blocks,block,my(ps=polsym(block[2],degree-1));
    for(i=1,degree,vals[i]-=z^block[1]*ps[i])
  );
  for(i=1,degree,vals[i]=lift(vals[i]);if(poldegree(vals[i],t)>0,error("nonrational count"));
    vals[i]=polcoef(vals[i],0,t);if(type(vals[i])!="t_INT",error("nonintegral count")));
  my(factors=factormod(full,3),period=1,mult=0,s=0);
  for(i=1,matsize(factors)[1],period=lcm(period,poldegree(factors[i,1]));mult=max(mult,factors[i,2]));
  while(3^s<mult,s++);
  return([full,vals,period,s])
};

tac_levels(mode) = if(mode=="split",[[56,1]],[[14,1],[28,15],[28,1],[56,29]]);
tac_weights(mode) = if(mode=="split",[1],[4,-2,-2,1]);

tac_record(q,mode,{traceForms=0}) = {
  my(levels=tac_levels(mode),curves=vector(#levels,i,tac_curve(q,levels[i][1],levels[i][2],traceForms)));
  my(period=lcm(vector(#curves,i,curves[i][3])),s=vecmax(vector(#curves,i,curves[i][4])));
  my(last=max(1,2*s)+2*period-1,M=3^(last+2));
  return([q,period,s,last,vector(#curves,i,
    [levels[i],lift(Mod(1,M)*Vecrev(curves[i][1])),lift(Mod(1,M)*curves[i][2])])])
};

tac_modular(q,e,mode) = {
  my(levels=tac_levels(mode),w=tac_weights(mode),total=0,k=3^e);
  for(i=1,#levels,my(v=tac_curve(q,levels[i][1],levels[i][2]));
    my(rem=lift(Mod(x,v[1])^k));
    total+=w[i]*sum(j=1,#v[2],polcoef(rem,j-1)*v[2][j])
  );
  return(total/if(mode=="split",3,12))
};

\\ On an invertible ideal of an order the local multiplication matrix at 2
\\ equals the matrix in the order's own integral basis.
tac_vectors8(t,D,f,a) = {
  my(b=D%2,norm=(b^2+D)/4,u=(t-f*b)/2,total=0);
  for(i=0,7,for(j=0,7,if((i%2 || j%2) && ((u-1)*i-a*f*norm*j)%8==0 &&
    ((f/a)*i+(u+f*b-1)*j)%8==0,total++)));
  return(total)
};

tac_direct(q,e,mode) = {
  if(!isprime(q) || q<5 || q==7 || q%3!=2,error("bad base prime"));
  if(mode=="split" && q%4!=3,error("need determinant -1 modulo four"));
  my(k=3^e,Q=q^k,s=lift(Mod(2,7)+Mod(Q,7)/2),mass=0,ntr=0,nord=0,example=[]);
  for(u=1,sqrtint(4*Q),if(u%q && (u%7==s || u%7==7-s),
    my(t=if(u%7==s,u,-u));
    if(mode=="split",if((t-1-Q)%8,next),if((Q+1-t)%4!=2,next));
    my(D=-quaddisc(t^2-4*Q),f=sqrtint((4*Q-t^2)/D),h=qfbclassno(-D));
    my(C=qfbprimeform(-D,q),unit=qfbpow(C,0));
    if(qfbpow(C,k)!=unit || qfbpow(C,k/3)==unit,error("maximal-order mark",D));
    if(kronecker(-D,7)!=1 || D%3==0,error("odd local conditions",D));
    if(mode=="split",if(kronecker(-D,2)!=1,error("2 did not split",D)),
      if(valuation(D,2)!=if(q%4==1,2,3),error("wrong ramification",D)));
    ntr++;
    foreach(divisors(f),a,my(w=if(mode=="split",tac_vectors8(t,D,f,a),1));
      if(!w,next);
      my(hord=cfo_class_number(D,a,h));
      if(hord!=qfbclassno(-D*a^2),error("ring class number",D,a));
      mass+=w*hord;nord++;
      if(valuation(h,3)==e && (!#example || D<example[1]),
        my(G=quadclassunit(-D));if(G.no!=h || cfo_reduced_count(D)!=h,error("field certificate"));
        example=[D,G.cyc])
    )
  ));
  return([mass,ntr,nord,example])
};
