\\ Load this file through the driver emitted by check-norm-squareclasses.py --pari-input.

group_forms(d) = {
  my(unit=Qfb(1,d%2,(d+d%2)/4), info=quadclassunit(-d));
  my(elements=[unit], rows=List());
  for(i=1,#info[2],
    if(info[2][i]%3,next);
    my(step=qfbpow(info[3][i],info[2][i]/3), old=elements);
    elements=vector(3*#old,j,qfbcomp(old[1+(j-1)%#old],qfbpow(step,(j-1)\#old)))
  );
  for(i=1,#elements,
    my(q=Vec(qfbred(elements[i])));
    if(q[1]>1 && q[2]>0,listput(rows,[q[1],q[2]]))
  );
  if(2*#rows+1!=#elements,error("inverse-pair count ",d));
  return(vecsort(Vec(rows)))
};

\\ Check every mark in a window from generators of unrelated class group computations.
check_window(v) = {
  my(fields=0, marks=0, checksum=0);
  for(d=v[1]+1,v[2],
    if(!isfundamental(-d),next);
    fields++;
    my(rows=group_forms(d));
    marks+=#rows;
    for(i=1,#rows,checksum+=(1009*d+rows[i][1])*1009+rows[i][2])
  );
  if([fields,marks,checksum]!=v[3..5],error("independent window mismatch ",v));
  print("independent class-group window ",v)
};

check_full_window(v,expected) = {
  my(fields=0, n=0);
  for(d=v[1]+1,v[2],
    if(!isfundamental(-d),next);
    fields++;
    my(rows=group_forms(d));
    for(i=1,#rows,
      n++;
      if(n>#expected || (1009*d+rows[i][1])*1009+rows[i][2]!=expected[n],
         error("individual group form disagrees ",[d,rows[i],n]))
    )
  );
  if(fields!=v[3] || n!=v[4] || n!=#expected,error("incomplete full window ",v));
  print("every form agrees ",[v[1],v[2],fields,n])
};

\\ y>0 fixes multiplication by -1. The trace can have either sign.
generator_coords(K,d,f,c,J) = {
  my(e=d%2, N=f*c^3);
  for(y=1,sqrtint((4*N)\d),
    my(t);
    if(!issquare(4*N-d*y^2,&t) || !t || t%f,next);
    forstep(sign=-1,1,2,
      my(trace=sign*t);
      if((trace-e*y)%2,next);
      if(idealhnf(K,y*'t+(trace-e*y)/2)==J,return([trace/f,y]))
    )
  );
  return([])
};

pair_factor(d,a,b,j,t,u,v) = {
  my(e=d%2, K=nfinit('t^2-e*'t+(d+e)/4));
  my(I=idealhnf(K,a,'t+(b-e)/2), J=idealhnf(K,j,'t+(t-e)/2));
  if(idealnorm(K,I)!=a || idealnorm(K,J)!=j || content(I)!=1 || content(J)!=1,
    error("primitive norms ",[d,a,j]));
  my(I0=v*I, J0=u*J, C=idealadd(K,I0,J0), S=idealdiv(K,I0,C));
  my(c=idealnorm(K,C), s=idealnorm(K,S), Sbar=idealdiv(K,s,S));
  if(idealmul(K,C,Sbar)!=J0 || idealadd(K,S,Sbar)!=matid(2),
    error("common ideal and separated conjugates ",[d,a,j]));
  if(c*s!=lcm(a,j) || c%(u*v) || s%(u*v) || (c/(u*v))*(s/(u*v))!=gcd(a,j),
    error("split norm allocations ",[d,a,j,c,s]));
  my(C3=idealpow(K,C,3), S3=idealpow(K,S,3));
  fordiv(d,f,
    if(f^2>d || !issquarefree(f),next);
    my(R=matid(2), primes=factor(f)[,1]);
    for(i=1,#primes,R=idealmul(K,R,idealprimedec(K,primes[i])[1]));
    if(idealnorm(K,R)!=f || idealpow(K,R,2)!=f*matid(2),error("ramification ",[d,f]));
    my(xy=generator_coords(K,d,f,c,idealmul(K,C3,R)));
    if(!#xy,next);
    my(zw=generator_coords(K,d,f,s,idealmul(K,S3,R)));
    if(!#zw,error("ambiguous classes differ ",[d,c,s,f]));
    my(x=xy[1],y=xy[2],z=zw[1],w=zw[2],h=d/f);
    my(rhs=4*(c^3*w^2-s^3*y^2));
    if(f*x^2+h*y^2!=4*c^3 || f*z^2+h*w^2!=4*s^3 ||
       !rhs || f*(w*x-y*z)*(w*x+y*z)!=rhs || d>4*f*min(c,s)^3,
       error("twisted trace certificate ",[d,c,s,f,xy,zw]));
    return([f,c,s,x,y,z,w])
  );
  error("no small ambiguous representative ",[d,a,j])
};

check_all(pairs,windows) = {
  for(i=1,#windows,check_window(windows[i]));
  my(examples=vector(3), count=vector(3), evenD=0, evenF=0, trivial=0);
  for(i=1,#pairs,
    my(row=pairs[i], d=row[1], a=row[2], b=row[3], j=row[4], t=row[5]);
    my(g=gcd(a,j),u,v, forms=group_forms(d));
    if(!issquare(a/g,&u) || !issquare(j/g,&v) || !setsearch(forms,[a,b]) ||
       !setsearch(forms,[j,t]) || [a,b]==[j,t],error("candidate forms ",row));
    my(kind=if(a==j,1,if(u==1,2,3)), cert=pair_factor(d,a,b,j,t,u,v));
    if(u==1 && (cert[1]==1 || qfbclassno(-d)%2),error("integer-square ratio with odd class number ",row));
    my(other=pair_factor(d,a,b,j,-t,u,v));
    my(r=gcd(g,d));
    if(!issquarefree(r) || cert[2]!=r*other[3] || other[2]!=r*cert[3],
       error("reverse orientation ",[row,cert,other]));
    count[kind]++;
    if(!examples[kind],examples[kind]=[row,[u,v],cert]);
    evenD+=!(d%2); evenF+=!(cert[1]%2); trivial+=(cert[1]==1)
  );
  for(i=1,3,print("example [d,a,b,j,t], [u,v], [f,c,s,x,y,z,w]: ",examples[i]));
  print("pairs=",count," orientations=",2*#pairs," evenDiscriminant=",evenD,
        " evenAmbiguousNorm=",evenF," trivialAmbiguousClass=",trivial)
};
