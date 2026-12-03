\\ Count reduced forms and their three-torsion, then check every rank by cubic fields.
adaptive_field_records(limit) = {
  my(valid=vector(limit,d,isfundamental(-d)),h=vector(limit),t=vector(limit));
  my(cubics=vector(limit),count=0);
  for(a=1,sqrtint(limit\3),
    for(b=1-a,a,
      for(c=a,(limit+b^2)\(4*a),
        if(c==a && b<0,next);
        my(d=4*a*c-b^2);
        if(!valid[d],next);
        h[d]++;
        if(component(qfbpow(Qfb(a,b,c),3),1)==1,t[d]++))));
  foreach(nflist("S3",[1,limit],1),f,
    my(d=-nfdisc(f));
    if(d<=0 || d>limit,error("unexpected cubic discriminant"));
    if(valid[d],cubics[d]++));
  for(d=1,limit,
    if(!valid[d],next);
    if(t[d]!=1+2*cubics[d] || h[d]%t[d] || h[d]<=0,error("independent counts at ",-d));
    print([d,h[d],t[d]]);count++);
  print("COMPLETE ",count)
};
