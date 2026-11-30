\\ Print every field in the sample and its complete 3-primary group type.
read_sample(X) = {
  for(m=3,X,
    my(D=-m); if(!isfundamental(D),next);
    my(h=qfbclassno(D), v=valuation(h,3), rows=[]);
    if(v==1, rows=[1]);
    if(v>=2,
      my(K=bnfinit(quadpoly(D),1));
      if(K.no!=h || !bnfcertify(K), error("class group ",D));
      rows=vecsort(select(x->x>0,vector(#K.cyc,i,valuation(K.cyc[i],3))),,4)
    );
    if(vecsum(rows)!=v,error("3-primary group order ",D));
    print(D,"|",h,"|",rows)
  )
};
