\\ Emit histograms of cubic counts after discarding the individual discriminants.
\\ Windows of length four start at 1. Windows of length eight start at 5,
\\ with the initial segment 1..4. The final windows are truncated at X.

cubic_blocks(X) = {
  my(four=vector((X+3)\4),eight=vector((X+3)\8+1), fields=0, chunk=100000);
  forstep(lo=1,X,chunk,
    my(hi=min(lo+chunk-1,X),cubics=nflist("S3",[lo,hi],1));
    for(i=1,#cubics,
      my(D=nfdisc(cubics[i])); if(!isfundamental(D),next);
      my(d=-D); if(d<lo || d>hi,error("wrong discriminant"));
      four[(d-1)\4+1]++; eight[(d+3)\8+1]++; fields++
    )
  );
  my(a=vector(vecmax(four)+1),b=vector(vecmax(eight)+1));
  for(i=1,#four,a[four[i]+1]++); for(i=1,#eight,b[eight[i]+1]++);
  if(sum(i=1,#a,(i-1)*a[i])!=fields || sum(i=1,#b,(i-1)*b[i])!=fields,error("lost cubic fields"));
  print("BLOCK4|",X,"|",a); print("BLOCK8|",X,"|",b); print("CUBICS|",X,"|",fields)
}

default(nbthreads,2);
default(parisizemax,"768M");
cubic_blocks(40000);
cubic_blocks(1000000);
cubic_blocks(4000000);
print("COMPLETE|4000000");
quit
