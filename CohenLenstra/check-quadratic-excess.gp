\\ Run with gp -q check-quadratic-excess.gp. All class numbers are independently certified.
check_quadratic_excess(bound)={
  my(count=0,affected=0,first=Map(),falsehits=Map(),rawclass=vector(5),weighted=vector(5));
  for(f=3,bound,
    my(D=-f);
    if(!isfundamental(D),next);
    my(hmodel=bnfinit(quadpoly(D),1));
    if(bnfcertify(hmodel)!=1,error("imaginary class group certificate"));
    my(h=hmodel.no,w=if(D==-3,6,if(D==-4,4,2)),chi2=kronecker(D,2));
    my(c=2*(2-chi2)/w,E=0,B=0);
    for(n=1,f\2,
      my(ch=kronecker(D,n));E+=ch;B+=(2*n-f)*ch;
      if(f<=1000,my(b=valuation(n,2),odd=n/2^b);if(ch!=chi2^b*kronecker(D,odd),error("odd-part character computation")))
    );
    if(E!=c*h || 2*f*h!=-w*B || !setsearch([1,2,3],c),error("weighted or half-period class formula ",D));
    my(hr=valuation(h,3),er=valuation(E,3),lost=(D%8==5 && D!=-3));
    if(er-hr!=lost,error("one missing ternary digit ",D));
    affected+=lost;count++;
    if(lost,my(k=hr+1);mapput(falsehits,k,if(mapisdefined(falsehits,k),mapget(falsehits,k),0)+1);
      if(!mapisdefined(first,k),mapput(first,k,D)));
    for(i=1,5,rawclass[i]+=(er>=i)-(hr>=i);weighted[i]+=(er>=i)*3-(er>=i-1)-(hr>=i)*3+(hr>=i-1));
    foreach([3,5,7,11],p,
      for(j=0,4,
        my(lo=(E%(c*p^j)!=0),hi=(E%(c*p^(j+1))!=0));
        if(p*hi-lo!=p*(valuation(h,p)<j+1)-(valuation(h,p)<j),error("corrected Ramanujan test ",[D,p,j]))
      )
    )
  );
  my(allhits=Mat(falsehits),total=sum(i=1,matsize(allhits)[1],allhits[i,2]));
  if(total!=affected,error("total threshold displacement"));
  print("fields, mod-8 correction cases, false positives by threshold, first witnesses: ",[count,affected,allhits,Mat(first)]);
  print("raw minus true divisibility counts and primitive normalized means times sample size: ",[rawclass,weighted]);
  print("Quadratic excess checks passed.")
};
check_quadratic_excess(20000);
