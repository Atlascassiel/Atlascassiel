\\ PARI/GP. Recover order-three subgroups from the ramified prime and a norm equation.
marked_line(bnf, prime_three, d, A, B, y) = {
  my(parity=d%2, beta=(3*B+y*(2*x-parity))/2);
  if((3*B-y*parity)%2,return([]));
  my(factors=idealfactor(bnf,beta));
  for(row=1,matsize(factors)[1],
    my(exponent=factors[row,2]-(factors[row,1][1]==3));
    if(exponent<0 || exponent%3,return([]));
    factors[row,2]=exponent\3);
  my(J=idealfactorback(bnf,factors), I=idealmul(bnf,prime_three,J));
  if(idealnorm(bnf,J)!=A || idealpow(bnf,I,3)!=idealhnf(bnf,3*beta),
    error("ideal-cube certificate ",[-d,A,B,y]));
  my(g=Vec(bnfisprincipal(bnf,I,0)), orders=bnf.cyc);
  if(#g==0 || vecmax(g)==0,return([]));
  if(sum(j=1,#g,(3*g[j])%orders[j]),error("class exponent"));
  Set([g,vector(#g,j,(-g[j])%orders[j])])[1]
};

marked_census(limit) = {
  my(fields=0,positive=0,rank_two=0,total_lines=0,max_y=0,y_one=0,y_one_two=0);
  forstep(d=6,limit,3,
    if(!isfundamental(-d),next);
    my(bnf=bnfinit(quadpoly(-d),1));
    if(!bnfcertify(bnf),error("uncertified class group ",-d));
    my(rank=sum(j=1,#bnf.cyc,bnf.cyc[j]%3==0),expected=(3^rank-1)/2);
    my(prime_three=idealprimedec(bnf,3)[1],lines=Map(),first=0,last=0);
    for(A=1,sqrtint(d\3),
      my(n=12*A^3);
      for(y=1,sqrtint(n\d),
        my(r=n-d*y^2,B=0);
        if(r%9 || !issquare(r\9,&B),next);
        my(line=marked_line(bnf,prime_three,d,A,B,y));
        if(#line && (!mapisdefined(lines,line) || y<mapget(lines,line)),mapput(lines,line,y))));
    if(#lines!=expected,error("missing or excess class ",[-d,#lines,expected]));
    foreach(Vec(lines),g,my(y=mapget(lines,g));first+=(y==1); last=max(last,y));
    fields++; positive+=(rank>=1); rank_two+=(rank>=2); total_lines+=#lines;
    max_y=max(max_y,last); y_one+=(first>=1); y_one_two+=(first>=2));
  print("discriminant cutoff ",limit," fields ",fields," positive 3-rank ",positive,
        " rank at least two ",rank_two," order-three subgroups ",total_lines);
  print("largest coefficient needed ",max_y," fields detected with y=1 ",y_one,
        " detected with two independent y=1 marks ",y_one_two)
};

\\ Two witnesses for each field missed by the original y=1 coefficient search.
check_witness_pairs() = {
  my(rows=[
    [22395,13,21,247,4478,4],
    [31983,26,141,62,379,7],
    [40299,59,519,41,272,2],
    [42591,16,27,52,263,5],
    [46587,19,63,79,758,4],
    [49128,41,294,59,502,2]]);
  foreach(rows,row,
    my(d=row[1], bnf=bnfinit(quadpoly(-d),1), prime_three=idealprimedec(bnf,3)[1]);
    if(!bnfcertify(bnf),error("uncertified witness field ",-d));
    my(parameters=[[row[2],row[3],1],[row[4],row[5],row[6]]], pair=List());
    foreach(parameters,par,
      my(A=par[1],B=par[2],y=par[3]);
      if(9*B^2+d*y^2!=12*A^3,error("norm equation ",row));
      my(line=marked_line(bnf,prime_three,d,A,B,y));
      if(!#line,error("principal witness ",row));
      listput(pair,line));
    if(pair[1]==pair[2],error("dependent marks ",row));
    print("independent pair ",-d," parameters ",parameters))
};

check_witness_pairs();
marked_census(4096);
marked_census(65536);
