\\ Count Scholz's two cases both by the paired class groups and by fundamental cubic fields.

fundamental_cubics(bound,complexPlaces) = {
  my(c=Map(),fs=nflist("S3",[1,bound],complexPlaces));
  foreach(fs,f,
    my(D=nfdisc(f),n=0);
    if(!isfundamental(D),next);
    mapisdefined(c,D,&n);mapput(c,D,n+1)
  );
  return(c)
}

mirror_weights(bound,compare) = {
  my(neg=fundamental_cubics(bound,1),pos=fundamental_cubics(3*bound,0));
  my(N=0,eq=0,jump=0,eqFields=0,jumpFields=0,minus=0,ram=0,unram=0);
  for(t=1,bound,
    my(D=-t);
    if(!isfundamental(D),next);
    my(m=if(t%3,3*t,t/3),i=0,j=0);
    mapisdefined(neg,D,&i);mapisdefined(pos,m,&j);
    my(T=1+2*i,U=1+2*j);
    if(compare,
      my(A=quadclassunit(D)[2],B=if(m==1,[],quadclassunit(m)[2]));
      if(T!=prod(k=1,#A,gcd(3,A[k])) || U!=prod(k=1,#B,gcd(3,B[k])),
        error("cubic and class-group counts disagree at ",D))
    );
    N++;minus+=i;
    if(t%3,ram+=j,unram+=j);
    if(T==U,eq+=T;eqFields++,if(T==3*U,jump+=T;jumpFields++,error("Scholz failure at ",D)))
  );
  if(jump!=3*(minus-ram-unram) || eq!=N-minus+3*(ram+unram),
    error("weighted sums disagree with the three cubic counts"));
  print("bound=",bound," fields=",N," equal_fields=",eqFields," jump_fields=",jumpFields,
    " equal_weight=",eq," jump_weight=",jump," difference=",eq-jump);
  print("cubics [negative,positive_ramified_3,positive_unramified_3]=",[minus,ram,unram])
}

local_factor_check() = {
  my(t=Mod(x,3*x^3-1),U=(1+t)^3/6+(1+t)*(1+t^2)/2+(1+t^3)/3,R=t^3*(1+t)^2);
  my(H=1+t^2+t^3+t^4);
  if(U!=(1+t)*(1+t^2) || U+R!=(1+t)*H,error("local table sums"));
  if(2*H-3*t^2*(1+t+t^2+t^4)!=(1-t)*(4+3*t)/3,error("secondary coefficient sign"));
  print("relative secondary factor at 3 = ",3^(5/6)*subst(lift(R/(U+R)),x,3.^(-1/3))+
    3^(-5/6)*subst(lift(U/(U+R)),x,3.^(-1/3)))
}

secondary_coefficient(P) = {
  my(t=3.^(-1/3),L=sqrt(t)*(1+t+t^2+t^4)/(1+t^2+t^3+t^4),product=1);
  forprime(p=2,P,product*=1-(p^(1/3)+1)/(p*(p+1)));
  my(b=-4*zeta(1/3)*product/(5*gamma(2/3)^3),c=2*b*(2*sqrt(3)-3*L));
  print("secondary coefficient estimate, allowing for omitted Euler factors: ",
    [c*(1-3*P^(-2/3)),c])
}

check_higher_rank_examples() = {
  foreach([[-3387,1129,-1],[-208084,624252,2]],v,
    my(A=bnfinit(quadpoly(v[1])),B=bnfinit(quadpoly(v[2])));
    if(!bnfcertify(A) || !bnfcertify(B),error("class group certification failed"));
    my(r=sum(i=1,#A.cyc,A.cyc[i]%9==0),s=sum(i=1,#B.cyc,B.cyc[i]%9==0));
    if(r-s!=v[3],error("wrong ninth-power rank difference"));
    print("mirror pair=",[v[1],v[2]]," certified_groups=",[A.cyc,B.cyc]," ninth-factor counts=",[r,s])
  )
}

default(parisizemax,512000000);
local_factor_check();
secondary_coefficient(10^6);
check_higher_rank_examples();
mirror_weights(100000,1);
print("all reflection checks passed");
quit
