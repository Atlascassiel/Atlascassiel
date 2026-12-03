\\ Run with gp -q check-quadratic-excess-first-moment.gp.
\\ Return the registered symbol, including the zero extension.
registered(D,n)={
  if(!n,return(0));
  my(b=valuation(n,2),a=if(D%2==0,0,if(D%8==1,1,-1)));
  a^b * kronecker(D,n/2^b)
};

check_moments(bound,normbound)={
  my(fields=0,cases=vector(4),residues=0,examples=List(),norms=0);
  my(powerchecks=0,powers_at_two=vector(3),higher_ramified=0);
  my(lvalues=0,witnesses=0,gaussfields=0,fourierfreq=0,sinevalues=0);
  my(testprimes=[3,5,7],levels=4,freq=matrix(3,5));
  for(q=3,bound,
    my(D=-q);
    if(!isfundamental(D),next);
    my(kind=if(q%2,1,if(q%8,2,if((q/8)%4==1,3,4))));
    my(s=if(kind==1,q,if(kind==2,q/4,q/8)));
    my(twopart=[1,-4,-8,8][kind]);
    my(model=bnfinit(quadpoly(D),1));
    if(bnfcertify(model)!=1,error("class group certificate ",D));
    my(h=model.no,w=if(D==-3,6,if(D==-4,4,2)),a=kronecker(D,2));
    my(E=0,S=0);
    for(n=0,q-1,
      my(v=registered(D,n),piece=kronecker(n,s)*if(kind==1,1,kronecker(twopart,n)));
      if(v!=piece || v!=kronecker(D,n),error("symbol mismatch ",[D,n,v,piece]));
      S+=n*v;
      if(n>0 && n<=q\2,E+=v)
    );
    if(q*E!=(a-2)*S || w*S!=-2*q*h || w*abs(S)!=2*q*h,error("moment mismatch ",D));
    my(L=lfun(D,1),residue=2*Pi*h/(w*sqrt(q)),fourier=Pi*abs(S)/(q*sqrt(q)));
    if(max(abs(L-residue),abs(L-fourier))>10^-38,error("L-value mismatch ",D));
    lvalues++;
    if(registered(D,q-1)!=-1,error("odd character ",D));
    fordiv(q,p,if(isprime(p),
      my(found=0);
      forstep(n=1,q,q/p,if(registered(D,n)==-1,found=1;break));
      if(!found,error("proper-conductor witness ",[D,p]));
      witnesses++
    ));
    if(q<=100,
      my(z=Mod(x,polcyclo(q)),zp=vector(q,j,z^(j-1)),v=vector(q,j,registered(D,j-1)));
      my(G=sum(j=0,q-1,v[j+1]*zp[j+1]));
      if(G^2!=-q,error("Gauss square ",D));
      for(k=0,q-1,
        my(trans=sum(j=0,q-1,v[j+1]*zp[(-j*k)%q+1]));
        if(trans!=-v[k+1]*G,error("Fourier transform ",[D,k]));
        fourierfreq++
      );
      for(k=1,q-1,
        my(t=k/q);
        if(abs(imag(-log(1-exp(2*Pi*I*t)))-Pi*(1/2-t))>10^-38,error("sine value ",[D,k]));
        sinevalues++
      );
      gaussfields++
    );
    my(c=if(D==-3 || D==-4,1,if(q%2==0,2,if(D%8==1,1,3))));
    if(E!=c*h,error("half period mismatch ",D));
    for(i=1,#testprimes,for(j=0,levels,
      my(m=testprimes[i]^j, corrected=(E%(c*m)!=0));
      if(corrected!=(h%m!=0),error("divisibility indicator ",[D,m]));
      freq[i,j+1]+=corrected
    ));
    my(u=D%2,v=(u^2-D)/4,ideals=ideallist(model,normbound,4));
    if(quadpoly(D)!=x^2-u*x+v || model.index!=1 || model.disc!=D || model.tu[1]!=w,
      error("integral basis, field discriminant or roots of unity ",D));
    my(roots=vector(normbound,a,sum(t=0,a-1,(t^2+u*t+v)%a==0)));
    forprime(p=2,normbound,
      my(chi=registered(D,p),pk=p,k=1);
      while(pk<=normbound,
        my(r=if(k==1,1+chi,(1+chi)*chi^(k-1)),count=sum(j=0,k,chi^j));
        if(roots[pk]!=r || #ideals[pk]!=count,error("prime power roots or ideals ",[D,p,k,r,count]));
        if(p==2,powers_at_two[chi+2]++);
        if(chi==0 && k>=2,higher_ramified++);
        powerchecks++;pk*=p;k++
      )
    );
    for(n=1,normbound,
      my(hnfcount=sum(c0=1,sqrtint(n),if(n%(c0^2)==0,roots[n/c0^2],0)));
      my(divsum=sumdiv(n,j,registered(D,j)));
      if(hnfcount!=#ideals[n] || divsum!=#ideals[n],error("ideal norm count ",[D,n,hnfcount,divsum,#ideals[n]]));
      norms++
    );
    if(D==-59,
      my(P=List(),n=12);
      for(c0=1,sqrtint(n),
        if(n%(c0^2)==0,
          my(a=n/c0^2);
          for(t=0,a-1,if((t^2+u*t+v)%a==0,listput(P,[c0,a,t])))
        )
      );
      if(Vec(P)!=[[2,3,0],[2,3,2]] || #ideals[12]!=2,error("normal form example ",P));
      print("D=-59, index 12, all [c,a,t]: ",Vec(P))
    );
    if(setsearch(Set([3,4,8,24,59]),q),listput(examples,[D,h,E,S]));
    cases[kind]++;residues+=q;fields++
  );
  if(registered(-8,3)!=1 || kronecker(8,3)!=-1,error("wrong sign control at -8"));
  if(registered(-24,7)!=1 || kronecker(-8,7)*kronecker(7,3)!=-1,error("wrong sign control at -24"));
  if(registered(-3,2)!=-1,error("even argument at odd conductor"));
  if(Vec(examples)!=[[-3,1,1,-1],[-4,1,1,-2],[-8,1,2,-8],
    [-24,2,4,-48],[-59,3,9,-177]],error("example values ",examples));
  print("bound, certified fields, four conductor counts, residue checks: ",[bound,fields,cases,residues]);
  print("examples [D,h,E,S]: ",Vec(examples));
  print("positive norm bound, triples of lattice, divisor and enumerated ideal counts: ",[normbound,norms]);
  print("prime-power root and ideal pairs, two by sign [-1,0,1], higher ramified powers: ",
    [powerchecks,powers_at_two,higher_ramified]);
  print("maximal power bases, field discriminants and unit torsion orders checked: ",fields);
  print("L(1) numerical checks against residue and first moment, tolerance 1e-38: ",lvalues);
  print("prime-conductor witnesses; exact cyclotomic fields and Fourier frequencies; logarithm angles: ",
    [witnesses,gaussfields,fourierfreq,sinevalues]);
  for(i=1,#testprimes,
    my(p=testprimes[i],mass=prod(k=1,120,1-p^(-k)*1.),target=0,observed=0,weighted=0,eps=0);
    for(n=1,levels,
      my(newtarget=target+mass,newobserved=freq[i,n+1]/fields);
      my(res=p*(newobserved-newtarget)-(observed-target));
      weighted+=p^(n-1)*res;
      eps=max(eps,abs(res));
      if(abs(p^n*(newobserved-newtarget)-weighted)>10^-40,error("residual telescope ",[p,n]));
      if((p-1)*p^n*abs(newobserved-newtarget)>(p^n-1)*eps+10^-40,error("residual bound ",[p,n]));
      target=newtarget;observed=newobserved;mass/=p-p^(-(n-1))
    );
    print("prime and counts with valuation below 0 through 4: ",[p,Vec(freq[i,])])
  );
  print("both wrong 2-parts rejected; even-argument control passed")
};

default(realprecision,50);
check_moments(4000,64);
