\\ Compare imaginary virtual units, real S-class groups and actual cubic fields.
\\ Change the last bound to extend the complete fundamental-discriminant census.

imaginary_radicals(A) = {
  my(U=[Mod(1,A.pol)],indices=select(n->A.cyc[n]%3==0,vector(#A.cyc,i,i)));
  for(j=1,#indices,
    my(i=indices[j],rel=bnfisprincipal(A,idealpow(A,A.gen[i],A.cyc[i]),3));
    if(rel[1]!=0*rel[1],error("nonprincipal defining ideal"));
    my(g=nfbasistoalg(A,rel[2]));
    U=concat(concat(U,g*U),g^2*U)
  );
  U
}

locally_cubic(A,places,u) = {
  for(n=1,#places,if(!nfislocalpower(A,places[n],u,3),return(0)));
  1
}

mirror_census(bound) = {
  my(qs=[3,2,5,7,13],fields=[0,0],nonzero=[0,0],primary=[0,0]);
  my(masks=vector(2^#qs),ratios=Map(),pairs=0,verified=0,nontrivial=0);
  for(n=4,bound,
    my(D=-n); if(!isfundamental(D),next);
    my(Ds=if(D%3,-3*D,-D/3),A=bnfinit(quadpoly(D),1),B=bnfinit(quadpoly(Ds),1));
    if(!bnfcertify(A) || !bnfcertify(B),error("class group certification"));
    my(U=imaginary_radicals(A),loc=apply(q->idealprimedec(A,q),qs));
    my(indices=select(j->B.cyc[j]%3==0,vector(#B.cyc,i,i)),br=#indices);
    my(vectors=vector(#qs,j,my(v=bnfisprincipal(B,idealprimedec(B,qs[j])[1],0));
       vector(br,i,v[indices[i]])));
    my(count=vector(2^(#qs-1)),i3=if(D%3,1,2));fields[i3]++;
    for(i=1,#U,
      my(u=U[i],mask=sum(j=1,#qs,(!locally_cubic(A,loc[j],u))*2^(j-1)));
      if(i>1,
        masks[mask+1]++; nonzero[i3]++; if(!bittest(mask,0),primary[i3]++);
        my(digits3=digits(i-1,3));
        if(digits3[1]==1,
          my(c,trace=nfelttrace(A,u));if(!ispower(nfeltnorm(A,u),3,&c),error("norm"));
          my(t=z^3-3*c*z-trace);
          if(!polisirreducible(t) || polsturm(t)!=3,error("cubic signature at ",D));
          my(T=nfinit(t),ratio=T.disc/Ds);
          if(ratio<1 || denominator(ratio)!=1 || !issquare(ratio) ||
             ratio!=3^valuation(ratio,3),error("unexpected conductor at ",D," ",ratio));
          my(tag=[kronecker(D,3),valuation(ratio,3),bittest(mask,0)]);
          mapput(ratios,tag,1+if(mapisdefined(ratios,tag),mapget(ratios,tag),0));
          for(j=2,#qs,
            my(decs=idealprimedec(T,qs[j]),inert=(#decs==1 && decs[1].f==3));
            if(inert!=bittest(mask,j-1),error("wrong cubic Frobenius at ",[D,qs[j]]))
          );
          pairs++
        )
      );
      if(bittest(mask,0),next);
      for(sub=0,#count-1,if(!bitand(mask,2*sub),count[sub+1]++))
    );
    for(sub=0,#count-1,
      my(js=select(j->j==1 || bittest(2*sub,j-1),vector(#qs,j,j)));
      my(rank=if(br,matrank(matrix(br,#js,i,j,Mod(vectors[js[j]][i],3))),0));
      if(count[sub+1]!=3^(br-rank),error("mirror quotient disagrees at ",[D,sub]));
      verified++;if(count[sub+1]>1,nontrivial++)
    )
  );
  print("Through ",bound," fields [3 unramified,ramified]=",fields,
        " nonzero virtual units=",nonzero," primary at 3=",primary);
  print("Matched ",verified," marked real quotients, ",nontrivial," nontrivial; certified ",
        pairs," real cubic fields with their four independent prime splitting tests");
  print("[Kronecker(D,3), relative discriminant exponent at 3, local noncube] and count=",Mat(ratios));
  print("Local noncube mask counts, bits [3,2,5,7,13] in that order=",masks);
  print("All mirror and cubic checks passed")
}

default(parisizemax,500000000);
mirror_census(12000);
quit
