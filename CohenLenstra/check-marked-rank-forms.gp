\\ Input comes from check-marked-rank-census.py after it checks the pinned lists.
marked_profile(p,D,rank) = {
  my(data, orders, forms, h, exponents, generators, next, elements, unit);
  if(D>=0 || -D>=2*10^10 || !isfundamental(D),error("bad discriminant ",D));
  data=quadclassunit(D); orders=data.cyc; forms=data.gen;
  h=qfbclassno(D);
  if(h!=data.no,error("class-number mismatch ",D));
  exponents=List(); generators=List(); unit=qfbpow(forms[1],0);
  for(i=1,#orders,
    my(e=valuation(orders[i],p));
    if(e,
      if(qfbpow(forms[i],orders[i])!=unit,error("order ",D));
      listput(exponents,e);
      listput(generators,qfbpow(forms[i],orders[i]/p))
    )
  );
  if(#exponents!=rank || vecsum(Vec(exponents))!=valuation(h,p),error("p-part order ",D));
  elements=[unit];
  for(i=1,#generators,
    next=List(); my(power=unit);
    for(j=0,p-1,
      for(k=1,#elements,listput(next,qfbcomp(elements[k],power)));
      power=qfbcomp(power,generators[i])
    );
    elements=Vec(next)
  );
  if(#Set(elements)!=p^rank,error("dependent p-torsion forms ",D));
  print1(p," ",D);for(i=1,rank,print1(" ",exponents[i]));print()
};
