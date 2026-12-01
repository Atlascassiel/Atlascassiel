\\ Compare rational norm labels from squared classes with true order-three labels.

principal_genus_labels(d) = {
  my(data=quadclassunit(-d),unit=Qfb(1,d%2,(d+d%2)/4),elements=[unit],index=1);
  for(i=1,#data[2],
    my(g=gcd(2,data[2][i]),n=data[2][i]/g,step=qfbpow(data[3][i],2),old=elements);
    index*=g;
    elements=vector(n*#old,j,qfbcomp(old[1+(j-1)%#old],qfbpow(step,(j-1)\#old)))
  );
  my(labels=List(),marks=List(),seen=List(),pairforms=List());
  for(i=1,#elements,
    my(form=qfbred(elements[i]),q=Vec(form),a=q[1],m=core(a));
    listput(seen,q);
    listput(labels,m);
    if(q[2]>0 && a>1,
      if(d==47,listput(pairforms,q));
      if(qfbpow(form,3)==unit,listput(marks,m))
    )
  );
  if(#Set(Vec(seen))!=#elements || index*#elements!=data[1] ||
     index>2^omega(d),error("square-subgroup size ",d));
  if(2*#marks+1!=prod(i=1,#data[2],gcd(3,data[2][i])),error("3-torsion membership ",d));
  my(labelset=Set(Vec(labels)));
  my(T=sqrtint(d\3),M=1);
  for(a=1,T,M=max(M,2^omega(a)));
  if(data[1]^2>4*index^2*M^2*T*#labelset,error("finite label lower bound ",d));
  if(d==47 && (data[1]!=5 || labelset!=[1,2,3] || #marks ||
     Set(Vec(pairforms))!=[[2,1,6],[3,1,4]] ||
     (9^2+47)/8^2!=2 || (1+47)/4^2!=3),error("example -47"));
  return([d,data[1],#elements,#labelset,#marks,#Set(Vec(marks))])
};

check_gap() = {
  print("[d, class number, squared classes, rational-norm labels, cubic marks, cubic labels]");
  for(i=1,4,print(principal_genus_labels([47,6583,27156,62527][i])));
  my(fields=0,zero=0,labels0=0,best=[]);
  for(d=520000,524288,
    if(!isfundamental(-d),next);
    my(row=principal_genus_labels(d));
    fields++;
    if(!row[5],
      zero++;
      labels0+=row[4];
      if(!#best || row[4]>best[4],best=row)
    )
  );
  if(!zero || labels0<=zero,error("no surplus candidates in zero-torsion sample"));
  print("fields=",fields," zeroCubic=",zero," labelsInZeroCubicFields=",labels0);
  print("largest false-positive label count ",best)
};
iferr(check_gap(),err,print("FAILED ",err);quit(1));
print("PASS squared classes and complete three-torsion in each field");
quit(0);
