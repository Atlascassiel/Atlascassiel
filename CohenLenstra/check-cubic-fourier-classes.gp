\\ Run with gp -qf check-cubic-fourier-classes.gp > fourier-classes.txt.
\\ A dot encodes a nonfield. A+i encodes i nonidentity inverse pairs.
fourier_class_row(X) = {
  my(row=vector(X,i,if(isfundamental(-(X+i)),65,46)));
  for(a=2,sqrtint((2*X)\3),
    for(b=1,a-1,
      my(start=max(a+1,(X+b^2)\(4*a)+1),stop=(2*X+b^2)\(4*a));
      for(c=start,stop,
        my(i=4*a*c-b^2-X);
        if(row[i]==46,next);
        if(component(qfbpow(Qfb(a,b,c),3),1)==1,row[i]++)
      )
    )
  );
  if(vecmax(row)>126,error("ASCII field code exceeds printable range"));
  print(X,"|",Strchr(Vecsmall(row)))
};
for(i=1,4,fourier_class_row([1024,4096,16384,65536][i]));
