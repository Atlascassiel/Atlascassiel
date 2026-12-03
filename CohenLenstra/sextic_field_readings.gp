\\ The Python verifier sets the input range, checks the upper bound, and writes the table.
transfer_library=1;
read("sextic_transfer.gp");

field_quartic(a,b,c,d,e,u,v) = a*u^4+b*u^3*v+c*u^2*v^2+d*u*v^3+e*v^4;
field_invariant(a,b,c,d,e) = 12*a*e-3*b*d+c^2;

field_check_covariance() = {
  my(l='ell,b='bee,x0='xx,y0='yy,tt='tt,u='uu,v='vv);
  my(f=(x0+tt*u)^6+l*(x0+tt*u)^3*(y0+tt*v)^3+b*(y0+tt*v)^6);
  my(q=polcoef(f,4,tt));
  if(q!=field_quartic(15*x0^2,3*l*y0^2,9*l*x0*y0,3*l*x0^2,15*b*y0^2,u,v),
    error("fourth directional coefficient"));
  my(a='aa,h='hh,c='cc,d='dd,e='ee,p='pp,r='rr,s='ss,t='ss2);
  my(raw=field_quartic(a,h,c,d,e,p*u+r,s*u+t));
  my(co=vector(5,i,polcoef(raw,5-i,u)));
  if(field_invariant(co[1],co[2],co[3],co[4],co[5]) !=
     (p*t-r*s)^4*field_invariant(a,h,c,d,e),error("general change of basis"));
  if(field_invariant(15*x0^2,3*l*y0^2,9*l*x0*y0,3*l*x0^2,15*b*y0^2)!=
     54*(50*b+l^2)*x0^2*y0^2,error("coordinate axes"))
};

field_reading_cases(lo,hi) = {
  my(entries=List(),slopes=[101,739,1377,2653,3291]);
  foreach(slopes,n,
    if(transfer_table(n,11)!=[[1,1,0],[6,0,0]] ||
       transfer_table(n,29)!=[[14,1,0],[23,-1,1]],error("fixed translations"));
    my(m=3*n+10,v=3);
    while(270*(n*v)^6<=hi,
      forstep(s=n*v+((1-n*v)%6),(12*n*v)\5,6,
        if((s+n*v)%5 || gcd(s,v)!=1,next);
        my(d=s^6-2*(m^3+n^3)*s^3*v^3+(m^3-n^3)^2*v^6);
        if(lo<3*d && 3*d<=hi && issquarefree(d),listput(entries,[3*d,n,s,v])));
      v+=30));
  vecsort(Vec(entries))
};

field_reading_record(z,orders,raw) = {
  my(A=z[1],n=z[2],s=z[3],v=z[4],h=full_certificate(A,orders,raw));
  my(r=transfer_check(n,s,v,A/3),w=full_marked_orders(A,h));
  [A,n,s,v,r,h,orders,w,raw]
};

field_discover_record(z) = {
  my(g=quadclassunit(-z[1]));
  field_reading_record(z,Vec(g.cyc),apply(q->Vec(q),Vec(g.gen)))
};
