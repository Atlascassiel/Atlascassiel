twomul(c,d,g)=[c[1]*d[1]-g*c[2]*d[2],c[1]*d[2]+c[2]*d[1]];
sections(v,sg,S,T)={
 my(k=36/5*(1-8*v^2+28*v^4),u=x^2+k,n=x^2-k,V=2*x);
 my(b=4*(1-v^2),e=(4*v^2-36)/5,f=32*v^2-2,h=(18-32*v^2)/5);
 my(P=16/5*(3-v)*(1+v)^3,Q=16/5*(3+v)*(1-v)^3,G=5*(u^2-P*V^2)*(u^2-Q*V^2));
 my(a=u^2-b*e*V^2,c=n^2-f*h*V^2,A=2*k-4*b*e,C=-2*k-4*f*h,D=A-C,L=64+32*sg,M=64-32*sg);
 my(p=L*x^2+M*k,q=M*x^2+L*k,w=(L^2+M^2)*k-L*M*C);
 my(j=32*u*V,l=-16*n*V);
 my(R=S*(-64*D*x^2*(x^2+k)+p*a)+T*x*(-64*D*(x^2+k)*q+w*a), K=S*D*x+T*D*q);
 my(gamma=[R,2*K],orig=twomul([-a*u-e*V*j/2,e*V],[-c*n-h*V*l/2,sg*h*V],G),cube=twomul(gamma,twomul(gamma,gamma,G),G));
 my(nn=(R^2+4*G*K^2)/(a*c),raw=twomul(cube,[orig[1],-orig[2]],G)/(a*c)^3,yy=raw[2]);
 if(type(raw[1])=="t_RFRAC" || raw[1]^2+G*yy^2!=nn^3,error("cube norm"));
 if(type(nn)=="t_RFRAC" || type(yy)=="t_RFRAC" || poldegree(nn,x)>4 || poldegree(yy,x)>2,error("bad degrees"));
 [nn,yy]
};

coefficientMatrices(v,sg)={
 my(a=sections(v,sg,1,0),b=sections(v,sg,0,1),c=sections(v,sg,1,1),d=sections(v,sg,1,-1));
 my(n=[a[1],c[1]-a[1]-b[1],b[1]],k=[a[2],(c[2]-d[2])/2-b[2],(c[2]+d[2])/2-a[2],b[2]]);
 my(check=sections(v,sg,2,3));
 if(4*n[1]+6*n[2]+9*n[3]!=check[1] || 8*k[1]+12*k[2]+18*k[3]+27*k[4]!=check[2],error("interpolation"));
 [vector(3,i,vector(5,j,polcoef(n[i],j-1,x))),vector(4,i,vector(3,j,polcoef(k[i],j-1,x)))]
};
homres(a,b,p)={
 my(m=#a-1,n=#b-1);
 my(H=matrix(m+n,m+n,i,j,
     if(i<=n,my(k=j-i);if(k<0 || k>m,0,a[m+1-k]),my(k=j-(i-n));if(k<0 || k>n,0,b[n+1-k]))));
 lift(matdet(Mod(1,p)*H))
};
atdir(rows,i,p)={
 my(s=if(i==p,0,1),w=if(i==p,1,i),d=#rows-1);
 vector(#rows[1],j,lift(Mod(sum(r=0,d,s^(d-r)*w^r*rows[r+1][j]),p)))
};
sievecheck()={
 my(primes=[7,19],mat=vector(2),normscale=[1024/125,9216/125],coordscale=1769472/125);
 for(i=1,2,
   my(sg=2*i-3,generic=coefficientMatrices(t,sg));
   my(m=subst(generic,t,1/2));mat[i]=[m[1]/normscale[i],m[2]/coordscale];
   if(denominator(mat[i])!=1 || content(mat[i][1])!=1 || content(mat[i][2])!=1,error("normalization"));
   for(j=1,2,my(p=primes[j],v=3567/7001,changed=subst(generic,t,v));
     if(lift(Mod(2*v-1,p))!=0 || valuation(normscale[i],p) || valuation(coordscale,p),error("bad test congruence"));
     if(Mod(1,p)*(changed[1]/normscale[i]-mat[i][1])!=Mod(1,p)*0*mat[i][1] || Mod(1,p)*(changed[2]/coordscale-mat[i][2])!=Mod(1,p)*0*mat[i][2],error("wrong specialization"))
   );
   print(mat[i])
 );
 my(a=[729,0,2370,0,25],c=[729,0,-1470,0,25],f=Polrev([729,0,-2430,0,25])*Polrev([729,0,130,0,25]));
 my(fixed=[a,c,vector(9,j,polcoef(f,j-1))],p=7,bad=0);
 for(i=1,2,for(u=0,p,for(j=1,3,if(homres(atdir(mat[i][1],u,p),fixed[j],p)==0,bad++))));
 print([48,bad]);
 p=19;my(counts=vector(4));
 for(i=0,p,for(j=0,p,
   my(h=homres(atdir(mat[1][1],i,p),atdir(mat[2][1],j,p),p)!=0);
   my(y=homres(atdir(mat[1][2],i,p),atdir(mat[2][2],j,p),p)!=0);
   counts[1+h+2*y]++
 ));
 print(counts)
};
iferr(sievecheck(),e,print(e);quit(1));
quit
