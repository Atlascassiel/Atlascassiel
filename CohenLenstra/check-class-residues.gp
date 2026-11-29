\\ Class numbers modulo three from three squares or a quadratic character.
\\ Verify every theta coefficient modulo nine, then compare each residue
\\ independently against PARI's quadratic-form class number.

check_residues(bound) = {
  my(odd_sums=vector(bound), kernel=vector(bound), B=vector(bound));
  forstep(d=1, bound, 2,
    my(chi=kronecker(-3,d));
    if(chi, forstep(m=d, bound, d, odd_sums[m]+=chi))
  );
  for(m=1, bound, kernel[m]=(-1)^m*odd_sums[m]);
  my(theta=1+2*sum(j=1,sqrtint(bound),'q^(j^2)), cube=theta^3);
  for(n=1, bound,
    my(diagonal=if(n%3==0 && issquare(n\3), 2, 0));
    B[n]=kernel[n]+2*sum(j=1,sqrtint((n-1)\3),kernel[n-3*j^2]);
    if((polcoef(cube,n)-diagonal-3*B[n])%9 != 0,
      error("theta coefficient mismatch at ",n))
  );
  my(rows=matrix(4,3), total=0);
  for(F=3, bound,
    if(!isfundamental(-F), next);
    my(residue, row);
    if(F==3 || F==4, row=1; residue=1,
      F%4==0, row=2; residue=B[F\4]%3,
      F%8==3, row=3; residue=(-B[F])%3,
      row=4; residue=sum(a=1,(F-1)\2,kronecker(-F,a))%3
    );
    if(qfbclassno(-F)%3 != residue, error("class number mismatch at ",-F));
    rows[row,residue+1]++;
    total++
  );
  print("cutoff=",bound," positive_theta_coefficients=",bound," fields=",total);
  for(i=1, 4, print(["unit exceptions","even D","D = 5 mod 8","D = 1 mod 8"][i],
    " class-number residues 0, 1, 2: ",rows[i,]));
  my(counts=vector(3,j,sum(i=1,4,rows[i,j])));
  print("all residues=",counts," trivial_3_Sylow=",counts[2]+counts[3]);
  if(bound==100000 && (total!=30392 || counts[2]+counts[3]!=18892),
    error("previous reduced-form enumeration disagrees"));
}

default(parisizemax, 512000000);
check_residues(100000);
quit
