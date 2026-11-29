\\ Run with PARI/GP: gp -qf check-order-shape.gp
\\ For a negative fundamental discriminant each proper ideal class has one
\\ primitive reduced form (a,b,c), with b >= 0 on the boundary.

order_shape_table(bound) = {
  my(fund = vector(bound, t, isfundamental(-t)));
  my(h = vector(bound), killed_by_three = vector(bound), killed_by_nine = vector(bound));
  my(from_radicands = vector(bound));
  for(n = 1, bound,
    if(issquarefree(n),
      my(t = if(n % 4 == 3, n, 4*n));
      if(t <= bound, from_radicands[t]++)
    )
  );
  if(from_radicands != fund, error("radicand and discriminant lists disagree"));

  for(pass = 1, 2,
    for(a = 1, sqrtint(bound \ 3),
      for(b = 1-a, a,
        my(first_c = a + (b < 0));
        for(c = first_c, (bound + b^2) \ (4*a),
          my(t = 4*a*c - b^2);
          if(!fund[t], next);
          if(pass == 1,
            if(gcd([a,b,c]) != 1, error("imprimitive form"));
            h[t]++,
            if(h[t] % 3 == 0,
              my(identity = Qfb(1, t%4 != 0, (t + (t%4 != 0)) \ 4));
              my(cube = qfbpow(Qfb(a,b,c),3));
              if(cube == identity, killed_by_three[t]++);
              if(h[t] % 9 == 0 && qfbpow(cube,3) == identity, killed_by_nine[t]++)
            )
          )
        )
      )
    )
  );

  my(total = 0, v0 = 0, v1 = 0, cyclic9 = 0, split9 = 0, higher = 0);
  my(sum_torsion = 0, excess = 0, rank_ge_two = 0);
  my(cubic_count = vector(bound), cubics = nflist("S3", [1,bound], 1));
  for(i = 1, #cubics,
    my(d = nfdisc(cubics[i]));
    if(d >= 0 || -d > bound, error("cubic discriminant outside enumeration"));
    if(fund[-d], cubic_count[-d]++)
  );
  my(cubic_fields = 0, occupied = 0, repeats = 0, weighted_pairs = 0);
  my(cyclic_nine_surjections = 0, cyclic_three_marked = 0);
  print("cutoff fields v3=0 v3=1 C9 C3xC3 v3>=3 sumT excess rank>=2");
  for(t = 1, bound,
    if(fund[t],
      if(!h[t], error("missing principal form"));
      total++;
      my(v = valuation(h[t],3), torsion = if(v, killed_by_three[t], 1));
      my(torsion9 = if(v >= 2, killed_by_nine[t], torsion));
      if(torsion < 1 || torsion != 3^valuation(torsion,3) || h[t] % torsion,
        error("invalid kernel size"));
      if(torsion9 % torsion || h[t] % torsion9 || torsion9 > torsion^2,
        error("invalid 9-torsion size"));
      cyclic_nine_surjections += torsion9 - torsion;
      if(torsion > 1,
        my(U = torsion9/torsion);
        cyclic_three_marked += (U-1)*(torsion-1) + (torsion-U)*(torsion/3-1)
      );
      if(2*cubic_count[t]+1 != torsion, error("Hasse count disagrees at ", -t));
      cubic_fields += cubic_count[t];
      occupied += (cubic_count[t] > 0);
      repeats += max(0, cubic_count[t]-1);
      weighted_pairs += (torsion-1)*(torsion-3);
      sum_torsion += torsion;
      excess += max(0, torsion-3);
      rank_ge_two += (torsion >= 9);
      if(v == 0, v0++, v == 1, v1++, v >= 3, higher++,
        killed_by_three[t] == 3, cyclic9++,
        killed_by_three[t] == 9, split9++, error("unexpected 3-torsion count"))
    );
    if(t == 100 || t == 1000 || t == 10000 || t == bound,
      if(total != v0 + v1 + cyclic9 + split9 + higher, error("partition failed"));
      if(sum_torsion + 2*v0 != 3*total + excess, error("moment identity failed"));
      print(t, " ", total, " ", v0, " ", v1, " ", cyclic9, " ", split9, " ", higher,
        " ", sum_torsion, " ", excess, " ", rank_ge_two)
    )
  );
  if(bound >= 4027,
    if([h[199],killed_by_three[199],h[4027],killed_by_three[4027]] != [9,3,9,9],
      error("worked examples disagree with the complete enumeration"))
  );
  if(cubic_fields-occupied != repeats || 2*repeats != excess,
    error("repeated cubic discriminants disagree with torsion excess"));
  if(3*cyclic_three_marked != weighted_pairs + 2*cyclic_nine_surjections,
    error("marked maps to C3 disagree with the two ordinary quotient counts"));
  print("fundamental cubic fields=", cubic_fields, " distinct discriminants=", occupied,
    " repeats beyond the first=", repeats, " sum((T-1)*(T-3))=", weighted_pairs);
  print("surjections_to_C9=", cyclic_nine_surjections,
    " first_marked_sum_for_C3=", cyclic_three_marked)
}

certified_example(t) = {
  my(K = bnfinit(x^2 - x + (t+1)/4));
  if(K.disc != -t || bnfcertify(K) != 1, error("class group certification failed"));
  print("D=", -t, " class number=", K.no, " invariant factors=", K.cyc)
}

rank_three_example() = {
  my(d = -3321607, K = bnfinit(x^2 - x + (1-d)/4));
  if(K.disc != d || bnfcertify(K) != 1, error("rank-three field certification failed"));
  my(T = prod(i=1, #K.cyc, gcd(3,K.cyc[i])));
  my(cubics = nflist("S3", abs(d), 1));
  if(T != 27 || K.no != 567 || #cubics != 13, error("rank-three example disagrees"));
  for(i=1, #cubics, if(nfdisc(cubics[i]) != d, error("wrong cubic discriminant")));
  print("D=", d, " class number=", K.no, " invariant factors=", K.cyc,
    " T=", T, " cubic fields=", #cubics, " Q2(T)=", (3-T)*(9-T)/16)
}

default(parisizemax, 256000000);
order_shape_table(100000);
certified_example(199);
certified_example(4027);
rank_three_example();
quit
