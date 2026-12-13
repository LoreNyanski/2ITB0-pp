// Please, before you do anything else, add your names here:
// Group:    <Group number>
// Member 1: <Full name 1>: <Student number 1>
// Member 2: <Full name 2>: <Student number 2>

include "assignment.dfy"
 
module Submission refines Assignment {
  // Note that while you CAN remove this time limit, we will put it back when
  // we start grading. Please leave it in and use it as a guide. Submissions
  // that time out are considered wrong.
   @TimeLimit(60)
  method Search(F: (int, int) -> T, M: nat, N: nat, key: T)
    returns (m: nat, n: nat, ghost steps: nat)
    // contract copied here for your convenience 
    // requires reflexive(lte) && transitive(lte) && antisymmetric(lte)
    // requires monotonic(F, lte, M, N)
    // requires exists i, j :: inDomain(M, N, i, j) && F(i, j) == key
    ensures inDomain(M, N, m, n)
    ensures F(m, n) == key
    ensures steps <= M + N + 1
  {
    m := M;
    n := 0;
    steps:= 0;
    
    assert m>0 ==> lte(F(m-1,n), F(m,n));
    assert n>0 ==> lte(F(m, n-1), F(m,n));
    
    while F(m,n) != key 
      decreases m + N - n
      invariant 0 <= m <= M
      invariant 0 <= n <= N
      invariant steps == n + (M-m)
      invariant exists i,j :: inDomain(M,N, i,j) && F(i,j) == key && i <= m && j >= n 
    {
      steps := steps + 1;
      assert F(m,n) != key;
      // if we need to increase our key (key > f(m,n))
      if (!lte(key, F(m,n))) {
        n:=n+1; 
        continue;
      } 
      // if we need to decrease our key (key > f(m,n))
      if (!lte(F(m,n), key)) {
        m:= m-1;
      }
    }
    assert F(m,n) == key;
  }
}

  // for M, for keys a and b on the same n. if a <= b, f(a, n) <= f(b, n) 
  //(forall i, i', j :: 0 <= i <= i' <= M && 0 <= j <= N ==> lte(F(i, j), F(i', j)))
  // for N, for keys a and b on the same m. if a <= b, f(m, a) <= f(m, b)
  //(forall i, j, j' :: 0 <= i <= M && 0 <= j <= j' <= N ==> lte(F(i, j), F(i, j')))