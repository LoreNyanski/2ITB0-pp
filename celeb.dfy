const N: nat

type Member = n: nat | n <= N

predicate knows(p: Member, q: Member)

ghost predicate isCelebrity(c: Member) {
    forall m: Member | m != c :: knows(m,c) && !knows(c,m)
}

ghost predicate hasCelebrity(p: Member, q: Member) 
{
    exists c | p<= c<= q :: isCelebrity(c)
}

method findCelebrity() returns (c: Member) 
    requires hasCelebrity(0,N)
    ensures isCelebrity(c)
{
    var p:Member := 0; 
    var q:Member := N;
    while (p<q) 
        invariant 0<= p <= q <= N 
        invariant hasCelebrity(p,q)
        
    {
       if (knows(p,q)) {
        p := p+1;
       } else {
        q := q-1;
       }
    }
    return p;
}