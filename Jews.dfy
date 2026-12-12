ghost function Pow_B(a:int, n:int) : int 
    requires n>=0
{
    if n == 0 then 1
    else a * Pow_B(a, n-1)
    
}


method Pow(a:int, n:int) returns (exp: int) 
    requires n >= 0
    decreases n
    ensures exp == Pow_B(a,n)
{
    if (n == 0) {
        return 1;
    }

    var h := n/2;
    
    exp := Pow(a,h);
    
    if (n%2 == 1) {
        half(a, n-1);
        assert exp * exp * a == Pow_B(a,n);
        exp := exp * exp * a;

    }
    else {
        half(a, n);
        assert exp * exp == Pow_B(a,n);
        exp := exp * exp;
    }
    
}


lemma half(a:int, n:int) 
requires n%2 == 0
requires n>=0
ensures Pow_B(a,n) == Pow_B(a,n/2) * Pow_B(a,n/2)


method Squarify(a: array<real>)
    requires a.Length > 0
    modifies a
    ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[i]) * old(a[i])
{

    assert forall i :: 0 <= i < a.Length ==> a[i] == old(a[i]);
    var i := 0;
    while i < a.Length
        decreases a.Length - i
        invariant 0 <= i <= a.Length
        invariant forall j :: 0 <= j < i ==> a[j] == old(a[j]) * old(a[j])
        invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])
    {
        assert a[i] == old(a[i]);
        a[i] := a[i] * a[i];
        assert a[i] == old(a[i]) * old(a[i]);
        i := i + 1;
    }
}

function sign(n: int) : int
{
    if n < 0 then -1
    else if n > 0 then 1
    else 0
}

method Nationalism(a: array<int>)
    requires 0 !in a[..]
    ensures multiset(a[..]) == multiset(old(a[..]))
    modifies a
    ensures forall i,j :: 0 <= i < j < a.Length ==> sign(a[i]) <= sign(a[j])
{
    if (a.Length == 0) {
        return;
    }
    var l,h := 0, a.Length-1;
    while l < h 
        decreases h - l 
        invariant 0 <= l <= h < a.Length
        invariant forall i :: 0 <= i < l ==> sign(a[i]) == -1
        invariant 0 !in a[..]
        invariant forall i :: h < i < a.Length ==> sign(a[i]) == 1
        invariant multiset(a[..]) == multiset(old(a[..]))
        {
        if {
            case sign(a[l]) == 1 => {
                a[l], a[h] := a[h], a[l];
                h := h - 1;
            }
            case sign(a[l]) == -1 => {
                l := l + 1;     
            }
        }
    }
}

@TimeLimit(60)
method shitfuck(a: array<int>, k: int)
    modifies a
    requires 0 <= k < a.Length
{
    var b := a[..];
    for i := 0 to k+1
      modifies a
      invariant forall j | 0 <= j < i :: a[j] == old(a[k-j])
      invariant multiset(a[0..i]) == multiset(old(a[k+1-i..k+1])) 
    {
      a[i] := b[k-i];
      assert a[0..i+1] == a[0..i] + a[i..i+1];
      assert old(a[k+1-(i+1)..k+1]) == old(a[k+1-(i+1)..k+1-i]) + old(a[k+1-i..k+1]);
      assert multiset(a[0..i+1]) == multiset(old(a[k+1-(i+1)..k+1]));
    }
    assert old(a[..]) == b[..];
    assert forall i | 0 <= i < k+1 :: a[i] == old(a[k-i]);
    assert multiset(a[0..k+1]) == multiset(old(a[0..k+1]));
}

