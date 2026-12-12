// Please, before you do anything else, add your names here:
// Group:    25
// Member 1: Niels van den Heuvel: 2146940
// Member 2: Lorant Kutnyanszky: 2171562

include "assignment.dfy"
 
module Submission refines Assignment {

  // reverses the first k+1 elements of a
  method Flip(a: array<int>, k: int)
    modifies a
    requires 0 <= k < a.Length
    ensures forall i | 0 <= i <= k :: a[i] == old(a[k-i])
    ensures forall i | k < i < a.Length :: a[i] == old(a[i])
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var b := a[..];
    for i := 0 to k+1
      invariant forall j | 0 <= j < i :: a[j] == old(a[k-j])
      invariant multiset(a[0..i]) == multiset(old(a[k+1-i..k+1])) 
      invariant a[k+1..] == old(a[k+1..]) // doesn't modify the rest of the array
    {
      a[i] := b[k-i];
      // Dafny is a smart woman who definitely doesn't need to be told that
      // appending an item to an array appends the item to the array
      assert a[0..i+1] == a[0..i] + [a[i]]; 
      assert old(a[k+1-(i+1)..k+1]) == [old(a[k+1-(i+1)])] + old(a[k+1-i..k+1]);
      assert multiset(a[0..i+1]) == multiset(old(a[k+1-(i+1)..k+1])); // this one was difficult to prove
    }

    assert a[..] == a[..k+1] + a[k+1..];
    assert old(a[..]) == old(a[..k+1] + a[k+1..]);
    assert multiset(a[..]) == multiset(old(a[..])); // this one was also difficult to prove
  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int)
    requires 0 < size <= a.Length
    ensures 0 <= m < size
    ensures forall i | 0 <= i < size :: a[i] <= a[m]
  {
    m := 0;
    for i := 0 to size 
      invariant 0 <= m < size
      invariant forall j | 0 <= j < i :: a[j] <= a[m]
    {
      if (a[i] > a[m]) { m := i; }
    }

  }

  @TimeLimit(60)
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;
    while size > 1
      decreases size - 1
      // dafny is a beautiful woman who only knows that size <= 1 on termination
      // and as such needs to be told that it can in fact not be less than 0
      invariant 0 <= size <= a.Length
      invariant sorted(a, size, a.Length)
      invariant forall i, j | 0 <= j < size <= i < a.Length :: a[j] <= a[i]
      invariant multiset(a[..]) == multiset(old(a[..]))
    {
      var m := IndexOfMax(a, size);
      Flip(a, m);
      // now a[0] is the max of a[0..size)
      assert forall j | 0 <= j < size :: a[j] <= a[0];
      Flip(a, size - 1);
      // now a[size-1] is the max of a[0..size)
      assert forall j | 0 <= j < size :: a[j] <= a[size - 1];
      size := size - 1;
    }
  } 
}


// sorted = a[lo..hi) is sorted in ascending order  | a[lo..hi-1]  | a[lo..hi)
// IndexOfMax = Index of a maximum of a[0..size).   | a[0..size-1] | a[0..size)
// reverses elements of a[0..k]                     | a[0..k]      | a[0..k+1)