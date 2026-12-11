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
    ensures forall i :: 0 <= i <= k && a[i] == old(a[k-i])
    ensures multiset(a[..]) == multiset(old(a[..]))
  {

  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int)
    requires 0 < size <= a.Length
    ensures 0 <= m < size
    ensures forall i :: 0 <= i < size && a[i] <= a[m]
  {

  }

  @TimeLimit(60)
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;
    while size > 1
      decreases size -1
      invariant forall i | size - 1 <= i :: sorted(a, i, a.Length)
      invariant multiset(a[..]) == multiset(old(a[..]))
    {
      var m := IndexOfMax(a, size);
      Flip(a, m);
      Flip(a, size - 1);
      size := size - 1;
    }
  } 
}
