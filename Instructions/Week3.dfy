function G(x:int) :int
  decreases x
{    

    if 0 <= x then G(x-2) else x
}

function J(x:nat, y:nat): int 
  decreases x, y
{
    if x==0 then y 
    else if y == 0 then J(x-1, 3)    
    else J(x, y-1)
}

method linSearch(f: seq<int>) returns (n: nat)
    requires exists i | 0 <= i < |f| :: f[i] == 0
    ensures 0 <= n < |f| && f[n] == 0   
{

    n := 0;
    while f[n] != 0
        invariant exists i | n <= i < |f| :: f[i] == 0
        invariant 0 <= n <= |f|
        decreases |f| - n
    {
        n := n+1;
    }

}

method terminate_x_y(N:nat )

{
  var x,y := 0,0;
  while x != 0 || y != N 
  decreases N - y, x
  invariant y <= N
  {
    if {
      case x != 0 => x := x - 1;
      case y != N => x,y := N, y+1;
    }
  }
}

method MaxFinder(f: seq<int>) returns (indexMax: int) {
    
}
