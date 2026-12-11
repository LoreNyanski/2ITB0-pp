type Book

predicate checkedOut(b: Book)

method {:axiom} GateCheck(bs: seq<Book>) returns (beep:bool) 
    ensures beep <==> exists i| 0 <= i < |bs| :: !checkedOut(bs[i])

method findCulprit(bs:seq<Book>) returns (n:int) 
    ensures 0 <= n < |bs| ==> !checkedOut(bs[n])
    ensures !(0<=n<|bs|) ==> forall i| 0 <= i < |bs| :: checkedOut(bs[i])
{

    var low := 0;
    var high := |bs|;


    var earlyReturn := GateCheck(bs);
    if (!earlyReturn) {
        return -1;
    }
    assert exists i :: 0<= i < |bs| && !checkedOut(bs[i]);

    while (low < high-1) 
        decreases high - low
        invariant 0 <= low < high <= |bs|
        invariant exists i :: low <= i < high && !checkedOut(bs[i])
        {
        var mid := (low + high)/2;
        var beeped := GateCheck(bs[low..mid]);
        if (beeped) {
            assert exists i :: low <= i < mid && !checkedOut(bs[i]);
            high := mid;
        }
        else {
            assert exists i :: mid <= i < high && !checkedOut(bs[i]);
            low := mid;
        }
    }  
    assert !checkedOut(bs[low]);
    return low;
}