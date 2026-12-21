//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

// A return precedes the edge leading to the next loop. The two exits
// must retain distinct results when the later loop moves out of the first.
pub fn early_literal(mut a: u32, mut b: u32, stop: bool) -> u32 {
    loop {
        if stop {
            return 7;
        }
        if a == 0 {
            break;
        }
        a -= 1;
    }
    while b != 0 {
        b -= 1;
    }
    9
}
