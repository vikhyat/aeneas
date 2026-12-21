//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-strict-joins

pub fn select(mut n: u32, escape: bool, abort: bool) -> u32 {
    let selected = 'choice: {
        while n > 0 {
            if abort { return 7; }
            if escape { break 'choice true; }
            n -= 1;
        }
        false
    };
    if selected { 11 } else { 13 }
}
