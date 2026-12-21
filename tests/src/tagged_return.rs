//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-strict-joins

pub fn select(mut n: u32, take: bool, abort: bool) -> Option<u32> {
    'scan: {
        while n > 0 {
            if abort {
                return None;
            }
            if take {
                return Some(n);
            }
            n -= 1;
            if n == 0 {
                break 'scan;
            }
        }
        return Some(0);
    }
    Some(1)
}
