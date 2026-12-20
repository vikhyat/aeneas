//@ [!lean] skip
//@ charon-args=--no-code-duplication

pub fn labeled(mut n: u32, mut k: u32, stop: bool) -> u32 {
    'outer: while n > 0 {
        n -= 1;
        while k > 0 {
            k -= 1;
            if stop {
                break 'outer;
            }
            if k == 1 {
                continue 'outer;
            }
        }
        n = 0;
    }
    n
}

pub fn forward(x: bool, y: bool) -> u32 {
    let mut n = 1;
    if x {
        n = 2;
        if y {
            return 7;
        }
    }
    if y {
        n += 3;
    }
    n
}
