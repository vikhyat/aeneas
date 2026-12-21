//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub fn tagged(x: Option<&u32>) -> Option<(&u32, bool)> {
    x.map(|n| (n, true))
}

pub fn field(x: Option<&(u32, u32)>, right: bool) -> Option<&u32> {
    x.map(|pair| if right { &pair.1 } else { &pair.0 })
}

pub fn contains(pairs: &[(&u32, bool)], positions: &[usize]) -> bool {
    positions.iter().any(|&i| *pairs[i].0 == 3)
}

pub fn count(positions: &[usize], flags: &mut [bool]) -> usize {
    for &i in positions {
        flags[i] = true;
    }
    let mut n = 0;
    for &i in positions {
        if flags[i] {
            n += 1;
        }
    }
    n
}

pub fn sizes(values: &[&str]) -> usize {
    let mut n = 0;
    for &value in values {
        n += value.len();
    }
    n
}
pub fn starts(x: &str) -> bool {
    x.starts_with('a')
}

pub fn alternating(mut bit: bool) -> [bool; 3] {
    core::array::from_fn(|_| {
        bit = !bit;
        bit
    })
}

pub fn sequential(mut a: u32, mut b: u32, stop: bool) -> u32 {
    while a != 0 {
        if stop {
            return a;
        }
        a -= 1;
    }
    while b != 0 {
        b -= 1;
    }
    b
}
