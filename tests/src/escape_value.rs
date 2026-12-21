//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub fn select(mut n: u32, first: bool, second: bool) -> u32 {
    let code = 'out: {
        while n != 0 {
            if first {
                break 'out 7u32;
            }
            if second {
                break 'out 11u32;
            }
            n -= 1;
        }
        13u32
    };
    code + 1
}

pub fn copy_reader(xs: Vec<Option<&u32>>, mut n: usize) -> u32 {
    let mut last = 0;
    while n != 0 {
        n -= 1;
        let item = xs[n];
        if let Some(value) = item {
            last = *value;
        }
    }
    last
}
