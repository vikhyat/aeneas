//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub fn mixed(mut count: u32, stop: bool, take: bool) -> u32 {
    let mut out = 0;
    while count != 0 {
        count -= 1;
        let x;
        if take {
            if stop {
                break;
            }
            x = 2;
        } else {
            x = 3;
        }
        out = x + 5;
    }
    out
}

// Evaluating the argument reserves the mutable receiver. An early exit
// must abandon that reservation without applying the push.
pub fn append(xs: &mut Vec<u32>, mut n: u32, take: bool, stop: bool) {
    while n != 0 {
        n -= 1;
        xs.push(if take {
            if stop {
                break;
            }
            10
        } else {
            20
        });
    }
}

pub fn skip_append(xs: &mut Vec<u32>, mut n: u32, skip: bool, take: bool) {
    while n != 0 {
        n -= 1;
        xs.push(if take {
            if skip {
                continue;
            }
            10
        } else {
            20
        });
    }
}
