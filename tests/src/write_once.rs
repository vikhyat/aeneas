//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

fn run<F: FnOnce() -> Result<(), ()>>(f: F) -> Result<(), ()> {
    f()
}

pub fn write(x: &mut u32, v: u32, fail: bool) -> Result<(), ()> {
    run(move || {
        *x = v;
        if fail { Err(()) } else { Ok(()) }
    })
}
