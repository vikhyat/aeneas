//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

fn invoke<'a, F: FnOnce() -> Option<&'a u32>>(f: F) -> Option<&'a u32> {
    f()
}

fn view(x: &u32) -> Option<&u32> {
    Some(x)
}

pub fn capture(x: &u32) -> Option<&u32> {
    invoke(move || view(x))
}
