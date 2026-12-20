//@ [!lean] skip

fn first(pair: &(u32, u32)) -> &u32 {
    &pair.0
}

fn apply<'a, F: FnOnce(&'a (u32, u32)) -> &'a u32>(pair: &'a (u32, u32), f: F) -> &'a u32 {
    f(pair)
}

pub fn project(pair: &(u32, u32)) -> &u32 {
    apply(pair, first)
}
