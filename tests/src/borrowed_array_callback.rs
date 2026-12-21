//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub struct View<'a>(pub &'a u32);

fn invoke<'a, F: FnOnce() -> Vec<View<'a>>>(f: F) -> Vec<View<'a>> {
    f()
}

// Carry two borrowed elements through an array-to-slice cast and a callback.
// The repeated element checks that the first loan survives more than one use.
pub fn capture<'a>(x: &'a u32, y: &'a u32) -> Vec<View<'a>> {
    invoke(move || vec![View(x), View(y), View(x)])
}

// Only the first field changes. The views must survive the unrelated write.
pub fn publish<'a>(x: &'a u32, y: &'a u32, state: &mut (u32, u32)) -> Vec<View<'a>> {
    let views = capture(x, y);
    state.0 = *y;
    views
}
