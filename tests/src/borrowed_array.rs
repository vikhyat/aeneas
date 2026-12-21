//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub struct View<'a>(pub &'a u32);

pub fn singleton(x: &u32) -> Vec<View<'_>> {
    vec![View(x)]
}
