//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub fn search(mut n: usize, enabled: bool, tag: &str) -> bool {
    let mut seen = false;
    while n != 0 {
        if enabled && ["blue", "green", "red"].iter().any(|key| tag == *key) {
            seen = true;
        }
        n -= 1;
    }
    seen
}

pub enum Item {
    Name(&'static str),
    Empty,
}

pub fn insert(rows: &mut std::collections::HashMap<usize, Vec<Item>>, mut n: usize) {
    while n != 0 {
        n -= 1;
        rows.entry(n).or_default().push(Item::Empty);
    }
}
