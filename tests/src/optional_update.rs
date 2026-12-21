//@ [!lean] skip
//@ charon-args=--no-code-duplication
//@ [lean] aeneas-args=-filter-trait-methods -strict-joins

pub mod cell {
    pub enum Error {
        Empty,
    }
}

fn borrow(slot: &mut Option<u32>) -> Option<&mut u32> {
    match slot {
        Some(x) => Some(x),
        None => None,
    }
}

pub fn update(cell: &mut Option<u32>, value: u32) -> Result<(), cell::Error> {
    let slot = borrow(cell).ok_or(cell::Error::Empty)?;
    *slot = value;
    Ok(())
}

pub fn update_by_value(cell: Option<&mut u32>, value: u32) -> Result<(), cell::Error> {
    let slot = cell.ok_or(cell::Error::Empty)?;
    *slot = value;
    Ok(())
}

fn forward(cell: Option<&mut u32>) -> Option<&mut u32> {
    cell
}

pub fn update_then_fail(cell: Option<&mut u32>, value: u32) -> Result<(), cell::Error> {
    let slot = forward(cell).ok_or(cell::Error::Empty)?;
    *slot = value;
    Err(cell::Error::Empty)
}
