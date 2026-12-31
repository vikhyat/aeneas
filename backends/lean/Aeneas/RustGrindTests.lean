module
public import Aeneas.RustGrind
@[expose] public section

section
open Aeneas Aeneas.Std alloc.vec Result

section
variable {α : Type} {x y z : α} {i j : Usize}

example {s t : Slice α} (h : s.update i x = ok t) (rd : t.index_usize i = ok y) :
    x = y := by
  open scoped RustCollections in grind

example {s t : Slice α} (h : s.update i x = ok t) (ne : i.val ≠ j.val)
    (a : s.index_usize j = ok y) (b : t.index_usize j = ok z) :
    y = z ∧ s.length = t.length := by
  open scoped RustCollections in grind

example {s : Slice α} (h : i.val ≥ s.length) (read : s.index_usize i = ok x) :
    False := by
  open scoped RustCollections in grind

example {s t : Vec α} (h : s.update i x = ok t) (rd : t.index_usize i = ok y) :
    x = y := by
  open scoped RustCollections in grind

example {s t : Vec α} (h : s.update i x = ok t) (ne : i.val ≠ j.val)
    (a : s.index_usize j = ok y) (b : t.index_usize j = ok z) :
    y = z ∧ s.length = t.length := by
  open scoped RustCollections in grind

example {s : Vec α} (h : i.val ≥ s.length) (read : s.index_usize i = ok x) :
    False := by
  open scoped RustCollections in grind

end
end

section
open Aeneas Aeneas.Std Result

structure Record where
  key : Nat
  value : Nat

open scoped Aeneas.RustOwnership

example (v : Slice Record) (i : Usize) (r : Record) (back : Record → Slice Record)
    (h : v.index_mut_usize i = ok (r,back)) (new : Nat) :
    v.index_usize i = ok r ∧ back {r with value := new} = v.set i ⟨r.key,new⟩ := by
  grind

example (v : alloc.vec.Vec Nat) (i : Usize) (p : Nat × (Nat → alloc.vec.Vec Nat))
    (h : v.index_mut_usize i = ok p) (new : Nat) :
    p.2 new = v.set i new := by
  grind

example (n : Usize) (v : Std.Array Nat n) (i : Usize) (x : Nat) (back : Nat → Std.Array Nat n)
    (h : v.index_mut_usize i = ok (x,back)) (new : Nat) :
    v.index_usize i = ok x ∧ back new = v.set i new := by
  grind

example (s t : Record) (l r : Record) (z : Option Nat) (p : Option Nat)
    (h : (core.mem.swap s t, core.option.Option.take z) = ((l,r),p,none)) :
    l.value = t.value ∧ r.key = s.key ∧ p = z := by
  grind

example (s t : Record) (p : Record × Record)
    (h : core.mem.replace s t = p) :
    p.1.key = s.key ∧ p.2.value = t.value := by
  grind

example (a b c d : Slice U32)
    (h : core.slice.Slice.copy_from_slice core.marker.CopyU32 a b = ok c)
    (k : core.slice.Slice.copy_from_slice core.marker.CopyU32 b c = ok d) :
    d = b := by
  grind
end

section
open Aeneas Aeneas.Std Result
open scoped Aeneas.RustOwnership Aeneas.RustCollections

example (s : Slice U32) (i j : Usize) (old new : U32) (back : U32 → Slice U32)
    (read : s.index_mut_usize i = ok (old, back)) (ne : i.val ≠ j.val) :
    (back new).val[j.val]? = s.val[j.val]? ∧
    (back new).val[i.val]? = some new ∧ s.val[i.val]? = some old := by
  grind

example (s : alloc.vec.Vec U32) (i j : Usize) (old new : U32)
    (back : U32 → alloc.vec.Vec U32)
    (read : s.index_mut_usize i = ok (old, back)) (ne : i.val ≠ j.val) :
    (back new).val[j.val]? = s.val[j.val]? ∧
    (back new).val[i.val]? = some new ∧ s.val[i.val]? = some old := by
  grind
end

section
open Aeneas Aeneas.Std Result
open scoped Aeneas.RustOwnership Aeneas.RustCollections

example (s : alloc.vec.Vec (Slice U32)) (i j k l : Usize)
    (row : Slice U32) (outer : Slice U32 → alloc.vec.Vec (Slice U32))
    (old new : U32) (inner : U32 → Slice U32)
    (a : s.index_mut_usize i = ok (row,outer))
    (b : row.index_mut_usize j = ok (old,inner))
    (r : i.val ≠ k.val) (c : j.val ≠ l.val) :
    (outer (inner new)).val[k.val]? = s.val[k.val]? ∧
    (outer (inner new)).val[i.val]? = some (inner new) ∧
    (inner new).val[l.val]? = row.val[l.val]? ∧
    (inner new).val[j.val]? = some new := by
  grind
end

section
open Aeneas Aeneas.Std Result
namespace Smoke

def choose (request : Result Bool) (left right : Result Nat) (strict : Bool)
    (cap : Nat) : Result (core.result.Result Nat Unit) := do
  let useLeft ← request
  let x ← if useLeft then left else right
  if strict then
    if x ≤ cap then ok (.Ok x) else ok (.Err ())
  else ok (.Ok x)

example (request : Result Bool) (left right : Result Nat) (strict : Bool)
    (cap x : Nat) (ran : choose request left right strict cap = ok (.Ok x)) :
    (request = ok true → left = ok x) ∧
    (request = ok false → right = ok x) ∧
    (strict = true → x ≤ cap) := by
  rust_grind ran [choose]

example (request : Result Bool) (left right : Result Nat) (strict : Bool)
    (cap : Nat) (ran : choose request left right strict cap = ok (.Err ())) :
    strict = true ∧ (∀ x, request = ok true → left = ok x → cap < x) := by
  rust_grind ran [choose]

end Smoke
end

section
open Aeneas Aeneas.Std Result
namespace Chain

def sequence (load : Nat → Result (Option Nat)) : Result (Option Nat × Option Nat × Option Nat × Option Nat × Option Nat × Option Nat × Option Nat × Option Nat × Option Nat × Option Nat) := do
  let a ← load 0
  let b ← load 1
  let c ← load 2
  let d ← load 3
  let e ← load 4
  let f ← load 5
  let g ← load 6
  let h ← load 7
  let i ← load 8
  let j ← load 9
  ok (a,b,c,d,e,f,g,h,i,j)

theorem middle (load : Nat → Result (Option Nat)) (a b c d e f g h i j : Option Nat)
    (ran : sequence load = ok (a,b,c,d,e,f,g,h,i,j)) : load 2 = ok c := by
  rust_grind ran [sequence]
#print axioms middle
end Chain
end

#print axioms Aeneas.RustOwnership.vec_loan
#print axioms Aeneas.RustCollections.slice_update

section
open Aeneas Aeneas.Std

example (i : Usize) : ∃ r, (i % 16#usize : Result Usize) = .ok r ∧ r.val < 16 := by
  rust_run (i % 16#usize : Result Usize) as eq with ⟨r, spec⟩
  exact ⟨r, eq, by omega⟩

example (xs : Slice U8) (i : Usize) (lt : i.val < xs.length) :
    ∃ y, xs.index_usize i = .ok y ∧ y = xs.val[i.val] := by
  rust_run (xs.index_usize i) as read with ⟨y, value⟩
  simpa [value] using read

example (_xs : Slice U8) (_i : Usize) : True := by
  fail_if_success rust_run (_xs.index_usize _i) as read with ⟨y, value⟩
  trivial

#print axioms Aeneas.of_checked_run
end
