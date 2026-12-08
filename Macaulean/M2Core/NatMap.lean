/-!
# A persistent map with `Nat` keys

An AVL tree. The binder and the evaluator need maps that reduce in Lean's kernel:
the kernel computes `Nat.blt` and `Nat.beq` with GMP, and everything here is
structural recursion. (`Std.HashMap` depends on `USize` hashing and `Array`
indexing, which the kernel evaluates badly.)

Names are turned into keys by `nameKey`, which is injective, so a dictionary needs
no collision handling.
-/

namespace M2Core

inductive NatMap (α : Type) where
  | leaf
  | node (height : Nat) (left : NatMap α) (key : Nat) (value : α) (right : NatMap α)
  deriving Inhabited

namespace NatMap
variable {α : Type}

def empty : NatMap α := leaf

def height : NatMap α → Nat
  | leaf => 0
  | node h .. => h

private def mk (l : NatMap α) (k : Nat) (v : α) (r : NatMap α) : NatMap α :=
  node (Nat.max l.height r.height + 1) l k v r

/-- Rebuild a node whose subtrees differ in height by at most two. -/
private def balance (l : NatMap α) (k : Nat) (v : α) (r : NatMap α) : NatMap α :=
  if l.height > r.height + 1 then
    match l with
    | node _ ll lk lv lr =>
      if ll.height ≥ lr.height then mk ll lk lv (mk lr k v r)
      else
        match lr with
        | node _ a bk bv b => mk (mk ll lk lv a) bk bv (mk b k v r)
        | leaf => mk l k v r
    | leaf => mk l k v r
  else if r.height > l.height + 1 then
    match r with
    | node _ rl rk rv rr =>
      if rr.height ≥ rl.height then mk (mk l k v rl) rk rv rr
      else
        match rl with
        | node _ a bk bv b => mk (mk l k v a) bk bv (mk b rk rv rr)
        | leaf => mk l k v r
    | leaf => mk l k v r
  else mk l k v r

/-- Insert, replacing the value of an existing key. -/
def insert (key : Nat) (value : α) : NatMap α → NatMap α
  | leaf => node 1 leaf key value leaf
  | node h l k v r =>
    if Nat.blt key k then balance (l.insert key value) k v r
    else if Nat.blt k key then balance l k v (r.insert key value)
    else node h l key value r

def find? (key : Nat) : NatMap α → Option α
  | leaf => none
  | node _ l k v r =>
    if Nat.blt key k then l.find? key
    else if Nat.blt k key then r.find? key
    else some v

def contains (key : Nat) (m : NatMap α) : Bool := (m.find? key).isSome

/-- Apply `f` to the value at `key`, if there is one. -/
def modify (key : Nat) (f : α → α) : NatMap α → NatMap α
  | leaf => leaf
  | node h l k v r =>
    if Nat.blt key k then node h (l.modify key f) k v r
    else if Nat.blt k key then node h l k v (r.modify key f)
    else node h l k (f v) r

/-- The entries in increasing key order. -/
def toListAux : NatMap α → List (Nat × α) → List (Nat × α)
  | leaf, acc => acc
  | node _ l k v r, acc => l.toListAux ((k, v) :: r.toListAux acc)

def toList (m : NatMap α) : List (Nat × α) := m.toListAux []

def size : NatMap α → Nat
  | leaf => 0
  | node _ l _ _ r => l.size + r.size + 1

private def buildAux : Nat → Nat → List (Nat × α) → NatMap α × List (Nat × α)
  | 0, _, es => (leaf, es)
  | _, 0, es => (leaf, es)
  | fuel + 1, n + 1, es =>
    let nl := (n + 1) / 2
    let (l, es) := buildAux fuel nl es
    match es with
    | [] => (l, [])
    | (k, v) :: es =>
      let (r, es) := buildAux fuel (n - nl) es
      (mk l k v r, es)

/-- A balanced tree from `n` entries with strictly increasing keys, in linear
time: no comparisons, which keeps the boot dictionary cheap in the kernel. -/
def ofSorted (n : Nat) (entries : List (Nat × α)) : NatMap α :=
  (buildAux (n + 1) n entries).1

end NatMap

/-- The key of a name: its characters as digits in base `2^21`, each shifted by
one so that the encoding is injective. -/
def nameKey (name : String) : Nat :=
  name.toList.foldl (fun k c => k * 0x200000 + (c.toNat + 1)) 0

end M2Core
