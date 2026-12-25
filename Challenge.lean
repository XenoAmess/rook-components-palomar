module

public import Std

@[expose] public section

/-! Statements accompanying Jin Xu's Connected Components of Rook Equivalence Graphs. Positions use Fin n and start at zero. -/

-- Rook
namespace Rook
abbrev Word (n : Nat) := Fin n → Nat
variable {n : Nat}
def Legal (x : Word n) : Prop :=
  (∀ i, i.val = 0 → x i = 0) ∧
  ∀ i j, j.val = i.val + 1 → x j ≤ x i + 1
def layout (x : Word n) : Word n := fun i => x i / 2
def flipAt (i j k : Fin n) := if k = i then j else if k = j then i else k
def swap (x : Word n) (i j : Fin n) : Word n := fun k => x (flipAt i j k)
noncomputable def tally (p : Fin n → Prop) : Nat := by
  classical
  exact (List.finRange n).countP (fun i => decide (p i))
noncomputable def mult (x : Word n) (a : Nat) := tally (fun i => x i = a)
theorem mult_swap (x : Word n) (i j : Fin n) : mult (swap x i j) = mult x := by sorry
def Edge (x y : Word n) := Legal x ∧ Legal y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j
inductive Walk {α : Type} (E : α → α → Prop) (x : α) : α → Prop where
  | refl : Walk E x x
  | next {y z} : Walk E x y → E y z → Walk E x z
def permits (s : Word n) (i : Fin n) (a : Nat) :=
  a / 2 = s i ∧ (i.val = 0 → a = 0) ∧
  (∀ j : Fin n, i.val = j.val + 1 → a ≤ 2 * s j + 2) ∧
  (∀ j : Fin n, j.val = i.val + 1 → 2 * s j ≤ a + 1)
theorem box (s x : Word n) :
    (layout x = s ∧ Legal x) ↔ ∀ i, permits s i (x i) := by sorry
def demands (P : Fin n → Nat → Prop) (i : Fin n) (a : Nat) :=
  ∀ b, P i b → b = a
def capacity (P : Fin n → Nat → Prop) (c : Nat → Nat) :=
  (∀ i, ∃ a, P i a) ∧ ∀ a, tally (fun i => demands P i a) ≤ c a
theorem capacity_of {P : Fin n → Nat → Prop} {x : Word n}
    (h : ∀ i, P i (x i)) : capacity P (mult x) := by sorry
theorem repair (s : Word n) (P : Fin n → Nat → Prop)
    (sub : ∀ i a, P i a → permits s i a)
    (x : Word n) (hx : layout x = s) (lx : Legal x)
    (cap : capacity P (mult x)) :
    ∃ y, Walk Edge x y ∧ mult y = mult x ∧ ∀ k, P k (y k) := by sorry
theorem fibre {x y : Word n} (lx : Legal x) (ly : Legal y)
    (same : mult x = mult y) (key : layout x = layout y) : Walk Edge x y := by sorry
def joint (s : Word n) (i j k : Fin n) (a : Nat) :=
  permits s k a ∧ permits (swap s i j) (flipAt i j k) a
def Link (c : Nat → Nat) (s t : Word n) :=
  ∃ i j, s i ≠ s j ∧ t = swap s i j ∧ capacity (joint s i j) c
theorem joint_iff (s x : Word n) (i j : Fin n) :
    (∀ k, joint s i j k (x k)) ↔
      layout x = s ∧ Legal x ∧ Legal (swap x i j) := by sorry
theorem project {x y : Word n} (h : Walk Edge x y) :
    mult y = mult x ∧ Walk (Link (mult x)) (layout x) (layout y) := by sorry
theorem lift {x : Word n} {t : Word n} (lx : Legal x)
    (h : Walk (Link (mult x)) (layout x) t) :
    ∃ y, Walk Edge x y ∧ Legal y ∧ mult y = mult x ∧ layout y = t := by sorry
theorem components {x y : Word n} (lx : Legal x) (ly : Legal y) :
    Walk Edge x y ↔
    mult x = mult y ∧ Walk (Link (mult x)) (layout x) (layout y) := by sorry
end Rook

-- Cut
namespace Rook
variable {n : Nat} {x y : Word n} {k : Nat}
def UniqueAt (x : Word n) (k : Nat) (p : Fin n) :=
  x p = k ∧ ∀ i, x i = k → i = p
structure Boundary (x : Word n) (k : Nat) (p : Fin n) : Prop where
  uniq : UniqueAt x k p
  before : ∀ r : Fin n, r.val < p.val → x r < k
  after : ∃ q : Fin n, q.val = p.val + 1 ∧ x q = k + 1
theorem frozen {p : Fin n} (u : UniqueAt x k p) (l : Legal x)
    (gt : ∃ i, x i > k) (h : Walk Edge x y) : Boundary y k p := by sorry
theorem no_return {p a b : Fin n} (l : Legal x) (h : UniqueAt x k p)
    (pa : p.val < a.val) (ab : a.val ≤ b.val) (lo : x a < k) : x b < k := by sorry
def address (x : Word n) (s : Word n) : Prop := Walk (Link (mult x)) (layout x) s
theorem address_iff (lx : Legal x) (ly : Legal y) :
    Walk Edge x y ↔ mult x = mult y ∧ address x = address y := by sorry
end Rook

-- Tiles
namespace Rook.Tiles
abbrev Code := List Nat
def sig : Code → Code
  | [] => []
  | 0 :: t => sig t
  | 2 :: t => 1 :: 1 :: sig t
  | r :: t => r :: sig t
def holes (u : Code) := u.count 0
inductive Move : Code → Code → Prop where
  | slide (r : Nat) (u : Code) : Move (0 :: r :: u) (r :: 0 :: u)
  | split (u : Code) : Move (2 :: u) (1 :: 1 :: u)
  | rev {u v} : Move u v → Move v u
  | keep (r : Nat) {u v} : Move u v → Move (r :: u) (r :: v)
theorem invariant {u v : Code} (e : Move u v) : sig u = sig v ∧ holes u = holes v := by sorry
theorem norm (u : Code) : Walk Move u (sig u ++ List.replicate (holes u) 0) := by sorry
theorem tiles_iff {u v : Code} :
    Walk Move u v ↔ sig u = sig v ∧ holes u = holes v := by sorry
def width : Code → Nat
  | [] => 0
  | r :: u => max r 1 + width u
theorem mass (u : Code) : width u = (sig u).sum + holes u := by sorry
theorem fixed_width {u v : Code} (h : width u = width v) :
    Walk Move u v ↔ sig u = sig v := by sorry
end Rook.Tiles

-- Tail
namespace Rook.Tail
variable {n : Nat}
def down (t : Word n) := ∀ i j : Fin n, i.val < j.val → t j ≤ t i
def put (t : Word n) (i : Fin n) (a : Nat) : Word n := fun j => if j = i then a else t j
def Trade (lo hi : Nat) (p q : Nat × Word n) : Prop :=
  down p.2 ∧ down q.2 ∧ lo ≤ p.1 ∧ p.1 ≤ hi ∧ lo ≤ q.1 ∧ q.1 ≤ hi ∧
  ∃ i, p.1 ≠ p.2 i ∧ q.1 = p.2 i ∧ q.2 = put p.2 i p.1
theorem trade_to {t : Word n} (s : down t) {lo hi a w : Nat}
    (al : lo ≤ a) (au : a ≤ hi) (wl : lo ≤ w) (wu : w ≤ hi)
    (h : ∃ k, t k = w) :
    ∃ u, down u ∧ Walk (Trade lo hi) (a,t) (w,u) := by sorry
end Rook.Tail

-- Examples
namespace Rook.Examples
variable {n : Nat}
def v00112234 : Word 8 := [0,0,1,1,2,2,3,4].get
def v01012234 : Word 8 := [0,1,0,1,2,2,3,4].get
def v00121234 : Word 8 := [0,0,1,2,1,2,3,4].get
def rest0 : List (Word 8) := [v00121234, v01012234]
theorem exact0 : (v00112234 :: rest0).Nodup ∧
    ∀ x, Walk Edge v00112234 x ↔ x ∈ v00112234 :: rest0 := by sorry
def v00112342 : Word 8 := [0,0,1,1,2,3,4,2].get
def v01012342 : Word 8 := [0,1,0,1,2,3,4,2].get
def v00122341 : Word 8 := [0,0,1,2,2,3,4,1].get
def v01212340 : Word 8 := [0,1,2,1,2,3,4,0].get
def v01122340 : Word 8 := [0,1,1,2,2,3,4,0].get
def rest1 : List (Word 8) := [v01122340, v01212340, v00122341, v01012342]
theorem exact1 : (v00112342 :: rest1).Nodup ∧
    ∀ x, Walk Edge v00112342 x ↔ x ∈ v00112342 :: rest1 := by sorry
def v00123412 : Word 8 := [0,0,1,2,3,4,1,2].get
def v00123421 : Word 8 := [0,0,1,2,3,4,2,1].get
def v01123420 : Word 8 := [0,1,1,2,3,4,2,0].get
def v01223410 : Word 8 := [0,1,2,2,3,4,1,0].get
def v01223401 : Word 8 := [0,1,2,2,3,4,0,1].get
def rest2 : List (Word 8) := [v01223401, v01223410, v01123420, v00123421]
theorem exact2 : (v00123412 :: rest2).Nodup ∧
    ∀ x, Walk Edge v00123412 x ↔ x ∈ v00123412 :: rest2 := by sorry
def v01201234 : Word 8 := [0,1,2,0,1,2,3,4].get
def rest3 : List (Word 8) := []
theorem exact3 : (v01201234 :: rest3).Nodup ∧
    ∀ x, Walk Edge v01201234 x ↔ x ∈ v01201234 :: rest3 := by sorry
def v01234012 : Word 8 := [0,1,2,3,4,0,1,2].get
def v01234210 : Word 8 := [0,1,2,3,4,2,1,0].get
def v01234120 : Word 8 := [0,1,2,3,4,1,2,0].get
def v01234201 : Word 8 := [0,1,2,3,4,2,0,1].get
def rest4 : List (Word 8) := [v01234201, v01234120, v01234210]
theorem exact4 : (v01234012 :: rest4).Nodup ∧
    ∀ x, Walk Edge v01234012 x ↔ x ∈ v01234012 :: rest4 := by sorry
def v012201234 : Word 9 := [0,1,2,2,0,1,2,3,4].get
def rest5 : List (Word 9) := []
theorem exact5 : (v012201234 :: rest5).Nodup ∧
    ∀ x, Walk Edge v012201234 x ↔ x ∈ v012201234 :: rest5 := by sorry
def v012012234 : Word 9 := [0,1,2,0,1,2,2,3,4].get
def rest6 : List (Word 9) := []
theorem exact6 : (v012012234 :: rest6).Nodup ∧
    ∀ x, Walk Edge v012012234 x ↔ x ∈ v012012234 :: rest6 := by sorry
def trap : Word 13 := [0,1,2,3,3,4,1,2,0,1,2,3,4].get
def admissiblePair (i j : Fin 13) : Prop :=
  i.val < j.val ∧ trap i ≠ trap j ∧ Legal (swap trap i j) ∧ swap trap i j 12 = 4
theorem trap_moves :
    Legal trap ∧ trap 12 = 4 ∧ trap 5 > trap 6 ∧
    (∀ k : Fin 3, (List.finRange 13).countP (fun i => trap i == k.val+1) = 3) ∧
    ∀ i j, admissiblePair i j ↔ (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 7) := by sorry
end Rook.Examples

-- Barrier
namespace Rook.Barrier
variable {n k : Nat} {x y : Word n} {p q : Fin n}
def Rise (x : Word n) : Prop :=
  ∀ a b, b.val = a.val + 1 → x b ≤ x a + 1
structure Admissible (k : Nat) (p q : Fin n) (x : Word n) : Prop where
  rise : Rise x
  left : ∀ a, a.val = 0 → x a < k
  right : ∀ b, b.val + 1 = n → k < x b
  two : ∀ i j r, i ≠ j → x i = k → x j = k → x r = k → r = i ∨ r = j
  lows : tally (fun i : Fin n => i.val < p.val) < tally (fun i => x i < k)
  highs : tally (fun i : Fin n => q.val < i.val) < tally (fun i => k < x i)
structure Move (k : Nat) (p q : Fin n) (x y : Word n) : Prop where
  src : Admissible k p q x
  dst : Admissible k p q y
  up : ∀ i j, x i < y i → x j < y j → i = j
  down : ∀ i j, y i < x i → y j < x j → i = j
theorem cross (r : Rise x) {a b : Fin n} (lt : a.val < b.val)
    (lo : x a < k) (hi : k < x b) :
    ∃ t, a.val < t.val ∧ t.val < b.val ∧ x t = k := by sorry
theorem pin (e : Move k p q x y) {a b t : Fin n} (lo : x a < k)
    (hi : k < x b) (atval : x t = k) (l : a.val < t.val) (r : t.val < b.val)
    (unique : ∀ i, a.val < i.val → i.val < b.val → x i = k → i = t) :
    y t = k := by sorry
theorem step (e : Move k p q x y) (lt : p.val < q.val)
    (hp : x p = k) (hq : x q = k) : y p = k ∧ y q = k := by sorry
theorem frozen (lt : p.val < q.val) (hp : x p = k) (hq : x q = k)
    (walk : Walk (Move k p q) x y) : y p = k ∧ y q = k := by sorry
end Rook.Barrier

-- Short
namespace Rook.Short
open Barrier
variable {n : Nat} {x y : Word n} {a b i j : Fin n}
def Stuck (x : Word n) : Prop :=
  ∀ i j, i.val < j.val → x j < x i → Rise (swap x i j) → False
theorem trade (rx : Rise x) (lt : i.val < j.val) (gt : x j < x i)
    (leave : ∀ t : Fin n, t.val = i.val+1 → t ≠ j → x t ≤ x j+1)
    (enter : ∀ t : Fin n, j.val = t.val+1 → t ≠ i → x i ≤ x t+1)
    (adj : j.val = i.val+1 → x i ≤ x j+1) : Rise (swap x i j) := by sorry
structure Sink (x : Word n) : Prop where
  bound : ∀ i, x i ≤ 3
  gap : ∀ i j, j.val = i.val+1 → x i ≠ x j+1
  pair : ∀ i u v j : Fin n, u.val = i.val+1 → j.val = v.val+1 → i.val < v.val →
    x j < x i → x u ≤ x j+1 → x i ≤ x v+1 → False
def Flat (x : Word n) (k : Nat) :=
  ∃ u v : Fin n, v.val = u.val+1 ∧ x u = k ∧ x v = k
def CrossedTwice (x : Word n) : Prop :=
  ∃ (k : Nat) (p q : Fin n), p.val < q.val ∧ x p = k ∧ x q = k ∧
    (∀ t, x t = k → t = p ∨ t = q) ∧
    ∃ a b : Fin n, b.val = a.val+1 ∧ x b < k ∧ k < x a
theorem stuck_crossed (bound : ∀ i, x i ≤ 3) (l : Legal x)
    (last : ∀ i j, j.val+1 = n → x i ≤ x j)
    (s : Stuck x) (ab : b.val = a.val+1) (drop : x b < x a) : CrossedTwice x := by sorry
structure Slice (M : Nat) (x : Word n) : Prop where
  legal : Legal x
  bound : ∀ i, x i ≤ M
  last : ∀ i, i.val+1 = n → x i = M
def Locked (x : Word n) : Prop :=
  ∃ (k : Nat) (p q : Fin n), p.val < q.val ∧ x p = k ∧ x q = k ∧ Admissible k p q x
variable {M : Nat}
theorem locked_of_crossed (s : Slice M x) (c : CrossedTwice x) : Locked x := by sorry
theorem locked_swap (s : Slice M x) (t : Slice M (swap x i j))
    (h : Locked x) : Locked (swap x i j) := by sorry
theorem crossed_of_locked (h : Locked x) : CrossedTwice x := by sorry
def Transfer (M : Nat) (x y : Word n) := Slice M x ∧ Slice M y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j
theorem sort (small : M ≤ 3) (s : Slice M x) (free : ¬ CrossedTwice x) :
    ∃ y, Walk (Transfer M) x y ∧ ∀ a b, b.val = a.val+1 → y a ≤ y b := by sorry
end Rook.Short
