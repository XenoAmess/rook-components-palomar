module
public import Std
@[expose] public section
/-! Statements accompanying Jin Xu's Connected Components of Rook Equivalence Graphs. Positions use Fin n and start at zero. -/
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
theorem box (s x : Word n) : (layout x = s ∧ Legal x) ↔ ∀ i, permits s i (x i) := by sorry
def demands (P : Fin n → Nat → Prop) (i : Fin n) (a : Nat) :=
  ∀ b, P i b → b = a
def capacity (P : Fin n → Nat → Prop) (c : Nat → Nat) :=
  (∀ i, ∃ a, P i a) ∧ ∀ a, tally (fun i => demands P i a) ≤ c a
theorem capacity_of {P : Fin n → Nat → Prop} {x : Word n} (h : ∀ i, P i (x i)) : capacity P (mult x) := by sorry
theorem repair (s : Word n) (P : Fin n → Nat → Prop) (sub : ∀ i a, P i a → permits s i a) (x : Word n) (hx : layout x = s) (lx : Legal x) (cap : capacity P (mult x)) : ∃ y, Walk Edge x y ∧ mult y = mult x ∧ ∀ k, P k (y k) := by sorry
theorem fibre {x y : Word n} (lx : Legal x) (ly : Legal y) (same : mult x = mult y) (key : layout x = layout y) : Walk Edge x y := by sorry
def joint (s : Word n) (i j k : Fin n) (a : Nat) :=
  permits s k a ∧ permits (swap s i j) (flipAt i j k) a
def Link (c : Nat → Nat) (s t : Word n) :=
  ∃ i j, s i ≠ s j ∧ t = swap s i j ∧ capacity (joint s i j) c
theorem joint_iff (s x : Word n) (i j : Fin n) : (∀ k, joint s i j k (x k)) ↔ layout x = s ∧ Legal x ∧ Legal (swap x i j) := by sorry
theorem project {x y : Word n} (h : Walk Edge x y) : mult y = mult x ∧ Walk (Link (mult x)) (layout x) (layout y) := by sorry
theorem lift {x : Word n} {t : Word n} (lx : Legal x) (h : Walk (Link (mult x)) (layout x) t) : ∃ y, Walk Edge x y ∧ Legal y ∧ mult y = mult x ∧ layout y = t := by sorry
theorem components {x y : Word n} (lx : Legal x) (ly : Legal y) : Walk Edge x y ↔ mult x = mult y ∧ Walk (Link (mult x)) (layout x) (layout y) := by sorry
end Rook
namespace Rook
variable {n : Nat} {x y : Word n} {k : Nat}
def UniqueAt (x : Word n) (k : Nat) (p : Fin n) :=
  x p = k ∧ ∀ i, x i = k → i = p
structure Boundary (x : Word n) (k : Nat) (p : Fin n) : Prop where
  uniq : UniqueAt x k p
  before : ∀ r : Fin n, r.val < p.val → x r < k
  after : ∃ q : Fin n, q.val = p.val + 1 ∧ x q = k + 1
theorem frozen {p : Fin n} (u : UniqueAt x k p) (l : Legal x) (gt : ∃ i, x i > k) (h : Walk Edge x y) : Boundary y k p := by sorry
theorem no_return {p a b : Fin n} (l : Legal x) (h : UniqueAt x k p) (pa : p.val < a.val) (ab : a.val ≤ b.val) (lo : x a < k) : x b < k := by sorry
def address (x : Word n) (s : Word n) : Prop := Walk (Link (mult x)) (layout x) s
theorem address_iff (lx : Legal x) (ly : Legal y) : Walk Edge x y ↔ mult x = mult y ∧ address x = address y := by sorry
end Rook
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
theorem tiles_iff {u v : Code} : Walk Move u v ↔ sig u = sig v ∧ holes u = holes v := by sorry
def width : Code → Nat
  | [] => 0
  | r :: u => max r 1 + width u
theorem mass (u : Code) : width u = (sig u).sum + holes u := by sorry
theorem fixed_width {u v : Code} (h : width u = width v) : Walk Move u v ↔ sig u = sig v := by sorry
end Rook.Tiles
namespace Rook.Tail
variable {n : Nat}
def down (t : Word n) := ∀ i j : Fin n, i.val < j.val → t j ≤ t i
def put (t : Word n) (i : Fin n) (a : Nat) : Word n := fun j => if j = i then a else t j
def Trade (lo hi : Nat) (p q : Nat × Word n) : Prop :=
  down p.2 ∧ down q.2 ∧ lo ≤ p.1 ∧ p.1 ≤ hi ∧ lo ≤ q.1 ∧ q.1 ≤ hi ∧
  ∃ i, p.1 ≠ p.2 i ∧ q.1 = p.2 i ∧ q.2 = put p.2 i p.1
theorem trade_to {t : Word n} (s : down t) {lo hi a w : Nat} (al : lo ≤ a) (au : a ≤ hi) (wl : lo ≤ w) (wu : w ≤ hi) (h : ∃ k, t k = w) : ∃ u, down u ∧ Walk (Trade lo hi) (a,t) (w,u) := by sorry
end Rook.Tail
namespace Rook.Examples
variable {n : Nat}
def v00112234 : Word 8 := [0,0,1,1,2,2,3,4].get
def v01012234 : Word 8 := [0,1,0,1,2,2,3,4].get
def v00121234 : Word 8 := [0,0,1,2,1,2,3,4].get
def rest0 : List (Word 8) := [v00121234, v01012234]
theorem exact0 : (v00112234 :: rest0).Nodup ∧ ∀ x, Walk Edge v00112234 x ↔ x ∈ v00112234 :: rest0 := by sorry
def v00112342 : Word 8 := [0,0,1,1,2,3,4,2].get
def v01012342 : Word 8 := [0,1,0,1,2,3,4,2].get
def v00122341 : Word 8 := [0,0,1,2,2,3,4,1].get
def v01212340 : Word 8 := [0,1,2,1,2,3,4,0].get
def v01122340 : Word 8 := [0,1,1,2,2,3,4,0].get
def rest1 : List (Word 8) := [v01122340, v01212340, v00122341, v01012342]
theorem exact1 : (v00112342 :: rest1).Nodup ∧ ∀ x, Walk Edge v00112342 x ↔ x ∈ v00112342 :: rest1 := by sorry
def v00123412 : Word 8 := [0,0,1,2,3,4,1,2].get
def v00123421 : Word 8 := [0,0,1,2,3,4,2,1].get
def v01123420 : Word 8 := [0,1,1,2,3,4,2,0].get
def v01223410 : Word 8 := [0,1,2,2,3,4,1,0].get
def v01223401 : Word 8 := [0,1,2,2,3,4,0,1].get
def rest2 : List (Word 8) := [v01223401, v01223410, v01123420, v00123421]
theorem exact2 : (v00123412 :: rest2).Nodup ∧ ∀ x, Walk Edge v00123412 x ↔ x ∈ v00123412 :: rest2 := by sorry
def v01201234 : Word 8 := [0,1,2,0,1,2,3,4].get
def rest3 : List (Word 8) := []
theorem exact3 : (v01201234 :: rest3).Nodup ∧ ∀ x, Walk Edge v01201234 x ↔ x ∈ v01201234 :: rest3 := by sorry
def v01234012 : Word 8 := [0,1,2,3,4,0,1,2].get
def v01234210 : Word 8 := [0,1,2,3,4,2,1,0].get
def v01234120 : Word 8 := [0,1,2,3,4,1,2,0].get
def v01234201 : Word 8 := [0,1,2,3,4,2,0,1].get
def rest4 : List (Word 8) := [v01234201, v01234120, v01234210]
theorem exact4 : (v01234012 :: rest4).Nodup ∧ ∀ x, Walk Edge v01234012 x ↔ x ∈ v01234012 :: rest4 := by sorry
def v012201234 : Word 9 := [0,1,2,2,0,1,2,3,4].get
def rest5 : List (Word 9) := []
theorem exact5 : (v012201234 :: rest5).Nodup ∧ ∀ x, Walk Edge v012201234 x ↔ x ∈ v012201234 :: rest5 := by sorry
def v012012234 : Word 9 := [0,1,2,0,1,2,2,3,4].get
def rest6 : List (Word 9) := []
theorem exact6 : (v012012234 :: rest6).Nodup ∧ ∀ x, Walk Edge v012012234 x ↔ x ∈ v012012234 :: rest6 := by sorry
def trap : Word 13 := [0,1,2,3,3,4,1,2,0,1,2,3,4].get
def admissiblePair (i j : Fin 13) : Prop :=
  i.val < j.val ∧ trap i ≠ trap j ∧ Legal (swap trap i j) ∧ swap trap i j 12 = 4
theorem trap_moves : Legal trap ∧ trap 12 = 4 ∧ trap 5 > trap 6 ∧ (∀ k : Fin 3, (List.finRange 13).countP (fun i => trap i == k.val+1) = 3) ∧ ∀ i j, admissiblePair i j ↔ (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 7) := by sorry
end Rook.Examples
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
theorem cross (r : Rise x) {a b : Fin n} (lt : a.val < b.val) (lo : x a < k) (hi : k < x b) : ∃ t, a.val < t.val ∧ t.val < b.val ∧ x t = k := by sorry
theorem pin (e : Move k p q x y) {a b t : Fin n} (lo : x a < k) (hi : k < x b) (atval : x t = k) (l : a.val < t.val) (r : t.val < b.val) (unique : ∀ i, a.val < i.val → i.val < b.val → x i = k → i = t) : y t = k := by sorry
theorem step (e : Move k p q x y) (lt : p.val < q.val) (hp : x p = k) (hq : x q = k) : y p = k ∧ y q = k := by sorry
theorem frozen (lt : p.val < q.val) (hp : x p = k) (hq : x q = k) (walk : Walk (Move k p q) x y) : y p = k ∧ y q = k := by sorry
end Rook.Barrier
namespace Rook.Short
open Barrier
variable {n : Nat} {x y : Word n} {a b i j : Fin n}
def Stuck (x : Word n) : Prop :=
  ∀ i j, i.val < j.val → x j < x i → Rise (swap x i j) → False
theorem trade (rx : Rise x) (lt : i.val < j.val) (gt : x j < x i) (leave : ∀ t : Fin n, t.val = i.val+1 → t ≠ j → x t ≤ x j+1) (enter : ∀ t : Fin n, j.val = t.val+1 → t ≠ i → x i ≤ x t+1) (adj : j.val = i.val+1 → x i ≤ x j+1) : Rise (swap x i j) := by sorry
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
theorem stuck_crossed (bound : ∀ i, x i ≤ 3) (l : Legal x) (last : ∀ i j, j.val+1 = n → x i ≤ x j) (s : Stuck x) (ab : b.val = a.val+1) (drop : x b < x a) : CrossedTwice x := by sorry
structure Slice (M : Nat) (x : Word n) : Prop where
  legal : Legal x
  bound : ∀ i, x i ≤ M
  last : ∀ i, i.val+1 = n → x i = M
def Locked (x : Word n) : Prop :=
  ∃ (k : Nat) (p q : Fin n), p.val < q.val ∧ x p = k ∧ x q = k ∧ Admissible k p q x
variable {M : Nat}
theorem locked_of_crossed (s : Slice M x) (c : CrossedTwice x) : Locked x := by sorry
theorem locked_swap (s : Slice M x) (t : Slice M (swap x i j)) (h : Locked x) : Locked (swap x i j) := by sorry
theorem crossed_of_locked (h : Locked x) : CrossedTwice x := by sorry
def Transfer (M : Nat) (x y : Word n) := Slice M x ∧ Slice M y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j
theorem sort (small : M ≤ 3) (s : Slice M x) (free : ¬ CrossedTwice x) : ∃ y, Walk (Transfer M) x y ∧ ∀ a b, b.val = a.val+1 → y a ≤ y b := by sorry
end Rook.Short
namespace Rook
namespace Finite
variable {α β : Type}
def Lists (P : α → Prop) (l : List α) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ P x
def Size (P : α → Prop) (s : Nat) : Prop :=
  ∃ l, Lists P l ∧ l.length = s
def allWords : (n : Nat) → Nat → List (Word n)
  | 0, _ => [fun i => Fin.elim0 i]
  | n+1,b => (List.range b).flatMap fun a =>
      (allWords n b).map fun t => Fin.cases (motive := fun _ => Nat) a t
end Finite
variable {n : Nat} {x y s t : Word n}
open Finite
def Least (P : Word n → Prop) (s : Word n) :=
  P s ∧ ∀ i : Fin n, ∀ t, P t → (∀ j : Fin n, j.val < i.val → s j = t j) → s i ≤ t i
theorem least_exists (x : Word n) : ∃ s, Least (address x) s := by sorry
theorem Least.unique {P : Word n → Prop} (hs : Least P s) (ht : Least P t) : s = t := by sorry
theorem least_iff (lx : Legal x) (ly : Legal y) (hc : mult x = mult y) (p : Least (address x) s) (q : Least (address y) t) : Walk Edge x y ↔ s = t := by sorry
def Fills (x s z : Word n) := Legal z ∧ mult z = mult x ∧ layout z = s
theorem order_fibres (l : Legal x) : ∃ (keys : List (Word n)) (w : Word n → Nat), Lists (address x) keys ∧ (∀ s, Size (Fills x s) (w s)) ∧ Size (Walk Edge x) (keys.map w).sum := by sorry
end Rook
namespace Rook.Finite
variable {α β : Type} {m n : Nat} {P : α → Prop} {Q : β → Prop}
def choose : Nat → Nat → Nat
  | 0,k => if k = 0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 => choose n k + choose n (k+1)
variable {A : Fin n → Prop}
def SubsetOfSize (A : Fin n → Prop) (k : Nat) (S : Fin n → Prop) :=
  (∀ i, S i → A i) ∧ tally S = k
theorem subsets (A : Fin n → Prop) (k : Nat) : Size (SubsetOfSize A k) (choose (tally A) k) := by sorry
end Rook.Finite
namespace Rook.Finite
variable {α : Type}
def Rows (A : Nat → α → Prop) (defaultValue : α) (keys : List Nat) (z : Nat → α) :=
  (∀ k ∈ keys, A k (z k)) ∧ ∀ k, k ∉ keys → z k = defaultValue
theorem product_rows (A : Nat → α → Prop) (d : α) (w : Nat → Nat) (W : ∀ i, Size (A i) (w i)) (keys : List Nat) (nd : keys.Nodup) : Size (Rows A d keys) (keys.map w).prod := by sorry
end Rook.Finite
namespace Rook.Pairs
open Finite
variable {n : Nat} {x s z y : Word n} {k : Nat} {i : Fin n}
structure Valid (x s : Word n) : Prop where
  totals : ∀ k, mult s k = mult x (2*k) + mult x (2*k+1)
  caps : capacity (permits s) (mult x)
def Free (s : Word n) (k : Nat) (i : Fin n) :=
  s i = k ∧ permits s i (2*k) ∧ permits s i (2*k+1)
noncomputable def need (x s : Word n) (k : Nat) :=
  mult x (2*k) - tally (fun i => demands (permits s) i (2*k))
def Row (x s : Word n) (k : Nat) := SubsetOfSize (Free s k) (need x s k)
def Selection (x s : Word n) (r : Nat → Fin n → Prop) := ∀ k, Row x s k (r k)
def pick (s z : Word n) (k : Nat) (i : Fin n) := Free s k i ∧ z i = 2*k
open Classical in
noncomputable def word (s : Word n) (r : Nat → Fin n → Prop) : Word n :=
  fun i => if demands (permits s) i (2*s i) ∨ r (s i) i then 2*s i else 2*s i+1
theorem enough (v : Valid x s) (k : Nat) : need x s k ≤ tally (Free s k) := by sorry
theorem select (v : Valid x s) (h : Fills x s z) : Selection x s (pick s z) := by sorry
theorem unpack (h : Fills x s z) : word s (pick s z) = z := by sorry
variable {r : Nat → Fin n → Prop}
theorem pack (a : Selection x s r) : pick s (word s r) = r := by sorry
theorem fill (v : Valid x s) (a : Selection x s r) : Fills x s (word s r) := by sorry
noncomputable def weight (x s : Word n) (k : Nat) :=
  choose (tally (Free s k)) (need x s k)
theorem free_slots (v : Valid x s) (k : Nat) : tally (Free s k) = mult s k - tally (fun i => demands (permits s) i (2*k)) - tally (fun i => demands (permits s) i (2*k+1)) := by sorry
theorem count (v : Valid x s) (keys : List Nat) (nd : keys.Nodup) (cover : ∀ i, s i ∈ keys) : Size (Fills x s) (keys.map (weight x s)).prod := by sorry
theorem criterion : Valid x s ↔ ∃ z, Fills x s z := by sorry
def Exchange (r t : Nat → Fin n → Prop) :=
  ∃ k i j, r k i ∧ ¬ t k i ∧ ¬ r k j ∧ t k j ∧
    ∀ a u, (a ≠ k ∨ (u ≠ i ∧ u ≠ j)) → (r a u ↔ t a u)
theorem edges (f : Fills x s z) (g : Fills x s y) : Edge z y ↔ Exchange (pick s z) (pick s y) := by sorry
end Rook.Pairs
namespace Rook.Local
open Short Finite
variable {n M a b : Nat} {x y z : Word n}
structure Vertex (M : Nat) (c : Nat → Nat) (x : Word n) : Prop where
  nonempty : 0 < n
  slice : Slice M x
  fits : ∀ i, i ≤ M → mult x i ≤ c i
def Edit (x y : Word n) :=
  (∃ i j, y = swap x i j) ∨ (∃ i, ∀ t, t ≠ i → y t = x t)
def Step (M : Nat) (c : Nat → Nat) (x y : Word n) :=
  Vertex M c x ∧ Vertex M c y ∧ x ≠ y ∧ Edit x y
variable {c : Nat → Nat}
theorem sorted (v : Vertex M c x) (small : M ≤ 3) (free : ¬ CrossedTwice x) : ∃ y, Vertex M c y ∧ Walk (Step M c) x y ∧ mult y = mult x ∧ ∀ i j, i.val ≤ j.val → y i ≤ y j := by sorry
def binary (n k : Nat) : Word n := fun i => if i.val < k then 0 else 1
theorem two_connected (v : Vertex 1 c x) (w : Vertex 1 c y) : Walk (Step 1 c) x y := by sorry
theorem one_connected (v : Vertex 0 c x) (w : Vertex 0 c y) : Walk (Step 0 c) x y := by sorry
def Lengths (M : Nat) (c : Nat → Nat) (n : Nat) := ∃ x : Word n, Vertex M c x
theorem two_lengths (a : 2 ≤ c 0) (b : 2 ≤ c 1) : Size (Lengths 1 c) (1 + (c 0 - 1) + (c 1 - 1)) := by sorry
theorem one_lengths (a : 2 ≤ c 0) : Size (Lengths 0 c) (1 + (c 0 - 1)) := by sorry
end Rook.Local
namespace Rook.Tiles
open Finite
def Allowed (u : Code) := ∀ r ∈ u, r = 1 ∨ 3 ≤ r
def Signature (d : Nat) (u : Code) := Allowed u ∧ u.sum ≤ d
def Large (d : Nat) (u : Code) := Signature d u ∧ ∃ a t, u = a::t ∧ 3 ≤ a
def bump : Code → Code
  | [] => []
  | a::t => (a+1)::t
noncomputable def number (d : Nat) : Nat := by
  classical
  exact if h : ∃ b, Size (Signature d) b then Classical.choose h else 0
theorem coefficients : number 0 = 1 ∧ number 1 = 2 ∧ number 2 = 3 ∧ ∀ d, number (d+3) + number (d+1) = 2 * number (d+2) + number d := by sorry
end Rook.Tiles
namespace Rook.Tiles
open Finite
def Steps (q d : Nat) : Code → Prop
  | [] => q = d
  | a::u => a ≤ q ∧ a < d ∧ Steps (a+1) d u
def Double (q d : Nat) (u : Code) :=
  q ≤ d ∧ Steps q d u ∧ (∀ i ∈ u, q ≤ i) ∧ ∀ i, u.count i ≤ 2
def hit (q i : Nat) := if i < q then 1 else 0
def drops (q : Nat) : Code → List (Nat × Nat)
  | [] => []
  | a::u => if a < q then (a,q)::drops (a+1) u else drops (a+1) u
def cover (i : Nat) (b : Nat × Nat) := decide (b.1 ≤ i ∧ i < b.2)
variable {q d i a b : Nat} {u v : Code}
theorem conservation (h : Double q d u) (lo : q ≤ i) (hi : i < d) : u.count i = 1 + (drops q u).countP (cover i) ∧ (drops q u).countP (cover i) ≤ 1 := by sorry
def emit (q : Nat) : Code → Code
  | [] => []
  | 0::t => q::emit (q+1) t
  | (r+1)::t => List.range' q (r+1) ++ List.range' q (r+1) ++ emit (q+(r+1)) t
theorem forward_word (q : Nat) (t : Code) : Double q (q+width t) (emit q t) := by sorry
theorem decompose (s : Double q d u) : ∃ t, emit q t = u ∧ q + width t = d := by sorry
theorem drops_tile (q r : Nat) (u : Code) : drops q (emit q ((r+1)::u)) = (q,q+(r+1)) :: drops (q+(r+1)) (emit (q+(r+1)) u) := by sorry
theorem drops_zero (q : Nat) (u : Code) : drops q (emit q (0::u)) = drops (q+1) (emit (q+1) u) := by sorry
theorem drops_unique (wu : width u = width v) (e : drops q (emit q u) = drops q (emit q v)) : u = v := by sorry
def part (b : Nat × Nat) : Code :=
  if b.2-b.1=2 then [1,1] else [b.2-b.1]
def scan (q : Nat) (u : Code) := (drops q u).flatMap part
theorem scan_emit (q : Nat) (u : Code) : scan q (emit q u) = sig u := by sorry
end Rook.Tiles
namespace Rook.Tiles
open Finite
inductive Raw : Code → Code → Prop where
  | change {x y : Nat} (h : x ≠ y) (t : Code) : Raw (x::t) (y::t)
  | swap {x y : Nat} (h : x ≠ y) (m t : Code) :
      Raw (x::(m++y::t)) (y::(m++x::t))
  | keep (a : Nat) {u v} : Raw u v → Raw (a::u) (a::v)
def Edit (d : Nat) (u v : Code) := Double 0 d u ∧ Double 0 d v ∧ Raw u v
def Good (q d : Nat) (u : Code) :=
  Steps q d u ∧ ∀ i, u.count i + hit q i ≤ 2
variable {q d x y a b : Nat} {u v m t : Code}
abbrev Events := List (Nat × Nat)
inductive Step : Events → Events → Prop where
  | shift (y x : Nat) (lt : y < x) (l : Events) :
      Step ((y+1,x+1)::l) ((y,x)::l)
  | bisect (y : Nat) (l : Events) :
      Step ((y,y+2)::l) ((y,y+1)::(y+1,y+2)::l)
  | rev {u v : Events} : Step u v → Step v u
  | keep (k : Nat × Nat) {u v : Events} : Step u v → Step (k::u) (k::v)
theorem edit_step (r : Raw u v) (gu : Good q d u) (gv : Good q d v) : Step (drops q u) (drops q v) := by sorry
theorem move_raw (e : Move u v) (q : Nat) : emit q u = emit q v ∨ Raw (emit q u) (emit q v) := by sorry
theorem scan_iff (du : Double 0 d u) (dv : Double 0 d v) : Walk (Edit d) u v ↔ scan 0 u = scan 0 v := by sorry
theorem possible (s : Code) (d : Nat) : Signature d s ↔ ∃ u, Double 0 d u ∧ scan 0 u = s := by sorry
theorem counted (d : Nat) : Size (fun s => ∃ u, Double 0 d u ∧ scan 0 u = s) (number d) := by sorry
end Rook.Tiles
namespace Rook.Tiles
def Valid (d : Nat) : Nat → Events → Prop
  | q, [] => q ≤ d
  | q, (a,b)::l => q ≤ a ∧ a < b ∧ Valid d b l
def pack (d : Nat) : Nat → Events → Code
  | q, [] => List.replicate (d-q) 0
  | q, (a,b)::l => List.replicate (a-q) 0 ++ (b-a)::pack d b l
variable {q d : Nat} {u v : Code} {l k : Events}
theorem inverse (w : q+width u=d) : Valid d q (drops q (emit q u)) ∧ pack d q (drops q (emit q u)) = u := by sorry
theorem edges (hu : width u=d) (hv : width v=d) : Move u v ∧ u ≠ v ↔ Edit d (emit 0 u) (emit 0 v) := by sorry
end Rook.Tiles
namespace Rook.Finite
variable {α β : Type} {P Q : α → Prop} {f g : α → Nat} {m n : Nat}
def Total (P : α → Prop) (f : α → Nat) (n : Nat) :=
  ∃ l, Lists P l ∧ (l.map f).sum = n
end Rook.Finite
namespace Rook.Tiles
open Finite
def tailWeight : Nat → Code → Nat
  | _, [] => 1
  | b, a::l => choose (b+a) a * tailWeight a l
def residual (q d : Nat) (w : Code) :=
  (List.range' q d).map fun i => 2-w.count i
def stock : Code → Code
  | [] => []
  | 0::u => 1::stock u
  | (a+1)::u => List.replicate (a+1) 0 ++ stock u
def wt (u : Code) := tailWeight 0 (stock u)
theorem residual_emit (q : Nat) (u : Code) : residual q (width u) (emit q u) = stock u := by sorry
def gap : Nat → Nat
  | 0 => 1
  | n+1 => 2^n
def coeff : Nat → Nat → Nat
  | 0,h => gap h
  | j+1,h => ((List.range (h+1)).map fun i => gap i * coeff j (h-i)).sum
theorem gap_eq (n : Nat) : gap 0 = 1 ∧ gap 1 = 1 ∧ gap (n+2) = 2*gap (n+1) := by sorry
theorem factor (i a : Nat) (t : Code) : wt (List.replicate i 0 ++ (a+1)::t) = gap i * wt t := by sorry
theorem terminal (i : Nat) : wt (List.replicate i 0) = gap i := by sorry
def core : Code → Code
  | [] => []
  | 0::u => core u
  | (a+1)::u => (a+1)::core u
def lead : Code → Nat
  | [] => 0
  | 0::u => lead u + 1
  | (_+1)::_ => 0
theorem gaps (s : Code) (ns : 0 ∉ s) (h : Nat) : Total (fun u => holes u = h ∧ core u = s) wt (coeff s.length h) := by sorry
end Rook.Tiles
namespace Rook.Tiles
open Finite
def Merge (s t : Code) := 0 ∉ t ∧ sig t = s
theorem merge_head (s t : Code) (a : Nat) : Merge s (a::t) ↔ (a=2 ∧ ∃ r, s=1::1::r ∧ Merge r t) ∨ (a≠0 ∧ a≠2 ∧ ∃ r, s=a::r ∧ Merge r t) := by sorry
def candidates : Nat → Nat → List Code
  | 0,_ => [[]]
  | n+1,b => []::(List.range b).flatMap (fun a => (candidates n b).map (List.cons a))
def Refines (s : Code) (p : Nat → Nat) :=
  ∀ j, Size (fun t => Merge s t ∧ t.length=j) (p j)
theorem refinements (s : Code) : ∃ p, Refines s p := by sorry
def formula (s : Code) (h : Nat) (p : Nat → Nat) :=
  ((List.range (s.length+1)).map fun j => p j * coeff j h).sum
theorem regroup (s : Code) (h : Nat) {p : Nat → Nat} (hp : Refines s p) : Total (Merge s) (fun t => coeff t.length h) (formula s h p) := by sorry
theorem weighted (s : Code) (h : Nat) {p : Nat → Nat} (hp : Refines s p) : Total (fun u => holes u = h ∧ sig u = s) wt (formula s h p) := by sorry
def localWeight (d : Nat) (u : Code) := tailWeight 0 (residual 0 d u)
theorem orders {s : Code} {d : Nat} (hs : Signature d s) {p : Nat → Nat} (hp : Refines s p) : Total (fun u => Double 0 d u ∧ scan 0 u=s) (localWeight d) (formula s (d-s.sum) p) := by sorry
theorem component_order {d : Nat} {u : Code} (h : Double 0 d u) {p : Nat → Nat} (hp : Refines (scan 0 u) p) : Total (fun v => Double 0 d v ∧ Walk (Edit d) u v) (localWeight d) (formula (scan 0 u) (d-(scan 0 u).sum) p) := by sorry
end Rook.Tiles
namespace Rook.Census
open Tiles Examples Finite
def Bounds (q : Nat) : Code → Prop
  | [] => True
  | a::u => a ≤ q ∧ Bounds (a+1) u
abbrev Cap := Nat → Nat
def Fit (c : Cap) (u : Code) := ∀ i, u.count i ≤ c i
def take (c : Cap) (a : Nat) : Cap := fun i => if i=a then c i-1 else c i
def enumerate : Nat → Nat → Cap → List Code
  | 0,_,_ => [[]]
  | n+1,q,c => (List.range (q+1)).flatMap fun a =>
    if c a = 0 then [] else (enumerate n (a+1) (take c a)).map (List.cons a)
theorem enumeration (n q : Nat) (c : Cap) (u : Code) : u ∈ enumerate n q c ↔ u.length=n ∧ Bounds q u ∧ Fit c u := by sorry
def profile : Code := [0,0,1,1,2,2,3,4]
def rows := [v01234012::rest4,v00123412::rest2,v00112342::rest1,
  v00112234::rest0,v01201234::rest3]
def words := rows.flatten.map List.ofFn
def label (x : Word 8) := scan 0 ((List.ofFn x).takeWhile (· < 3))
def signatures : List Code := [[],[1],[1,1],[1,1,1],[3]]
theorem census : words.Nodup ∧ words.length=18 ∧ rows.map List.length = [4,5,5,3,1] ∧ (rows.zip signatures).all (fun z => z.1.all (fun x => label x == z.2)) = true ∧ ∀ x : Word 8, Legal x ∧ (List.ofFn x).Perm profile ↔ x ∈ rows.flatten := by sorry
end Rook.Census
namespace Rook.Census
open Tiles
def second (a b : Nat) : Code → Code → Bool
  | x::u,y::v => if x=y then second a b u v else x==b && y==a && u==v
  | _,_ => false
def linked : Code → Code → Bool
  | x::u,y::v => if x=y then linked u v else u==v || second x y u v
  | _,_ => false
variable {a b n : Nat} {u v : Code} {c : Code}
theorem linked_iff : linked u v = true ↔ Raw u v := by sorry
def capacity (c : Code) (i : Nat) := c[i]?.getD 0
def Slice (n : Nat) (c u : Code) := u.length=n ∧ Bounds 0 u ∧
  Fit (capacity c) u ∧ u.getLast? = some 3
def Local (n : Nat) (c u v : Code) := Slice n c u ∧ Slice n c v ∧ Raw u v
def pool (n : Nat) (c : Code) :=
  (enumerate n 0 (capacity c)).filter (fun u => u.getLast? == some 3)
def chain : List Code → Bool
  | [] => false
  | [_] => true
  | a::b::t => (b::t).any (linked a) && chain (b::t)
def Closed (n : Nat) (c : Code) (l : List Code) :=
  l ≠ [] ∧ l.Nodup ∧ ∀ x ∈ l, Slice n c x ∧ ∀ y, Walk (Local n c) x y ↔ y ∈ l
def test (n : Nat) (c : Code) (l : List Code) : Bool :=
  chain l && decide l.Nodup && l.all (fun x => (pool n c).contains x &&
    (pool n c).all (fun y => l.contains y || !linked x y))
theorem sound {l : List Code} (h : test n c l = true) : Closed n c l := by sorry
def groupWeight (c : Code) (l : List Code) :=
  (l.map (fun u => tailWeight 0 (c.zipWith (· - ·) ((List.range c.length).map (fun i => u.count i))))).sum
def groups (n : Nat) (c : Code) (ls : List (List Code)) :=
  (∀ l ∈ ls, Closed n c l) ∧ ls.flatten.Nodup ∧ ∀ u, Slice n c u ↔ u ∈ ls.flatten
def list9 : List (List Code) :=
  [[[0,0,1,2,0,1,2,2,3],[0,0,1,2,2,0,1,2,3],[0,0,1,2,3,0,1,2,3],[0,0,1,2,3,1,2,2,3],[0,0,1,2,0,1,2,3,3],[0,0,1,2,2,3,1,2,3],[0,0,1,2,3,2,1,2,3],[0,0,1,2,2,1,2,3,3],[0,1,0,1,2,3,2,2,3],[0,0,1,1,2,3,2,2,3],[0,1,2,0,1,2,3,2,3],[0,0,1,2,1,2,3,2,3],[0,1,0,1,2,2,3,2,3],[0,0,1,1,2,2,3,2,3],[0,1,2,0,1,2,2,3,3],[0,0,1,2,1,2,2,3,3],[0,1,0,1,2,2,2,3,3],[0,0,1,1,2,2,2,3,3],[0,0,0,1,2,3,1,2,3],[0,0,0,1,2,3,2,2,3],[0,1,0,0,1,2,3,2,3],[0,0,1,0,1,2,3,2,3],[0,0,0,1,2,2,3,2,3],[0,1,0,0,1,2,2,3,3],[0,0,1,0,1,2,2,3,3],[0,0,0,1,2,2,2,3,3],[0,0,0,1,2,1,2,3,3],[0,1,0,0,1,2,2,2,3],[0,0,1,0,1,2,2,2,3],[0,0,0,1,2,2,1,2,3],[0,0,0,1,2,1,2,2,3],[0,0,0,1,1,2,3,2,3],[0,0,0,1,1,2,2,3,3],[0,0,0,1,1,2,2,2,3]],
   [[0,1,2,2,0,1,2,3,3],[0,1,2,3,0,1,2,2,3],[0,1,2,0,0,1,2,3,3],[0,1,2,0,0,1,2,2,3]],
   [[0,1,2,3,2,0,1,2,3],[0,1,2,3,0,0,1,2,3],[0,1,2,2,3,0,1,2,3],[0,1,2,2,0,0,1,2,3]]]
def list8 : List (List Code) :=
  [[[0,1,2,0,0,1,2,3],[0,1,2,2,0,1,2,3],[0,1,2,3,0,1,2,3],[0,1,2,2,3,1,2,3],[0,1,1,2,2,3,2,3],[0,1,1,2,2,2,3,3],[0,1,2,3,2,1,2,3],[0,1,1,2,3,2,2,3],[0,0,1,2,3,1,2,3],[0,0,1,2,0,1,2,3],[0,1,2,1,2,3,2,3],[0,0,1,2,2,3,2,3],[0,1,2,2,1,2,3,3],[0,1,2,1,2,2,3,3],[0,0,1,2,2,2,3,3],[0,1,2,3,1,2,2,3],[0,0,1,2,3,2,2,3],[0,0,1,2,2,1,2,3],[0,1,0,1,2,3,2,3],[0,0,1,1,2,3,2,3],[0,1,2,0,1,2,3,3],[0,0,1,2,1,2,3,3],[0,1,0,1,2,2,3,3],[0,0,1,1,2,2,3,3],[0,1,2,0,1,2,2,3],[0,0,1,2,1,2,2,3],[0,1,0,1,2,2,2,3],[0,0,1,1,2,2,2,3],[0,0,0,1,2,3,2,3],[0,1,0,0,1,2,3,3],[0,0,1,0,1,2,3,3],[0,0,0,1,2,2,3,3],[0,1,0,0,1,2,2,3],[0,0,1,0,1,2,2,3],[0,0,0,1,2,2,2,3],[0,0,0,1,2,1,2,3],[0,0,0,1,1,2,3,3],[0,0,0,1,1,2,2,3]]]
def list7 : List (List Code) :=
  [[[0,1,1,2,3,2,3],[0,1,2,1,2,3,3],[0,1,1,2,2,3,3],[0,0,1,2,3,2,3],[0,1,0,1,2,3,3],[0,0,1,2,2,3,3],[0,1,0,1,2,2,3],[0,0,1,2,1,2,3],[0,0,1,1,2,3,3],[0,0,1,1,2,2,3]],
   [[0,1,2,3,1,2,3],[0,1,2,0,1,2,3]]]
def before (i : Nat) (u : Code) := (u.takeWhile (· != i)).length
def after (i : Nat) (u : Code) := before i u.reverse
def strict (i a b h : Nat) (u : Code) : Bool :=
  u.count i == 2 && before i u < a-h && after i u < b-h
def singleLabel (h : Nat) (u : Code) :=
  if strict 1 3 5 h u then some (before 1 u,after 1 u) else none
def joint (u : Code) : Bool := u == [0,1,2,0,1,2,3] || u == [0,1,2,3,1,2,3]
theorem mixed : groups 9 [3,2,3,2] list9 ∧ groups 8 [3,2,3,2] list8 ∧ list9.map (groupWeight [3,2,3,2]) = [34,4,4] ∧ (list9.zip [none,some (1,3),some (1,2)]).all (fun z => z.1.all (fun u => singleLabel 1 u == z.2)) = true ∧ [0,1,2,2,0,0,1,2,3] ∈ list9.flatten ∧ [0,1,2,0,0,1,2,2,3] ∈ list9.flatten ∧ list8.length = 1 ∧ list8.flatten.all (fun u => singleLabel 2 u == none) = true := by sorry
theorem adjacent : groups 7 [2,2,2,2] list7 ∧ list7.map (groupWeight [2,2,2,2]) = [10,2] ∧ list7.flatten.all (fun u => !(strict 1 2 4 1 u || strict 2 4 2 1 u)) = true ∧ (list7.zip [false,true]).all (fun z => z.1.all (fun u => joint u == z.2)) = true ∧ Local 7 [2,2,2,2] [0,1,2,0,1,2,3] [0,1,2,3,1,2,3] := by sorry
end Rook.Census
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat}
def Increasing (x : Word n) := ∀ i j, i.val ≤ j.val → x i ≤ x j
def CanLower (x : Word n) (c : Nat → Nat) (i : Fin n) :=
  0 < x i ∧ mult x (x i-1) < c (x i-1) ∧ ∀ j, j.val < i.val → x j < x i
def Stable (x : Word n) (c : Nat → Nat) :=
  ∀ i j : Fin n, j.val=i.val+1 → CanLower x c i → x i ≠ x j
theorem ordered_connected (cap : ∀ i, i ≤ M → 2 ≤ c i) (v : Vertex M c x) (s : Increasing x) (w : Vertex M c y) (t : Increasing y) : Walk (Step M c) x y := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M k : Nat} {x y : Word n} {c : Nat → Nat}
def Jam (x : Word n) (k : Nat) :=
  (∃ p q, p.val < q.val ∧ x p = k ∧ x q = k ∧ ∀ t, x t=k → t=p ∨ t=q) ∧
  ∃ a b, b.val=a.val+1 ∧ x b<k ∧ k<x a
theorem shift (v : Vertex M c x) (small : M≤3) (h : Jam x k) (room : 3 ≤ c k) : ∃ y, Vertex M c y ∧ Step M c x y ∧ ¬Jam y k ∧ ∀ j, 0<j → j<M → j≠k → (Jam y j ↔ Jam x j) := by sorry
def Unblocked (x : Word n) (c : Nat → Nat) := ∀ i, Jam x i → 3 ≤ c i
theorem sortable (v : Vertex M c x) (small : M≤3) (u : Unblocked x c) : ∃ y, Vertex M c y ∧ Walk (Step M c) x y ∧ Increasing y := by sorry
theorem no_twos (cap : ∀ i, i≤M → 2≤c i) (small : M≤3) (big : ∀ i, 0<i → i<M → 3≤c i) (v : Vertex M c x) (w : Vertex M c y) : Walk (Step M c) x y := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite Barrier
variable {n M : Nat} {x y z : Word n} {c : Nat → Nat} {i j : Fin n}
def Parallel (x y : Word n) :=
  ∀ i, x i = y i ∨ (2 ≤ x i ∧ 2 ≤ y i)
theorem parallel_walk (v : Vertex M c x) (w : Vertex M c y) (sm : M≤3) (p : Parallel x y) : Walk (Step M c) x y := by sorry
variable {k : Nat} {p q : Fin n}
end Rook.Local
namespace Rook.Local
open Short Finite Barrier
variable {n M : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}
structure One (M : Nat) (c : Nat → Nat) : Prop where
  low : 2 ≤ M
  high : M ≤ 3
  cap : ∀ i, i ≤ M → 2 ≤ c i
  two : c 1 = 2
  rich : M = 3 → 3 ≤ c 2
def budget (M : Nat) (c : Nat → Nat) := if M=2 then c 2 else c 2+c 3
def suffix (q : Fin n) := n-(q.val+1)
def Fixed (M : Nat) (c : Nat → Nat) (p q : Fin n) :=
  p.val<q.val ∧ p.val + 2 + budget M c < n ∧ suffix q + 2 + c 0 < n
def Pair (x : Word n) (p q : Fin n) := p.val<q.val ∧ x p=1 ∧ x q=1
def Mark (M : Nat) (c : Nat → Nat) (x : Word n) (p q : Fin n) :=
  Fixed M c p q ∧ Pair x p q
noncomputable def high (x : Word n) := tally (fun i => 1<x i)
theorem preserve (o : One M c) (w : Walk (Step M c) x y) (m : Mark M c x p q) : Mark M c y p q := by sorry
theorem equal_walk (o : One M c) (v : Vertex M c x) (w : Vertex M c y) (a : Pair x p q) (b : Pair y p q) (e : mult x 0=mult y 0) : Walk (Step M c) x y := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}
def WithPair (M : Nat) (c : Nat → Nat) (x : Word n) (p q : Fin n) (y : Word n) :=
  Vertex M c y ∧ Walk (Step M c) x y ∧ Pair y p q
theorem escape (o : One M c) (v : Vertex M c x) (empty : ∀ p q, ¬Mark M c x p q) : ∃ z, Vertex M c z ∧ Walk (Step M c) x z ∧ Unblocked z c := by sorry
theorem one_iff (o : One M c) (v : Vertex M c x) (w : Vertex M c y) : Walk (Step M c) x y ↔ ∀ p q, Mark M c x p q ↔ Mark M c y p q := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M a b t : Nat} {x : Word n} {c : Nat → Nat} {p q : Fin n}
def mask (p q : Fin n) (t : Nat) : Word n := fun i =>
  if i.val<p.val ∨ t≤i.val ∧ i.val<q.val then 0
  else if i=p ∨ i=q then 1 else 2
structure Frame (p q : Fin n) (t : Nat) : Prop where
  start : 0<p.val
  left : p.val+1<t
  right : t<q.val
  last : q.val+1<n
def Exceptional (M : Nat) (c : Nat → Nat) (n : Nat) (z : Nat × Nat) :=
  ∃ (x : Word n) (p q : Fin n), Vertex M c x ∧ Mark M c x p q ∧
    p.val=z.1 ∧ suffix q=z.2
theorem exceptional_iff (o : One M c) {h : Nat} (total : n+h=c 0+2+budget M c) (z : Nat × Nat) : Exceptional M c n z ↔ (1≤z.1 ∧ z.1+h<c 0) ∧ (M-1≤z.2 ∧ z.2+h<budget M c) := by sorry
theorem exceptional_count (o : One M c) {h : Nat} (total : n+h=c 0+2+budget M c) : Size (Exceptional M c n) ((c 0-1-h)*(budget M c-(M-1)-h)) := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat}
def reflect (M : Nat) (x : Word n) : Word n := fun i => M-x i.rev
def mirror (M : Nat) (c : Nat → Nat) := fun i => if i≤M then c (M-i) else c i
theorem reflection_iff (v : Vertex M c x) (w : Vertex M c y) : Walk (Step M c) x y ↔ Walk (Step M (mirror M c)) (reflect M x) (reflect M y) := by sorry
theorem reflected_one (v : Vertex M c x) (w : Vertex M c y) (o : One M (mirror M c)) : Walk (Step M c) x y ↔ ∀ p q, Mark M (mirror M c) (reflect M x) p q ↔ Mark M (mirror M c) (reflect M y) p q := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x : Word n} {c : Nat → Nat}
def total (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total c i + c i
def Cuts (n M : Nat) (c f : Nat → Nat) :=
  f 0=0 ∧ f (M+1)=n ∧ ∀ i, i≤M → f i < f (i+1) ∧ f (i+1) ≤ f i+c i
theorem sorted_exists (cap : ∀ i, i≤M → 1≤c i) (lo : M+1≤n) (hi : n≤total c (M+1)) : ∃ x : Word n, Vertex M c x ∧ Increasing x := by sorry
def Gives (M : Nat) (c : Nat → Nat) (x : Word n) : Option (Nat × Nat) → Prop
  | none => ∀ p q, ¬ Mark M c x p q
  | some z => ∃ p q, Mark M c x p q ∧ p.val=z.1 ∧ suffix q=z.2
theorem gives_exists (M : Nat) (c : Nat → Nat) (x : Word n) : ∃ a, Gives M c x a := by sorry
theorem label_iff {y : Word n} (o : One M c) (v : Vertex M c x) (w : Vertex M c y) {a b : Option (Nat × Nat)} (u : Gives M c x a) (g : Gives M c y b) : Walk (Step M c) x y ↔ a=b := by sorry
theorem label_count (o : One M c) {h : Nat} (lo : M+1≤n) (eq : n+h=c 0+2+budget M c) : Size (fun a => ∃ x : Word n, Vertex M c x ∧ Gives M c x a) (1+(c 0-1-h)*(budget M c-(M-1)-h)) := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite Barrier
variable {n k : Nat} {x y : Word n} {c : Nat → Nat} {p q i j : Fin n}
structure Both (c : Nat → Nat) : Prop where
  a : 2≤c 0
  b : 2≤c 3
  one : c 1=2
  two : c 2=2
structure Blocks (x : Word n) (p i q j : Fin n) : Prop where
  lo : 0<p.val
  pi : i.val=p.val+1
  gap : i.val+1<q.val
  qj : j.val=q.val+1
  hi : j.val+1<n
  xp : x p=1
  xi : x i=2
  xq : x q=1
  xj : x j=2
def Tight (c : Nat → Nat) (p j : Fin n) :=
  p.val+4+c 3≤n ∧ suffix j+4+c 0≤n
def Joint (c : Nat → Nat) (x : Word n) (p j : Fin n) :=
  Tight c p j ∧ ∃ i q, Blocks x p i q j
theorem has_shape (v : Vertex 3 c x) (h : Jam x 1 ∨ Jam x 2) : ∃ p i q j, Blocks x p i q j := by sorry
theorem dichotomy (o : Both c) (v : Vertex 3 c x) (h : Blocks x p i q j) : Jam x 1 ∨ Jam (reflect 3 x) 1 := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite Barrier
variable {n : Nat} {x y : Word n} {c : Nat → Nat} {p q i j : Fin n}
theorem persistent (o : Both c) (w : Walk (Step 3 c) x y) (m : Joint c x p j) : Joint c y p j := by sorry
def pattern (p i q j : Fin n) (t : Nat) : Word n := fun s =>
  if s.val<p.val ∨ t≤s.val ∧ s.val<q.val then 0
  else if s=p ∨ s=q then 1
  else if s=i ∨ s=j then 2 else 3
structure Window (p i q j : Fin n) (t : Nat) : Prop where
  lo : 0<p.val
  pi : i.val=p.val+1
  gap : i.val+1<q.val
  qj : j.val=q.val+1
  hi : j.val+1<n
  left : i.val<t
  right : t≤q.val
theorem represent (o : Both c) (v : Vertex 3 c x) (h : Blocks x p i q j) : ∃ t, Window p i q j t ∧ x=pattern p i q j t := by sorry
theorem pattern_ok {t : Nat} (r : Window p i q j t) : Slice 3 (pattern p i q j t) ∧ Blocks (pattern p i q j t) p i q j ∧ mult (pattern p i q j t) 0=p.val+(q.val-t) ∧ mult (pattern p i q j t) 1=2 ∧ mult (pattern p i q j t) 2=2 ∧ mult (pattern p i q j t) 3=suffix j+(t-i.val-1) := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n a b : Nat} {x y : Word n} {c : Nat → Nat} {p q i j : Fin n}
def Feasible (c : Nat → Nat) (p i q j : Fin n) (a : Nat) :=
  Window p i q j a ∧ p.val+(q.val-a) ≤ c 0 ∧ suffix j+(a-i.val-1) ≤ c 3
theorem joint_walk (o : Both c) (v : Vertex 3 c x) (w : Vertex 3 c y) (h : Joint c x p j) (g : Joint c y p j) : Walk (Step 3 c) x y := by sorry
theorem joint_escape (o : Both c) (v : Vertex 3 c x) (empty : ∀ p j, ¬Joint c x p j) : ∃ y, Vertex 3 c y ∧ Walk (Step 3 c) x y ∧ Increasing y := by sorry
theorem joint_iff (o : Both c) (v : Vertex 3 c x) (w : Vertex 3 c y) : Walk (Step 3 c) x y ↔ ∀ p j, Joint c x p j ↔ Joint c y p j := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n h : Nat} {x y : Word n} {c : Nat → Nat} {p i q j : Fin n}
def Extra (c : Nat → Nat) (n : Nat) (z : Nat × Nat) :=
  ∃ (x : Word n) (p j : Fin n), Vertex 3 c x ∧ Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2
def Rect (c : Nat → Nat) (h : Nat) (z : Nat × Nat) :=
  (1≤z.1 ∧ z.1+h≤c 0) ∧ (1≤z.2 ∧ z.2+h≤c 3)
theorem pair_unique (o : Both c) (v : Vertex 3 c x) {a b : Fin n} (g : Joint c x p j) (t : Joint c x a b) : p=a ∧ j=b := by sorry
theorem extra_iff (o : Both c) (eq : n+h=c 0+4+c 3) (z : Nat × Nat) : Extra c n z ↔ Rect c h z ∧ (h=0 → z ≠ (c 0,c 3)) := by sorry
theorem extra_count (o : Both c) (eq : n+h=c 0+4+c 3) : Size (Extra c n) ((c 0-h)*(c 3-h) - if h=0 then 1 else 0) := by sorry
theorem joint_size (o : Both c) (eq : n+h=c 0+4+c 3) (lo : 4≤n) :
    Size (fun a : Option (Nat × Nat) => ∃ (x : Word n), Vertex 3 c x ∧
      match a with
      | none => ∀ p j, ¬Joint c x p j
      | some z => ∃ p j, Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2)
      (1 + ((c 0-h)*(c 3-h) - if h=0 then 1 else 0)) := by sorry
theorem window_count (o : Both c) (eq : n+h=c 0+4+c 3) (v : Vertex 3 c x) (m : Joint c x p j) : Size (fun y => Vertex 3 c y ∧ Walk (Step 3 c) x y) (h+1) := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n h : Nat} {x y : Word n} {c : Nat → Nat} {p j : Fin n}
noncomputable def usedTail (M : Nat) (c : Nat → Nat) (x : Word n) : List Nat :=
  (List.range (M+1)).map fun i => c i - mult x i
noncomputable def weight (M : Nat) (c : Nat → Nat) (x : Word n) :=
  Tiles.tailWeight 0 (usedTail M c x)
theorem joint_unit (o : Both c) (v : Vertex 3 c x) (m : Joint c x p j) : weight 3 c x=1 := by sorry
theorem joint_weight (o : Both c) (eq : n+h=c 0+4+c 3) (v : Vertex 3 c x) (m : Joint c x p j) : Total (fun y => Vertex 3 c y ∧ Walk (Step 3 c) x y) (weight 3 c) (h+1) := by sorry
end Rook.Local
namespace Rook.Local
open Finite
def conv (a b k : Nat) :=
  ((List.range (k+1)).map fun i => choose a i * choose b (k-i)).sum
theorem vandermonde (a b k : Nat) : conv a b k = choose (a+b) k := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M h a t : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}
def gray (x : Word n) : Word n := fun i => min 2 (x i)
def palette (M : Nat) (c : Nat → Nat) := fun i => if i=2 then budget M c else c i
theorem row_gray (o : One M c) (v : Vertex M c x) (m : Mark M c x p q) (eq : n+h=c 0+2+budget M c) (u : c 0-mult x 0=a) : gray x=mask p q (q.val+p.val-c 0+a) := by sorry
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n t k : Nat} {u y : Word n} {p q i j r : Fin n}
structure Support (u : Word n) (i j r : Fin n) : Prop where
  sl : Slice 2 u
  d : i≠j
  e : i≠r
  f : j≠r
  pi : u i=2
  qj : u j=2
  end3 : r.val+1=n
  must : ∀ a b, b.val=a.val+1 → u a=1 → b=i ∨ b=j
  prev : ∀ b, b=i ∨ b=j → ∃ a, b.val=a.val+1 ∧ u a=1
def free3 (u : Word n) (i j r : Fin n) :=
  fun s => ((1<u s ∧ s≠i) ∧ s≠j) ∧ s≠r
noncomputable def paint (u : Word n) (r : Fin n) (T : Fin n → Prop) : Word n := by
  classical
  exact fun a => if a=r ∨ T a then 3 else u a
def chosen (y : Word n) (r : Fin n) := fun a => y a=3 ∧ a≠r
theorem fillings (s : Support u i j r) (k : Nat) : Size (fun y => Slice 3 y ∧ gray y=u ∧ mult y 3=k+1) (choose (high u-3) k) := by sorry
end Rook.Local
namespace Rook.Local
open Finite Short
variable {n M a h t : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}
def Row (M : Nat) (c : Nat → Nat) (p q : Fin n) (a : Nat) (x : Word n) :=
  Vertex M c x ∧ Mark M c x p q ∧ c 0 - mult x 0=a
theorem low_row (o : One 2 c) (eq : n+h=c 0+2+budget 2 c) (v : Vertex 2 c x) (m : Mark 2 c x p q) (ha : a≤h) : Total (Row 2 c p q a) (weight 2 c) 1 := by sorry
theorem high_row (o : One 3 c) (eq : n+h=c 0+2+budget 3 c) (v : Vertex 3 c x) (m : Mark 3 c x p q) (ha : a≤h) : Total (Row 3 c p q a) (weight 3 c) (choose (c 2+c 3-3) (c 2-2)) := by sorry
def factor (M : Nat) (c : Nat → Nat) :=
  if M=2 then 1 else choose (budget M c-3) (c 2-2)
theorem one_weight (o : One M c) (eq : n+h=c 0+2+budget M c) (v : Vertex M c x) (m : Mark M c x p q) : Total (fun y => Vertex M c y ∧ Walk (Step M c) x y) (weight M c) ((h+1)*factor M c) := by sorry
end Rook.Local
namespace Rook.Insert
open Finite Local
abbrev Code := List Nat
def trim : Code → Code
  | [] => []
  | 0::u => trim u
  | (a+1)::u => a::trim u
def front (endOK : Bool) : Code → Prop
  | [] => endOK=true
  | a::_ => a=0
def Ink (endOK : Bool) : Code → Prop
  | [] => True
  | 0::u => front endOK (trim u) ∧ Ink endOK u
  | (_+1)::u => Ink endOK u
def Expands (e : Bool) (v : Code) (k : Nat) (u : Code) :=
  trim u=v ∧ u.count 0=k ∧ Ink e u
def slots (e : Bool) (v : Code) := v.count 0 + e.toNat
def ways (s k : Nat) := choose (s+k-1) k
theorem expansions (e : Bool) (v : Code) (k : Nat) : Size (Expands e v k) (ways (slots e v) k) := by sorry
def Track (e : Bool) (d : Nat) : Nat → Code → Prop
  | q, [] => e=true ∨ q=d
  | q, a::u => a≤q ∧ a<d ∧ Track e d (a+1) u
def freq (c : Code) (i : Nat) := c[i]?.getD 0
def Content (c u : Code) := ∀ i, u.count i=freq c i
def Words (start endOK : Bool) (c u : Code) :=
  Content c u ∧ Track endOK c.length (if start then c.length else 0) u
variable {e : Bool} {q d k : Nat} {u v c : Code}
end Rook.Insert
namespace Rook.Insert
open Local Finite
def Positive (u : Code) := ∀ i ∈ u, 1≤i
def product (f : Nat → Nat → Nat) : Code → Nat
  | [] => 1
  | [_] => 1
  | a::b::c => f a b * product f (b::c)
def coreCount := product (fun a b => choose (a+b-2) (b-1))
def highCount := product (fun a b => choose (a+b-1) b)
def tailCount := product (fun a b => choose (a+b) b)
theorem core_count (c : Code) (p : Positive c) : Size (Words false false c) (coreCount c) := by sorry
theorem high_count (c : Code) (p : Positive c) : Size (Words false true c) (highCount c) := by sorry
theorem tail_count (c : Code) : Size (Words true true c) (tailCount c) := by sorry
theorem tail_order (c : Code) : Tiles.tailWeight 0 c = tailCount c := by sorry
end Rook.Insert
namespace Rook.Insert
open Short Local Finite
variable {n d M q : Nat} {x : Word n} {c : Nat → Nat}
def Trace (d q : Nat) (x : Word n) :=
  (n=0 → q=d) ∧ (∀ i, i.val=0 → x i≤q) ∧
  (∀ i, x i<d) ∧ (∀ i j, j.val=i.val+1 → x j≤x i+1) ∧
  ∀ i, i.val+1=n → x i+1=d
theorem slice_iff (x : Word n) (hn : 0<n) : Track false (M+1) 0 (List.ofFn x) ↔ Slice M x := by sorry
noncomputable def profile (M : Nat) (x : Word n) :=
  (List.range (M+1)).map (mult x)
def Profile (n M : Nat) (c : Nat → Nat) (u : Code) :=
  u.length=M+1 ∧ u.sum=n ∧ Positive u ∧ ∀ i, i≤M → freq u i≤c i
theorem core_fibre {u : Code} (hn : 0<n) (g : Profile n M c u) : Size (fun x : Word n => Vertex M c x ∧ profile M x=u) (coreCount u) := by sorry
def spare (M : Nat) (c : Nat → Nat) (u : Code) :=
  (List.range (M+1)).map (fun i => c i - freq u i)
theorem restore {u : Code} (l : u.length=M+1) (b : ∀ i, i≤M → freq u i≤c i) : spare M c (spare M c u)=u := by sorry
def Remainder (h M : Nat) (c : Nat → Nat) (r : Code) :=
  r.length=M+1 ∧ r.sum=h ∧ ∀ i, i≤M → freq r i<c i
theorem back {r : Code} {h : Nat} (eq : n+h=total c (M+1)) (b : Remainder h M c r) : Profile n M c (spare M c r) := by sorry
theorem outward {u : Code} {h : Nat} (eq : n+h=total c (M+1)) (b : Profile n M c u) : Remainder h M c (spare M c u) := by sorry
end Rook.Insert
namespace Rook.Insert
open Short Local Finite
variable {n M h : Nat} {c : Nat → Nat}
def summand (M : Nat) (c : Nat → Nat) (r : Code) :=
  coreCount (spare M c r) * tailCount r
theorem slice_formula (eq : n+h=total c (M+1)) (hn : 0<n) (r : List Code) (hr : Lists (Remainder h M c) r) : Total (fun x : Word n => Vertex M c x) (weight M c) (r.map (summand M c)).sum := by sorry
theorem slice_total (eq : n+h=total c (M+1)) (hn : 0<n) : ∃ S, Total (Remainder h M c) (summand M c) S ∧ Total (fun x : Word n => Vertex M c x) (weight M c) S := by sorry
theorem ordinary_one (o : One M c) (eq : n+h=c 0+2+budget M c) {S : Nat} (all : Total (fun x : Word n => Vertex M c x) (weight M c) S) : Total (fun x : Word n => Vertex M c x ∧ Gives M c x none) (weight M c) (S - (c 0-1-h)*(budget M c-(M-1)-h)*((h+1)*factor M c)) := by sorry
theorem ordinary_joint (o : Both c) (eq : n+h=c 0+4+c 3) {S : Nat} (all : Total (fun x : Word n => Vertex 3 c x) (weight 3 c) S) : Total (fun x : Word n => Vertex 3 c x ∧ ∀ p j, ¬Joint c x p j) (weight 3 c) (S - ((c 0-h)*(c 3-h) - if h=0 then 1 else 0)*(h+1)) := by sorry
end Rook.Insert
namespace Rook.Insert
open Short Local Finite
variable {M n h : Nat} {x : Word n} {c : Nat → Nat}
theorem reflected_weight {p q : Fin n} (o : One 3 (mirror 3 c)) (eq : n+h=mirror 3 c 0+2+budget 3 (mirror 3 c)) (v : Vertex 3 c x) (m : Mark 3 (mirror 3 c) (reflect 3 x) p q) : Total (fun y => Vertex 3 c y ∧ Walk (Step 3 c) x y) (weight 3 c) ((h+1)*factor 3 (mirror 3 c)) := by sorry
end Rook.Insert
namespace Rook.Peak
open Short Finite
variable {n M : Nat} {x y : Word n} {i j r : Fin n}
def Top (M : Nat) (x : Word n) :=
  (∀ i, x i≤M) ∧ ∃ r, x r=M
def Rich (M : Nat) (x : Word n) := ∀ k, k<M → 2≤mult x k
def Maximal (x : Word n) :=
  ∀ i j, i.val<j.val → x i<x j → Legal (swap x i j) → False
def Gap (x : Word n) (r p : Fin n) :=
  p.val<r.val ∧ ∃ i, i.val=p.val+1 ∧ x i≤x p
def Normal (M : Nat) (x : Word n) :=
  (∀ i, i.val<M → x i=i.val) ∧
  ∀ i j, M≤i.val → i.val≤j.val → x j≤x i
theorem connected (l : Legal x) (r : Legal y) (t : Top M x) (rich : Rich M x) (e : mult x=mult y) : Walk Edge x y := by sorry
end Rook.Peak
namespace Rook.Runs
open Rook.Insert Finite
open Census (Bounds)
variable {a q k d : Nat} {A B u v t w : Code}
def Under (k : Nat) (u : Code) := ∀ a ∈ u, a<k
def shift (k : Nat) (v : Code) := v.map (fun a => a+(k+1))
def glue (k : Nat) (u v t : Code) := u ++ k::(shift k v ++ t)
variable {i : Nat}
structure Data (A B u v t : Code) : Prop where
  pre : Track false A.length 0 u
  high : Words false true B v
  tail : Track true A.length A.length t
  content : Content A (u++t)
theorem unpack (h : Words false true (A++1::B) w) : ∃ u v t, Data A B u v t ∧ glue A.length u v t=w := by sorry
theorem pack (h : Data A B u v t) : Words false true (A++1::B) (glue A.length u v t) := by sorry
theorem unique {u' v' t' : Code} (f : Data A B u v t) (g : Data A B u' v' t') (e : glue A.length u v t=glue A.length u' v' t') : u=u' ∧ v=v' ∧ t=t' := by sorry
def Upper (B : Code) := Positive B ∧ B≠[] ∧ ∀ i, i+1<B.length → 2≤freq B i
theorem high_connected {n : Nat} (h : Upper B) (x y : Word n) (f : Words false true B (List.ofFn x)) (g : Words false true B (List.ofFn y)) : Walk Edge x y := by sorry
end Rook.Runs
namespace Rook.Runs
open Short Barrier Finite Rook.Insert
variable {n M : Nat} {x y : Word n} {i j : Fin n}
def FreeEdge (x y : Word n) :=
  Rise x ∧ Rise y ∧ ∃ i j, x i≠x j ∧ y=swap x i j
theorem sort_tail (l : Rise x) (t : ∀ i, x i<M) : ∃ y, Walk FreeEdge x y ∧ Tail.down y := by sorry
theorem tail_connected (l : Rise x) (r : Rise y) (t : ∀ i, x i<M) (s : ∀ i, y i<M) (e : mult x=mult y) : Walk FreeEdge x y := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert
variable {n a b : Nat} {x y : Word n} {u v w t : Code}
inductive Replace (a b : Nat) : Code → Code → Prop where
  | head (t : Code) : Replace a b (a::t) (b::t)
  | keep (c : Nat) {u v : Code} : Replace a b u v → Replace a b (c::u) (c::v)
inductive Switch : Code → Code → Prop where
  | head {a b : Nat} {u v : Code} (ne : a≠b) (r : Replace b a u v) :
      Switch (a::u) (b::v)
  | keep (c : Nat) {u v : Code} : Switch u v → Switch (c::u) (c::v)
def Global (A : Code) := Words false true A
def G (A u v : Code) := Global A u ∧ Global A v ∧ Switch u v
def Part (A u : Code) :=
  Track false A.length 0 u ∧ ∀ i, u.count i≤freq A i
def D (A u v : Code) :=
  Part A u ∧ Part A v ∧ (Switch u v ∨ ∃ a b, a≠b ∧ Replace a b u v)
variable {A B : Code}
theorem original (v : Global A (List.ofFn x)) (y : Word n) : Walk Edge x y ↔ Walk (G A) (List.ofFn x) (List.ofFn y) := by sorry
theorem upper_connected (h : Upper B) (f : Global B u) (g : Global B v) : Walk (G B) u v := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
variable {n k a b : Nat} {x y : Word n} {A B u v t w u' v' t' : Code}
theorem project_step (d : Data A B u v t) (f : Data A B u' v' t') (b : B≠[]) (pos : Positive B) (s : Switch (glue A.length u v t) (glue A.length u' v' t')) : (D A u u' ∧ v=v') ∨ (u=u' ∧ G B v v') ∨ (u=u' ∧ v=v') := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite Barrier
open Census (Bounds)
variable {n k : Nat} {A B u v t w u' v' t' : Code} {x y : Word n}
theorem lift_step (d : Data A B u v t) (e : D A u u') : ∃ t', Data A B u' v t' ∧ Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u' v t') := by sorry
theorem split_iff (d : Data A B u v t) (f : Data A B u' v' t') (b : B≠[]) (pos : Positive B) : Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u' v' t') ↔ Walk (D A) u u' ∧ Walk (G B) v v' := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
variable {A B u v t w : Code}
def stock (A u : Code) := (List.range A.length).map (fun i => freq A i-u.count i)
def weight (A u : Code) := tailCount (stock A u)
theorem balance : Data A B u v t ↔ Part A u ∧ Global B v ∧ Words true true (stock A u) t := by sorry
theorem fill (p : Part A u) (g : Global B v) : ∃ t, Data A B u v t := by sorry
abbrev Block := Code → Prop
def Components (V : Block) (E : Code → Code → Prop) (C : Block) :=
  ∃ x, V x ∧ ∀ z, C z ↔ Walk E x z
def Loc (A : Code) := Components (Part A) (D A)
def Comps (B : Code) := Components (Global B) (G B)
def combine (A B : Code) (C K : Block) (w : Code) :=
  ∃ u v t, Data A B u v t ∧ C u ∧ K v ∧ glue A.length u v t=w
variable {C K C' K' : Block}
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
variable {A B H u v t : Code} {C K : Block} {m n : Nat}
def key (k : Nat) (w : Code) := w.takeWhile (fun i => i<k)
theorem key_size (c : Part A u) (h : C u) (k : Comps B K) (q : Size K n) : Size (fun w => combine A B C K w ∧ key A.length w=u) (n*weight A u) := by sorry
theorem order_step (c : Loc A C) (k : Comps B K) (p : Total C (weight A) m) (q : Size K n) : Size (combine A B C K) (m*n) := by sorry
theorem empty_component (C : Block) : Loc [] C ↔ C=Part [] := by sorry
theorem empty_factors : Size (Loc []) 1 ∧ Total (Part []) (weight []) 1 := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
variable {A B H : Code} {L : List Code}
def Thick (A : Code) := ∀ i ∈ A, 2≤i
inductive Plan : Code → List Code → Code → Prop where
  | high {H : Code} (h : Upper H) : Plan H [] H
  | cut {B H : Code} {L : List Code} (A : Code) (a : Thick A) (p : Plan B L H) : Plan (A++1::B) (A::L) H
theorem exists_plan (pos : Positive B) (b : B≠[]) : ∃ L H, Plan B L H := by sorry
def assemble : List Code → Code → Code
  | [],H => H
  | A::L,H => A++1::assemble L H
def Tuple : List Code → List Block → Prop
  | [],[] => True
  | A::L,C::T => Loc A C ∧ Tuple L T
  | _,_ => False
def realize : List Code → Code → List Block → Block
  | [],H,_ => Global H
  | A::L,H,C::T => combine A (assemble L H) C (realize L H T)
  | _::_,_,[] => fun _ => False
variable {T S : List Block}
theorem realize_valid (p : Plan B L H) (h : Tuple L T) : Comps B (realize L H T) := by sorry
theorem tuple_unique (p : Plan B L H) (h : Tuple L T) (k : Tuple L S) (e : realize L H T=realize L H S) : T=S := by sorry
theorem factor (p : Plan B L H) (K : Block) : Comps B K ↔ ∃ T, Tuple L T ∧ realize L H T=K ∧ ∀ S, Tuple L S → realize L H S=K → S=T := by sorry
def Counts : List Code → List Nat → Prop
  | [],[] => True
  | A::L,n::ns => Size (Loc A) n ∧ Counts L ns
  | _,_ => False
def Weights : List Code → List Block → List Nat → Prop
  | [],[],[] => True
  | A::L,C::T,m::ms => Total C (weight A) m ∧ Weights L T ms
  | _,_,_ => False
theorem component_count (p : Plan B L H) {ns : Code} (n : Counts L ns) : Size (Comps B) ns.prod := by sorry
theorem component_order (p : Plan B L H) (h : Tuple L T) {ms : Code} (w : Weights L T ms) : Size (realize L H T) (ms.prod * highCount H) := by sorry
theorem counts_exist (L : List Code) : ∃ ns, Counts L ns := by sorry
theorem weights_exist (h : Tuple L T) : ∃ ms, Weights L T ms := by sorry
end Rook.Runs
