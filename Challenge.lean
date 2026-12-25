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
def Edge (x y : Word n) := Legal x ∧ Legal y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j
inductive Walk {α : Type} (E : α → α → Prop) (x : α) : α → Prop where
  | refl : Walk E x x
  | next {y z} : Walk E x y → E y z → Walk E x z
def permits (s : Word n) (i : Fin n) (a : Nat) :=
  a / 2 = s i ∧ (i.val = 0 → a = 0) ∧
  (∀ j : Fin n, i.val = j.val + 1 → a ≤ 2 * s j + 2) ∧
  (∀ j : Fin n, j.val = i.val + 1 → 2 * s j ≤ a + 1)
def demands (P : Fin n → Nat → Prop) (i : Fin n) (a : Nat) :=
  ∀ b, P i b → b = a
def capacity (P : Fin n → Nat → Prop) (c : Nat → Nat) :=
  (∀ i, ∃ a, P i a) ∧ ∀ a, tally (fun i => demands P i a) ≤ c a
def joint (s : Word n) (i j k : Fin n) (a : Nat) :=
  permits s k a ∧ permits (swap s i j) (flipAt i j k) a
def Link (c : Nat → Nat) (s t : Word n) :=
  ∃ i j, s i ≠ s j ∧ t = swap s i j ∧ capacity (joint s i j) c
end Rook
namespace Rook
variable {n : Nat} {x y : Word n} {k : Nat}
def UniqueAt (x : Word n) (k : Nat) (p : Fin n) :=
  x p = k ∧ ∀ i, x i = k → i = p
structure Boundary (x : Word n) (k : Nat) (p : Fin n) : Prop where
  uniq : UniqueAt x k p
  before : ∀ r : Fin n, r.val < p.val → x r < k
  after : ∃ q : Fin n, q.val = p.val + 1 ∧ x q = k + 1
def address (x : Word n) (s : Word n) : Prop := Walk (Link (mult x)) (layout x) s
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
def width : Code → Nat
  | [] => 0
  | r :: u => max r 1 + width u
theorem fixed_width {u v : Code} (h : width u = width v) : Walk Move u v ↔ sig u = sig v := by sorry
end Rook.Tiles
namespace Rook.Tail
variable {n : Nat}
def down (t : Word n) := ∀ i j : Fin n, i.val < j.val → t j ≤ t i
def put (t : Word n) (i : Fin n) (a : Nat) : Word n := fun j => if j = i then a else t j
def Trade (lo hi : Nat) (p q : Nat × Word n) : Prop :=
  down p.2 ∧ down q.2 ∧ lo ≤ p.1 ∧ p.1 ≤ hi ∧ lo ≤ q.1 ∧ q.1 ≤ hi ∧
  ∃ i, p.1 ≠ p.2 i ∧ q.1 = p.2 i ∧ q.2 = put p.2 i p.1
end Rook.Tail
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
end Rook.Barrier
namespace Rook.Short
open Barrier
variable {n : Nat} {x y : Word n} {a b i j : Fin n}
def Stuck (x : Word n) : Prop :=
  ∀ i j, i.val < j.val → x j < x i → Rise (swap x i j) → False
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
structure Slice (M : Nat) (x : Word n) : Prop where
  legal : Legal x
  bound : ∀ i, x i ≤ M
  last : ∀ i, i.val+1 = n → x i = M
def Locked (x : Word n) : Prop :=
  ∃ (k : Nat) (p q : Fin n), p.val < q.val ∧ x p = k ∧ x q = k ∧ Admissible k p q x
variable {M : Nat}
def Transfer (M : Nat) (x y : Word n) := Slice M x ∧ Slice M y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j
end Rook.Short
namespace Rook
namespace Finite
variable {α β : Type}
def Lists (P : α → Prop) (l : List α) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ P x
def Size (P : α → Prop) (s : Nat) : Prop :=
  ∃ l, Lists P l ∧ l.length = s
end Finite
variable {n : Nat} {x y s t : Word n}
open Finite
def Least (P : Word n → Prop) (s : Word n) :=
  P s ∧ ∀ i : Fin n, ∀ t, P t → (∀ j : Fin n, j.val < i.val → s j = t j) → s i ≤ t i
def Fills (x s z : Word n) := Legal z ∧ mult z = mult x ∧ layout z = s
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
end Rook.Finite
namespace Rook.Finite
variable {α : Type}
def Rows (A : Nat → α → Prop) (defaultValue : α) (keys : List Nat) (z : Nat → α) :=
  (∀ k ∈ keys, A k (z k)) ∧ ∀ k, k ∉ keys → z k = defaultValue
end Rook.Finite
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
def binary (n k : Nat) : Word n := fun i => if i.val < k then 0 else 1
def Lengths (M : Nat) (c : Nat → Nat) (n : Nat) := ∃ x : Word n, Vertex M c x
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
def part (b : Nat × Nat) : Code :=
  if b.2-b.1=2 then [1,1] else [b.2-b.1]
def scan (q : Nat) (u : Code) := (drops q u).flatMap part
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
def gap : Nat → Nat
  | 0 => 1
  | n+1 => 2^n
def coeff : Nat → Nat → Nat
  | 0,h => gap h
  | j+1,h => ((List.range (h+1)).map fun i => gap i * coeff j (h-i)).sum
def core : Code → Code
  | [] => []
  | 0::u => core u
  | (a+1)::u => (a+1)::core u
def lead : Code → Nat
  | [] => 0
  | 0::u => lead u + 1
  | (_+1)::_ => 0
end Rook.Tiles
namespace Rook.Tiles
def candidates : Nat → Nat → List Code
  | 0,_ => [[]]
  | n+1,b => []::(List.range b).flatMap (fun a => (candidates n b).map (List.cons a))
end Rook.Tiles
namespace Rook.Census
open Tiles
def Bounds (q : Nat) : Code → Prop
  | [] => True
  | a::u => a ≤ q ∧ Bounds (a+1) u
end Rook.Census
namespace Rook.Census
open Tiles
def second (a b : Nat) : Code → Code → Bool
  | x::u,y::v => if x=y then second a b u v else x==b && y==a && u==v
  | _,_ => false
end Rook.Census
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat}
def Increasing (x : Word n) := ∀ i j, i.val ≤ j.val → x i ≤ x j
def CanLower (x : Word n) (c : Nat → Nat) (i : Fin n) :=
  0 < x i ∧ mult x (x i-1) < c (x i-1) ∧ ∀ j, j.val < i.val → x j < x i
def Stable (x : Word n) (c : Nat → Nat) :=
  ∀ i j : Fin n, j.val=i.val+1 → CanLower x c i → x i ≠ x j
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
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat}
def reflect (M : Nat) (x : Word n) : Word n := fun i => M-x i.rev
def mirror (M : Nat) (c : Nat → Nat) := fun i => if i≤M then c (M-i) else c i
end Rook.Local
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x : Word n} {c : Nat → Nat}
def total (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total c i + c i
def Cuts (n M : Nat) (c f : Nat → Nat) :=
  f 0=0 ∧ f (M+1)=n ∧ ∀ i, i≤M → f i < f (i+1) ∧ f (i+1) ≤ f i+c i
def Gives (M : Nat) (c : Nat → Nat) (x : Word n) : Option (Nat × Nat) → Prop
  | none => ∀ p q, ¬ Mark M c x p q
  | some z => ∃ p q, Mark M c x p q ∧ p.val=z.1 ∧ suffix q=z.2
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
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A u v : Code} {n M : Nat} {x y : Word n}
theorem part_iff (l : A.length=M+1) (x : Word n) : Part A (List.ofFn x) ↔ Vertex M (freq A) x := by sorry
theorem local_step (l : A.length=M+1) : D A (List.ofFn x) (List.ofFn y) ↔ Step M (freq A) x y := by sorry
theorem local_path (l : A.length=M+1) (x y : Word n) : Walk (D A) (List.ofFn x) (List.ofFn y) ↔ Walk (Step M (freq A)) x y := by sorry
theorem cover (p : Part A u) {i : Nat} (b : i<A.length) : 0<u.count i := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert
variable {A L R u v w t : Code} {p q r d k a b i : Nat}
def Flow : Nat → Nat → Code → Prop
  | p,q,[] => q≤p
  | p,q,a::u => a≤p ∧ Flow (a+1) q u
def add (d : Nat) (u : Code) := u.map (fun i => d+i)
def Fits (A u : Code) := ∀ i, u.count i≤freq A i
theorem left_band (e : Thick A) (l : p+A.length≤A.sum) : ∃ u w, Fits A (u++w) ∧ u.length+p=A.sum ∧ w.length=p ∧ Flow 0 A.length u ∧ Flow A.length A.length w ∧ (p+A.length=A.sum → Flow 0 A.length w) := by sorry
theorem right_band (e : Thick A) (lo : A.length≤q) (hi : p+q≤A.sum) : ∃ v t, Fits A (v++t) ∧ v.length=p ∧ t.length=q ∧ Flow 0 0 v ∧ Flow 0 A.length t := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {L R A : Code} {n M d a k : Nat} {x y : Word n} {c : Nat → Nat}
def squeeze (k d i : Nat) := min (d+1) (i+1-k)
def cap (L R : Code) (d i : Nat) :=
  if i=0 then L.sum else if i=d+1 then R.sum else 2
def profileOf (L R : Code) (d : Nat) := L ++ List.replicate d 2 ++ R
theorem collapsed (l : L≠[]) (r : R≠[]) (e : (profileOf L R d).length=M+1) (v : Vertex M (freq (profileOf L R d)) x) : Vertex (d+1) (cap L R d) (squeeze L.length d ∘ x) := by sorry
theorem compress_path (l : L≠[]) (r : R≠[]) (e : (profileOf L R d).length=M+1) (w : Walk (Step M (freq (profileOf L R d))) x y) : Walk (Step (d+1) (cap L R d)) (squeeze L.length d ∘ x) (squeeze L.length d ∘ y) := by sorry
theorem compress_sorted (f : Increasing x) (k d : Nat) : Increasing (squeeze k d ∘ x) := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A L R u v w t : Code} {p q h n M k d i : Nat} {x : Word n}
def bar (k d : Nat) := add k (List.range d)
def expanded (k d : Nat) (u w v t : Code) :=
  u ++ bar k d ++ (add (k+d) v ++ w) ++ bar k d ++ add (k+d) t
theorem expand (l : Thick L) (r : Thick R) (len : (profileOf L R d).length=M+1) (eq : n+h=L.sum+d*2+R.sum) (pl : L.length≤p) (pr : p≤L.sum) (ql : R.length≤q) (qr : q+h≤R.sum) : ∃ x : Word n, Vertex M (freq (profileOf L R d)) x ∧ ∃ u s t, u.length=p ∧ t.length=q ∧ List.ofFn (squeeze L.length d ∘ x)=u++(bar L.length d).map (squeeze L.length d) ++s++(bar L.length d).map (squeeze L.length d)++t := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {L R : Code} {n h M : Nat}
abbrev Index := Nat × Nat
def Solo (L R : Code) (h : Nat) (z : Index) :=
  (L.length≤z.1 ∧ z.1+h<L.sum) ∧ (R.length≤z.2 ∧ z.2+h<R.sum)
def Box (L R : Code) (h : Nat) (z : Index) :=
  (L.length≤z.1 ∧ z.1+h≤L.sum) ∧ (R.length≤z.2 ∧ z.2+h≤R.sum)
def Duo (L R : Code) (h : Nat) (z : Index) :=
  Box L R h z ∧ (h=0 → z≠(L.sum,R.sum))
def extra (L : Code) := L.sum-L.length
theorem solo_count (L R : Code) (h : Nat) : Size (Solo L R h) ((extra L-h)*(extra R-h)) := by sorry
theorem duo_count (l : Thick L) (r : Thick R) (h : Nat) : Size (Duo L R h) ((extra L+1-h)*(extra R+1-h) - if h=0 then 1 else 0) := by sorry
def Marked (L R : Code) (z : Index) (x : Word n) :=
  Gives 2 (cap L R 1) (squeeze L.length 1 ∘ x) (some z)
def Joined (L R : Code) (z : Index) (x : Word n) :=
  ∃ p j, Joint (cap L R 2) (squeeze L.length 2 ∘ x) p j ∧ p.val=z.1 ∧ suffix j=z.2
theorem solo_lift (l : Thick L) (r : Thick R) (len : (profileOf L R 1).length=M+1) (eq : n+h=(profileOf L R 1).sum) (z : Index) (a : Solo L R h z) : ∃ x : Word n, Vertex M (freq (profileOf L R 1)) x ∧ Marked L R z x := by sorry
theorem duo_lift (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[]) (len : (profileOf L R 2).length=M+1) (eq : n+h=(profileOf L R 2).sum) (z : Index) (a : Duo L R h z) : ∃ x : Word n, Vertex M (freq (profileOf L R 2)) x ∧ Joined L R z x := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {L R A : Code} {d n h M m : Nat} {x y : Word n}
def Outside (A : Code) (n : Nat) (C : Block) :=
  Loc A C ∧ (∃ x : Word n, C (List.ofFn x)) ∧
  ∀ y : Word n, Increasing y → ¬C (List.ofFn y)
def AtLeast (A : Code) (n m : Nat) :=
  ∃ P, Size P m ∧ ∀ C, P C → Outside A n C
theorem solo_bound (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[]) (eq : n+h=(profileOf L R 1).sum) : AtLeast (profileOf L R 1) n ((extra L-h)*(extra R-h)) := by sorry
theorem duo_bound (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[]) (eq : n+h=(profileOf L R 2).sum) : AtLeast (profileOf L R 2) n ((extra L+1-h)*(extra R+1-h) - if h=0 then 1 else 0) := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A L R : Code} {M : Nat}
def InteriorTwo (A : Code) :=
  ∃ i, 0<i ∧ i+1<A.length ∧ freq A i=2
theorem full_split (a : Thick A) (e : InteriorTwo A) : ∃ u v, Part A u ∧ Part A v ∧ u.length=A.sum ∧ v.length=A.sum ∧ ¬Walk (D A) u v := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A B H u v t u' v' t' : Code} {L : List Code} {k i : Nat}
def Positions (A u v : Code) :=
  ∀ i, i+1<A.length → freq A i=1 → u.idxOf i=v.idxOf i
theorem cut_positions (a : Thick A) (b : B≠[]) (d : Data A B u v t) (f : Data A B u' v' t') : Positions (A++1::B) (glue A.length u v t) (glue A.length u' v' t') ↔ u.length=u'.length ∧ Positions B v v' := by sorry
def Simple (A : Code) := ∀ u v, Part A u → Part A v → u.length=v.length → Walk (D A) u v
def Distinguish (A : Code) :=
  ∀ u v, Global A u → Global A v → (Walk (G A) u v ↔ Positions A u v)
theorem pos_iff (p : Plan B L H) : Distinguish B ↔ ∀ A∈L, Simple A := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A B H u v : Code} {L : List Code} {n M : Nat}
def Doubled (A : Code) := ∀ i∈A, i=2
def Direct (A : Code) := A.length≤4 ∨ Doubled A
theorem simple_iff (a : Thick A) (d : Direct A) : Simple A ↔ ¬InteriorTwo A := by sorry
theorem positions_criterion (p : Plan B L H) (d : ∀ A∈L, Direct A) : Distinguish B ↔ ∀ A∈L, ¬InteriorTwo A := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert
variable {A u v w : Code} {a b q d : Nat}
theorem doubled_test (a : Doubled A) (p : Part A u) (r : Part A v) : Walk (D A) u v ↔ Tiles.scan 0 u=Tiles.scan 0 v := by sorry
theorem scan_bound (q : Nat) (u : Code) : (Tiles.scan q u).length≤2*u.length := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {n M : Nat} {c : Nat → Nat} {x y : Word n} {p q i j : Fin n}
def spots (x : Word n) (a : Nat) :=
  (List.finRange n).filter (fun i => x i==a)
theorem spots_size (x : Word n) (a : Nat) : (spots x a).length=mult x a := by sorry
def pairs (x : Word n) (b : Nat) :=
  (spots x 1).flatMap (fun p => (spots x b).map (Prod.mk p))
theorem pairs_size (x : Word n) (b : Nat) : (pairs x b).length=mult x 1*mult x b := by sorry
def singleOK (M : Nat) (c : Nat → Nat) (p q : Fin n) :=
  decide (p.val<q.val ∧ p.val+2+budget M c<n ∧ suffix q+2+c 0<n)
def jointOK (c : Nat → Nat) (x : Word n) (p j : Fin n) :=
  if h : p.val+1<n then
    decide (p.val+4+c 3≤n ∧ suffix j+4+c 0≤n ∧
      0<p.val ∧ p.val+3<j.val ∧ j.val+1<n ∧
      x ⟨p.val+1,h⟩=2 ∧ x ⟨j.val-1,Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩=1)
  else false
def options (x : Word n) (b : Nat) (f : Fin n → Fin n → Bool) :=
  (pairs x b).filter (fun z => f z.1 z.2)
def readPair (l : List (Fin n × Fin n)) : Option Index :=
  l.head?.map (fun z => (z.1.val,z.2.val))
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {n M : Nat} {c : Nat → Nat} {x y : Word n}
inductive Mode where
  | ordinary | single | reverse | joint
  deriving DecidableEq
def mode (M : Nat) (c : Nat → Nat) : Mode :=
  if M=3 ∧ c 2=2 then (if c 1=2 then .joint else .reverse)
  else if 2≤M ∧ c 1=2 then .single else .ordinary
def ValidMode (M : Nat) (c : Nat → Nat) : Mode → Prop
  | .ordinary => ∀ i, 0<i → i<M → 3≤c i
  | .single => One M c
  | .reverse => One M (mirror M c)
  | .joint => M=3 ∧ Both c
theorem dispatch (a : ∀ i, i≤M → 2≤c i) (b : M≤3) : ValidMode M c (mode M c) := by sorry
def shortKey (M : Nat) (c : Nat → Nat) (x : Word n) : Mode → Option Index
  | .ordinary => none
  | .single => readPair (options x 1 (singleOK M c))
  | .reverse => readPair (options (reflect M x) 1 (singleOK M (mirror M c)))
  | .joint => readPair (options x 2 (jointOK c x))
def tests (M : Nat) (x : Word n) : Mode → Nat
  | .ordinary => 0
  | .single => (pairs x 1).length
  | .reverse => (pairs (reflect M x) 1).length
  | .joint => (pairs x 2).length
theorem four (m : Mode) (o : ValidMode M c m) (v : Vertex M c x) : tests M x m≤4 := by sorry
theorem short_test (a : ∀ i, i≤M → 2≤c i) (b : M≤3) (v : Vertex M c x) (w : Vertex M c y) (m : Mode) (o : ValidMode M c m) : Walk (Step M c) x y ↔ shortKey M c x m=shortKey M c y m := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local
variable {A B H u v t u' v' t' : Code} {n M : Nat} {L : List Code}
abbrev Label := Nat × (Option Index ⊕ Code)
def asWord (u : Code) : Word u.length :=
  let a := u.toArray
  fun i => a[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.size_toArray.symm)
def label (A u : Code) : Label :=
  (u.length,if A.length≤4 then
    .inl (shortKey (A.length-1) (freq A) (asWord u) (mode (A.length-1) (freq A)))
    else .inr (Tiles.scan 0 u))
theorem label_iff (a : Thick A) (d : Direct A) (p : Part A u) (r : Part A v) : Walk (D A) u v ↔ label A u=label A v := by sorry
def read (base d : Nat) (w : Code) : Code × Code :=
  let low := fun i => decide (i<base+d)
  ((w.takeWhile low).map (fun i => i-base),(w.dropWhile low).tail)
def labels : List Code → Nat → Code → List Label
  | [],_,_ => []
  | A::L,b,w =>
    let z := read b A.length w
    label A z.1 :: labels L (b+A.length+1) z.2
theorem direct (p : Plan B L H) (m : ∀ A∈L, Direct A) (f : Global B u) (g : Global B v) : Walk (G B) u v ↔ labels L 0 u=labels L 0 v := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert
variable {A B H u : Code} {L : List Code}
def parse : Code → List Code × Code
  | [] => ([],[])
  | a::B =>
    if B=[] then ([],[a]) else
    let z := parse B
    if a=1 then ([]::z.1,z.2) else
    match z.1 with
    | [] => ([],a::z.2)
    | R::L => ((a::R)::L,z.2)
theorem parse_eq (p : Plan B L H) : parse B=(L,H) := by sorry
def classify (B u : Code) := labels (parse B).1 0 u
theorem classify_iff (p : Plan B L H) (m : ∀ A∈L, Direct A) {v : Code} (f : Global B u) (g : Global B v) : Walk (G B) u v ↔ classify B u=classify B v := by sorry
def localCost (A u : Code) :=
  2*A.length+4*u.length+4+
    if A.length≤4 then 3*u.length+tests (A.length-1) (asWord u) (mode (A.length-1) (freq A))
    else u.length+(Tiles.scan 0 u).length
theorem local_linear (a : Thick A) (p : Part A u) : localCost A u≤2*A.length+7*u.length+8 := by sorry
def runCost : List Code → Nat → Code → Nat
  | [],_,_ => 0
  | A::L,b,w =>
    let z := read b A.length w
    localCost A z.1+runCost L (b+A.length+1) z.2
theorem run_linear (p : Plan B L H) (f : Global B u) (b : Nat) (t : Code) : runCost L b (add b u++t)≤2*B.length+8*u.length := by sorry
def scanCost (B u : Code) := 2*u.length+2*B.length+runCost (parse B).1 0 u
theorem linear (p : Plan B L H) (f : Global B u) : scanCost B u≤14*u.length := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
variable {A B H u v : Code} {n d s t m : Nat} {L : List Code}
def tree (s d : Nat) := ((List.range s).map (fun i => d^(i+1))).sum
theorem candidate_size (s d : Nat) : (Tiles.candidates s d).length=tree s d+1 := by sorry
theorem exact_bound (a : A≠[]) (p : Size (Part A) m) : m≤tree A.sum A.length := by sorry
def attempts (d n : Nat) := n*n+n*d
theorem moves_bound (a : Thick A) (p : Part A u) : attempts A.length u.length ≤ 2*(A.sum^2) := by sorry
def job (s d : Nat) :=
  (tree s d+1) * ((1+2*(s^2)) * ((tree s d+1)*(s+1)))
def jobs (L : List Code) := (L.map (fun A => job A.sum A.length)).sum
theorem job_bound (p : Plan B L H) (f : Global B u) (l : ∀ A∈L, A.sum≤s) : jobs L≤u.length*job s s := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
theorem two_loc : Size (Loc [2]) 2 := by sorry
def family (r : Nat) := assemble (List.replicate r [2]) [1]
theorem exponential (r : Nat) : (family r).sum=3*r+1 ∧ Size (Comps (family r)) (2^r) := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A B u v : Code} {n m k : Nat}
def Scatter (v : Code) (k : Nat) (u : Code) := trim u=v ∧ u.count 0=k
def layouts : Code → Nat
  | [] => 1
  | a::A => layouts A*choose (A.sum+a) a
theorem arrangements (A : Code) : Size (Content A) (layouts A) := by sorry
def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n*(n+1)
theorem multinomial (A : Code) : layouts A*(A.map fact).prod=fact A.sum := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
variable {A : Code} {r m n : Nat}
theorem dominant (h : m∈A) (e : m+r=A.sum) : layouts A≤A.sum^r := by sorry
theorem balanced (r : Nat) : 2^r≤layouts [r,r] := by sorry
theorem pair_arrangements (x : Word n) (b : Code) (p : ∀ k, freq b k=mult x (2*k)+mult x (2*k+1)) : Size (fun u : Code => ∀ k, u.count k=mult x (2*k)+mult x (2*k+1)) (layouts b) ∧ layouts b*(b.map fact).prod=fact n := by sorry
def probes (n : Nat) := (List.finRange n).flatMap (fun i =>
  (List.finRange n).map (Prod.mk i))
theorem probe_count (n : Nat) : (probes n).length=n^2 := by sorry
def trieVisits : Code → Nat
  | [] => 0
  | _::u => trieVisits u+1
theorem trie_steps (u : Code) : trieVisits u=u.length := by sorry
def trial (u : Code) := u.length+trieVisits u+2*(u.length-1)+u.length+u.length
theorem quotient_work (S : Nat) (u : Code) : S*(probes u.length).length=S*u.length^2 ∧ S*(probes u.length).length*trial u≤S*u.length^2*(6*u.length) := by sorry
end Rook.Runs
namespace Rook.Runs
open Rook.Insert Finite
def firstFour : Word 4 := [0,0,1,2].get
def otherFour : Word 4 := [0,1,2,0].get
theorem four_words (x : Word 4) : (Legal x ∧ mult x=mult firstFour) ↔ (x=firstFour ∨ x=otherFour) := by sorry
theorem isolated_four (x : Word 4) : (Walk Edge firstFour x ↔ x=firstFour) ∧ (Walk Edge otherFour x ↔ x=otherFour) := by sorry
theorem conflict : swap (layout firstFour) 2 3=layout otherFour ∧ ¬capacity (joint (layout firstFour) 2 3) (mult firstFour) := by sorry
end Rook.Runs
namespace Rook.Stats
open Rook.Insert Finite Runs
def rootCount : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,q => ((List.range (q+1)).map fun i => rootCount n (i+1)).sum
theorem root_size (n q : Nat) : Size (fun u : Code => u.length=n ∧ Census.Bounds q u) (rootCount n q) := by sorry
theorem root_rows : (List.range 13).map (fun i => rootCount (i+1) 0)= [1,2,5,14,42,132,429,1430,4862,16796,58786,208012,742900] := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Finite Runs
def inc : Nat → Code → Code
  | 0,[] => [1]
  | 0,a::c => (a+1)::c
  | i+1,[] => 0::inc i []
  | i+1,a::c => a::inc i c
def freeWays (f : Code) := (f.map Nat.succ).prod
def motifs : Nat → Nat → Code → Nat
  | 0,_,f => freeWays f
  | 1,q,f => ((List.range (q+1)).map fun i => freeWays (inc i f)).sum
  | n+2,q,f => ((List.range (q+1)).map fun i =>
      motifs (n+1) i (inc i f)+motifs n (i+1) f).sum
theorem layout_rows : (List.range 13).map (fun i => motifs i 0 [])= [1,2,4,10,27,76,221,656,1979,6048,18680,58206,182705] := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite Census
variable {n q a i : Nat} {u v f : Code}
abbrev Record := Code × (Nat → Nat)
def half (u : Code) := u.map (fun a => a/2)
def mass (u : Code) (i : Nat) := u.count (2*i)
def FitsEven (f u : Code) (b : Nat → Nat) :=
  ∀ i, mass u i≤b i ∧ b i≤mass u i+freq f i
def View (n q : Nat) (f : Code) (z : Record) :=
  ∃ u, u.length=n ∧ Bounds (2*q+1) u ∧ half u=z.1 ∧ FitsEven f u z.2
def prepend (a : Nat) (z : Record) : Record := (a::z.1,z.2)
def bump (a : Nat) (b : Nat → Nat) := fun i => b i + if i=a then 1 else 0
def rise (a : Nat) (z : Record) : Record := (a::(a+1)::z.1,bump (a+1) z.2)
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite Census
variable {n q a i : Nat} {u f : Code} {z : Record}
def starts (z : Record) := z.1.headD 0
def freeBranch (n a : Nat) (f : Code) (z : Record) :=
  ∃ y, View n a (inc a f) y ∧ prepend a y=z
def upBranch (n a : Nat) (f : Code) (z : Record) :=
  n≠0 ∧ ∃ y, View (n-1) (a+1) f y ∧ rise a y=z
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Finite Runs Census
variable {q n a : Nat} {f : Code}
theorem view_count (n q : Nat) (f : Code) : Size (View n q f) (motifs n q f) := by sorry
def ProfileLayout (n : Nat) (z : Record) :=
  ∃ x : Word n, Legal x ∧ List.ofFn (layout x)=z.1 ∧ (fun i => mult x (2*i))=z.2
theorem layout_size (n : Nat) : Size (ProfileLayout (n+1)) (motifs n 0 []) := by sorry
theorem profile_layout_key {x y : Word n} : (layout x=layout y ∧ (fun i => mult x (2*i))=(fun i => mult y (2*i))) ↔ (layout x=layout y ∧ mult x=mult y) := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Local Finite
variable {A : Code} {n M h r : Nat} {c : Nat → Nat}
def cutClass (A : Code) (n : Nat) (C : Block) :=
  Loc A C ∧ ∃ u, C u ∧ u.length=n
def Cardinal (n M : Nat) (c : Nat → Nat) (r : Nat) :=
  ∃ R : Word n → Option Index → Prop,
    (∀ x, Vertex M c x → ∃ z, R x z) ∧
    (∀ x y a b, Vertex M c x → Vertex M c y → R x a → R y b →
      (Walk (Step M c) x y ↔ a=b)) ∧
    Size (fun a => ∃ x, Vertex M c x ∧ R x a) r
def TwoTag (c : Nat → Nat) (x : Word n) : Option Index → Prop
  | none => ∀ p j, ¬Joint c x p j
  | some z => ∃ p j, Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Local Finite
variable {A u : Code} {n M h r : Nat} {c : Nat → Nat}
def singles (M : Nat) (c : Nat → Nat) (h : Nat) :=
  1+(c 0-1-h)*(budget M c-(M-1)-h)
def pieces (M : Nat) (c : Nat → Nat) (h : Nat) : Mode → Nat
  | .ordinary => 1
  | .single => singles M c h
  | .reverse => singles M (mirror M c) h
  | .joint => 1+((c 0-h)*(c 3-h) - if h=0 then 1 else 0)
def sliceNum (A : Code) (h : Nat) :=
  pieces (A.length-1) (freq A) h (mode (A.length-1) (freq A))
def shortNum (A : Code) :=
  ((List.range (A.sum-A.length+1)).map (sliceNum A)).sum
noncomputable def classLen (C : Block) : Nat :=
  open Classical in if h : ∃ u,C u then (Classical.choose h).length else 0
theorem short_count (a : Thick A) (s : A.length≤4) : Size (Loc A) (shortNum A) := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A B u : Code}
def heads (l : Code) (w : List Code) :=
  l.flatMap (fun a => w.map (List.cons a))
def boxes : Code → List Code
  | [] => [[]]
  | a::A => heads (List.range' 1 a) (boxes A)
def contentOf (d : Nat) (u : Code) := (List.range d).map (fun i => u.count i)
def boxNum (A : Code) := ((boxes A).map coreCount).sum
theorem part_count (A : Code) : Size (Part A) (boxNum A) := by sorry
end Rook.Stats
namespace Rook.Stats
open Runs Finite
theorem partition0 : Size (Loc [3,2,2,2,2]) 23 := by sorry
end Rook.Stats
namespace Rook.Stats
open Runs Finite
theorem partition1 : Size (Loc [2,3,2,2,2]) 17 := by sorry
end Rook.Stats
namespace Rook.Stats
open Runs Finite
theorem partition2 : Size (Loc [2,2,3,2,2]) 17 := by sorry
end Rook.Stats
namespace Rook.Stats
open Runs Finite
theorem partition3 : Size (Loc [2,2,2,3,2]) 17 := by sorry
end Rook.Stats
namespace Rook.Stats
open Runs Finite
theorem partition4 : Size (Loc [2,2,2,2,3]) 23 := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A : Code} {d b s : Nat}
def tuples (b : Nat) : Nat → List Code
  | 0 => [[]]
  | d+1 => heads (List.range' 2 (b-1)) (tuples b d)
def domain (b s d : Nat) := (tuples b d).filter (fun A => A.sum≤s)
theorem domain_lists (b s d : Nat) : Lists (fun A => A.length=d ∧ (∀ i∈A, 2≤i ∧ i≤b) ∧ A.sum≤s) (domain b s d) := by sorry
def cuts (A : Code) := (List.range A.length).flatMap (fun i =>
  ([1,2] : Code).filterMap (fun k =>
    if 0<i ∧ i+k<A.length ∧ (A.drop i).take k=List.replicate k 2 then some (i,k) else none))
theorem cuts_list (A : Code) : Lists (fun z : Index => 0<z.1 ∧ z.1+z.2<A.length ∧ (z.2=1 ∨ z.2=2) ∧ (A.drop z.1).take z.2=List.replicate z.2 2) (cuts A) := by sorry
def testSet (d : Nat) := (domain 3 13 d).filter (fun A => !(cuts A).isEmpty)
def shortRow (d : Nat) :=
  let l := domain 6 15 d
  (l.length,(l.map boxNum).sum,(l.map shortNum).sum)
def wideRow (d : Nat) :=
  let l := testSet d
  (l.length,(l.map (fun A => (cuts A).length)).sum,(l.map boxNum).sum)
theorem short_rows : [1,2,3,4].map shortRow= [(5,20,20),(25,3341,175),(115,371165,1476),(270,1152708,6442)] := by sorry
theorem wide_rows : [5,6].map wideRow=[(25,61,14975),(7,39,3275)] := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A B H : Code} {L : List Code}
theorem double_count (a : Doubled A) : Size (Loc A) (Tiles.number A.length) := by sorry
def localNum (A : Code) :=
  if A.length≤4 then shortNum A else
  if A.sum=10 then 16 else
  if freq A 0=3 ∨ freq A 4=3 then 23 else 17
theorem runs_small (a : Thick A) (l : A.sum≤11) : Size (Loc A) (localNum A) := by sorry
def componentNum (A : Code) := ((parse A).1.map localNum).prod
theorem profile_count (p : Positive A) (e : A≠[]) (s : A.sum≤13) : Size (Comps A) (componentNum A) := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {n : Nat} {A u : Code}
def more : Code → Code
  | [] => []
  | a::A => (a+1)::A
def profiles : Nat → List Code
  | 0 => [[1]]
  | n+1 => (profiles n).map (List.cons 1) ++ (profiles n).map more
theorem profile_lists (n : Nat) : Lists (fun A => Positive A ∧ A.sum=n+1) (profiles n) := by sorry
theorem profiled (l : u.length=n+1) (b : Census.Bounds 0 u) : ∃ A∈profiles n, Global A u := by sorry
theorem profile_uniq {B : Code} (p : Positive A) (q : Positive B) (v : Global A u) (w : Global B u) : A=B := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {n : Nat} {A u : Code}
def supportedCase (A : Code) :=
  (parse A).1.all (fun B => decide (B.length≤4) || B.all (fun i => i==2))
theorem supported_iff (A : Code) : supportedCase A=true ↔ ∀ B∈(parse A).1, Direct B := by sorry
theorem direct_agreement (p : Positive A) (e : A≠[]) (s : supportedCase A=true) {v : Code} (f : Global A u) (g : Global A v) : Walk (G A) u v ↔ classify A u=classify A v := by sorry
def censusRow (n : Nat) :=
  let ps := profiles n
  let cc := ps.map componentNum
  [rootCount (n+1) 0,ps.length,motifs n 0 [],cc.sum,cc.countP (fun a => a>1),
    cc.max?.getD 0,((ps.filter supportedCase).map highCount).sum]
theorem census_exact (n : Nat) (b : n+1≤13) : ∀ A∈profiles n, Size (Global A) (highCount A) ∧ Size (Comps A) (componentNum A) := by sorry
theorem complete_rows : (List.range 13).map censusRow=[ [1,1,1,1,0,1,1], [2,2,2,2,0,1,2], [5,4,4,4,0,1,5], [14,8,10,9,1,2,14], [42,16,27,21,4,3,42], [132,32,76,50,12,4,132], [429,64,221,120,31,5,429], [1430,128,656,290,74,6,1430], [4862,256,1979,704,168,9,4862], [16796,512,6048,1716,369,12,16796], [58786,1024,18680,4195,792,16,58786], [208012,2048,58206,10279,1672,22,208012], [742900,4096,182705,25230,3487,29,740956]] := by sorry
end Rook.Stats
namespace Rook.Stats
open Rook.Insert Runs Finite
def totalRows (l : List (Nat × Nat × Nat)) :=
  ((l.map Prod.fst).sum,(l.map fun a => a.2.1).sum,(l.map fun a => a.2.2).sum)
theorem short_totals : totalRows ([1,2,3,4].map shortRow)=(415,1527234,8113) := by sorry
theorem wide_totals : totalRows ([5,6].map wideRow)=(32,100,18250) := by sorry
theorem short_exact {d : Nat} (s : d≤4) (A : Code) (h : A∈domain 6 15 d) : Size (Part A) (boxNum A) ∧ Size (Loc A) (shortNum A) := by sorry
theorem wide_exact (d : Nat) (A : Code) : A∈testSet d ↔ A.length=d ∧ (∀ i∈A, 2≤i ∧ i≤3) ∧ A.sum≤13 ∧ ∃ z : Index, 0<z.1 ∧ z.1+z.2<A.length ∧ (z.2=1 ∨ z.2=2) ∧ (A.drop z.1).take z.2=List.replicate z.2 2 := by sorry
theorem table_meaning (n : Nat) (s : n+1≤13) : Size (fun u : Code => u.length=n+1 ∧ Census.Bounds 0 u) (rootCount (n+1) 0) ∧ Lists (fun A => Positive A ∧ A.sum=n+1) (profiles n) ∧ Size (ProfileLayout (n+1)) (motifs n 0 []) ∧ (∀ A∈profiles n, Size (Global A) (highCount A) ∧ Size (Comps A) (componentNum A)) ∧ (∀ A∈profiles n, supportedCase A=true → ∀ u v, Global A u → Global A v → (Walk (G A) u v ↔ classify A u=classify A v)) := by sorry
end Rook.Stats
namespace Rook.Model
variable {n : Nat} {x y h : Word n}
def Board (h : Word n) := ∀ i j, j.val=i.val+1 → h i≤h j
def Bounded (h : Word n) := ∀ i, h i≤i.val
def complement (h : Word n) : Word n := fun i => i.val-h i
def signed (h : Word n) : Fin n → Int := fun i => (i.val : Int)-h i
def pad (p : Nat) (h : Word n) : Word (p+n) := Fin.addCases (fun _ => 0) h
theorem padding (p : Nat) (h : Word n) : (∀ i : Fin p, signed (pad p h) (i.castAdd n)=i.val) ∧ (∀ i : Fin n, signed (pad p h) (i.natAdd p)=signed h i+p) := by sorry
theorem pad_ok (p : Nat) (b : Board h) (l : ∀ i, h i≤p) : Board (pad p h) ∧ Bounded (pad p h) := by sorry
theorem pad_exists (b : Board h) : ∃ p, Board (pad p h) ∧ Bounded (pad p h) := by sorry
theorem board_word (b : Board h) (l : Bounded h) : Legal (complement h) ∧ complement (complement h)=h := by sorry
theorem word_board (f : Legal x) : Board (complement x) ∧ Bounded (complement x) ∧ complement (complement x)=x := by sorry
def Transfer (h k : Word n) :=
  ∃ i j, h i≠k i ∧ h j≠k j ∧ i≠j ∧ h i+h j=k i+k j ∧
    ∀ a, a≠i → a≠j → h a=k a
theorem transfer (l : Legal x) (r : Legal y) (e : mult x=mult y) : Edge x y ↔ Transfer (complement x) (complement y) := by sorry
end Rook.Model
namespace Rook
variable {n : Nat}
def First (P : Fin n → Prop) (i : Fin n) := P i ∧ ∀ k, P k → i.val≤k.val
theorem first_pos (P : Fin n → Prop) (f : ∃ i, P i) : ∃ i, First P i := by sorry
theorem first_eq {P : Fin n → Prop} {i j : Fin n} (h : First P i) (k : First P j) : i=j := by sorry
def FixStep (P : Fin n → Nat → Prop) (x y : Word n) := Edge x y ∧
  ∃ i a j, First (fun k => ¬P k (x k)) i ∧ P i a ∧
    First (fun k => x k=a ∧ ¬demands P k a) j ∧ y=swap x i j
theorem unique_fix {s x y z : Word n} {P : Fin n → Nat → Prop} (sub : ∀ i a, P i a → permits s i a) (hx : layout x=s) (l : FixStep P x y) (r : FixStep P x z) : y=z := by sorry
theorem least_repair (s : Word n) (P : Fin n → Nat → Prop) (sub : ∀ i a, P i a → permits s i a) (x : Word n) (hx : layout x = s) (lx : Legal x) (cap : capacity P (mult x)) : ∃ y, Walk (FixStep P) x y ∧ mult y = mult x ∧ ∀ k, P k (y k) := by sorry
end Rook
namespace Rook.Trace
variable {n : Nat} {s t x y z : Word n} {l r : List (Word n)}
def Route (E : Word n → Word n → Prop) (x : Word n) : List (Word n) → Word n → Prop
  | [], y => x = y
  | v::l, y => E x v ∧ Route E v l y
open Classical in
noncomputable def changes (x : Word n) : List (Word n) → List (Word n)
  | [] => []
  | v::l => if layout v = layout x then changes v l else layout v :: changes v l
theorem project_list (p : Route Edge x l y) : Route (Link (mult x)) (layout x) (changes x l) (layout y) := by sorry
theorem lift_list (lx : Legal x) (ly : Legal y) (m : mult x=mult y) (p : Route (Link (mult x)) (layout x) l (layout y)) : ∃ r, Route Edge x r y ∧ changes x r=l := by sorry
theorem exact_route (lx : Legal x) (ly : Legal y) (m : mult x=mult y) : Route (Link (mult x)) (layout x) l (layout y) ↔ ∃ r, Route Edge x r y ∧ changes x r=l := by sorry
end Rook.Trace
namespace Rook.Tiles
open Finite
def localWeight (d : Nat) (u : Code) := tailWeight 0 (residual 0 d u)
theorem unequal_five : Total (fun u => Double 0 5 u ∧ scan 0 u=[3,1,1]) (localWeight 5) 2 ∧ Total (fun u => Double 0 5 u ∧ scan 0 u=[1,3,1]) (localWeight 5) 1 ∧ scan 0 [0,0,1,1,2,2,3,3,4,4]=[1,1,1,1,1] := by sorry
end Rook.Tiles

namespace Rook.Runs
open Rook.Insert Finite
theorem component_bits {B H ms : Code} {L : List Code} {T : List Block} (p : Plan B L H) (h : Tuple L T) (w : Weights L T ms) : ms.prod * highCount H ≤ fact B.sum ∧ ms.prod * highCount H < 2 ^ (B.sum * B.sum + 1) := by sorry
end Rook.Runs
