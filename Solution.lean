module

public import Foundation

@[expose] public section

-- Insertion
namespace Rook.Insert
open Finite Local
abbrev Code := List Nat

def trim : Code → Code
  | [] => []
  | 0::u => trim u
  | (a+1)::u => a::trim u

/-- A zero can precede a one, or end the word if there is no last-letter condition. -/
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

theorem pascal (s k : Nat) :
    ways (s+1) (k+1) = ways (s+1) k + ways s (k+1) := by
  unfold ways
  rw [show s+1+(k+1)-1=s+k+1 by omega,show s+1+k-1=s+k by omega,
    show s+(k+1)-1=s+k by omega,choose]

theorem expansions (e : Bool) (v : Code) (k : Nat) :
    Size (Expands e v k) (ways (slots e v) k) := by
  induction k generalizing v with
  | zero =>
    rw [ways,choose_zero]
    apply (singleton (v.map Nat.succ)).congr
    intro u
    induction u generalizing v with
    | nil => simp [Expands,trim,Ink,eq_comm]
    | cons x u ih =>
      cases x with
      | zero =>
        cases v <;> simp [Expands]
      | succ a =>
        cases v with
        | nil => simp [Expands,trim]
        | cons b v =>
          have g := ih v
          simp only [Expands] at g
          simp [Expands,trim,Ink,g,and_assoc]
  | succ k ih =>
    induction v with
    | nil =>
      cases e with
      | false =>
        have z : ways (slots false []) (k+1) = 0 := by
          simp [ways,slots,choose_above]
        rw [z]
        apply zero
        rintro (_|⟨(_|a),u⟩) <;> simp [Expands,trim,Ink] <;> grind [front]
      | true =>
        have z : ways (slots true []) (k+1)=ways (slots true []) k := by
          simp [slots,ways,Nat.add_comm,choose_self]
        rw [z]
        apply ((ih []).image (List.cons 0) (by simp)).congr
        rintro (_|⟨(_|a),u⟩) <;> simp [Expands,trim,Ink] <;> grind [front]
    | cons a v tail =>
      have nonzero := tail.image (List.cons (a+1)) (by simp)
      by_cases h : a=0
      · subst a
        have z := (ih (0::v)).image (List.cons 0) (by simp)
        have eq : slots e (0::v)=slots e v+1 := by simp [slots];omega
        rw [eq] at z ⊢
        rw [pascal]
        apply (union z nonzero (by simp)).congr
        rintro (_|⟨(_|a),u⟩) <;> simp [Expands,trim,Ink] <;> grind [front]
      have eq : slots e (a::v)=slots e v := by simp [slots,h]
      rw [eq]
      apply nonzero.congr
      rintro (_|⟨(_|b),u⟩) <;> simp [Expands,trim,Ink] <;> grind [front]

def Track (e : Bool) (d : Nat) : Nat → Code → Prop
  | q, [] => e=true ∨ q=d
  | q, a::u => a≤q ∧ a<d ∧ Track e d (a+1) u

def freq (c : Code) (i : Nat) := c[i]?.getD 0

def Content (c u : Code) := ∀ i, u.count i=freq c i

def Words (start endOK : Bool) (c u : Code) :=
  Content c u ∧ Track endOK c.length (if start then c.length else 0) u

variable {e : Bool} {q d k : Nat} {u v c : Code}

theorem count_trim (i : Nat) (u : Code) :
    (trim u).count i=u.count (i+1) := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a <;> simp [trim,List.count_cons,ih]

theorem content_cons : Content (k::c) u ↔ u.count 0=k ∧ Content c (trim u) := by
  constructor
  · intro h
    exact ⟨h 0,fun i => by rw [count_trim];exact h (i+1)⟩
  rintro ⟨z,g⟩ i
  cases i with
  | zero => exact z
  | succ i => rw [←count_trim];exact g i

theorem content_nil : Content [] u ↔ u=[] := by
  constructor
  · intro h
    cases u with
    | nil => rfl
    | cons a u =>
      have := h a
      simp [freq] at this
  rintro rfl i
  simp [freq]

theorem content_length (g : Content c u) : u.length=c.sum := by
  have rate : ∀ t : Code, t.length=t.count 0 + (trim t).length := by
    intro t
    induction t with
    | nil => rfl
    | cons a t ih => cases a <;> simp [trim] <;> omega
  induction c generalizing u with
  | nil => rw [content_nil.mp g];rfl
  | cons k c ih =>
    obtain ⟨z,h⟩ := content_cons.mp g
    rw [rate,z,ih h,List.sum_cons]

theorem allow_zero (h : 0<d) :
    Track e d 0 u ↔ Track e d q u ∧ front e u := by
  cases u with
  | nil =>
    simp only [Track,front]
    cases e <;> simp <;> omega
  | cons a u =>
    simp only [Track,front]
    by_cases eq : a=0 <;> simp [eq]

theorem remove (h : 0<d) :
    Track e (d+1) (q+1) u ↔ Track e d q (trim u) ∧ Ink e u := by
  induction u generalizing q with
  | nil => simp [Track,trim,Ink]
  | cons a u ih =>
    cases a with
    | zero =>
      have r := ih (q:=0)
      rw [allow_zero (q:=q) h] at r
      simp only [Track,trim,Ink,r,and_assoc]
      simp
    | succ a =>
      simp only [Track,trim,Ink,ih,Nat.succ_le_succ_iff,Nat.succ_lt_succ_iff,and_assoc]

theorem anchored {a : Nat} (h : 0<c.length) :
    Words false e ((a+1)::c) u ↔
      ∃ t, Words false e c (trim t) ∧ t.count 0=a ∧ Ink e t ∧ 0::t=u := by
  cases u with
  | nil => simp [Words,content_cons]
  | cons x t =>
    cases x with
    | zero =>
      have r := remove (e:=e) (q:=0) (u:=t) h
      simp only [Words,content_cons,List.length_cons,trim,List.count_cons_self,
        Nat.succ.injEq,Bool.false_eq_true,ite_false]
      rw [Track]
      simp [r]
      grind
    | succ x => simp [Words,Track]

theorem start_free (h : 0<c.length) :
    Words true e (k::c) u ↔
      Words true e c (trim u) ∧ u.count 0=k ∧ Ink e u := by
  simp only [Words,content_cons,List.length_cons,ite_true,remove h]
  grind

theorem uniform (a : Nat) (u : Code) :
    Content [a] u ↔ u=List.replicate a 0 := by
  rw [content_cons,content_nil]
  induction u generalizing a with
  | nil => simp [trim];omega
  | cons x u ih =>
    cases x with
    | zero =>
      cases a with
      | zero => simp
      | succ a => simp [trim,List.replicate_succ,ih]
    | succ x => cases a <;> simp [trim,List.replicate_succ]

theorem one_level (s e : Bool) (a : Nat) (pos : s=true ∧ e=true ∨ 0<a) :
    Size (Words s e [a]) 1 := by
  apply (singleton (List.replicate a 0)).congr
  intro u
  simp only [Words,uniform]
  refine ⟨fun eq => ⟨eq,?_⟩,And.left⟩
  subst u
  have t : ∀ n, Track e 1 1 (List.replicate n 0) := by
    intro n
    induction n <;> simp_all [Track,List.replicate_succ]
  cases a with
  | zero => simp at pos; simp [Track,pos.2]
  | succ n => simp [Track,List.replicate_succ,t]

theorem group {s : Bool} (v : Code) (w : Words s e v u) (b : Nat)
    (z : v=b::c) : slots e u=b+e.toNat := by
  subst v
  unfold slots
  rw [(content_cons.mp w.1).1]

theorem insert_anchored {a b L : Nat} (g : Size (Words false e (b::c)) L) :
    Size (Words false e ((a+1)::b::c)) (L * ways (b+e.toNat) a) := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := g
  let P := fun t : Code => t.count 0=a ∧ Ink e t
  let w := fun _ : Code => ways (b+e.toNat) a
  have each : ∀ v ∈ l, Size (fun t => P t ∧ trim t=v) (w v) := by
    intro v h
    have f := expansions e v a
    rw [group _ ((mem _).mp h) b rfl] at f
    apply f.congr
    intro t;unfold P Expands;grind
  have q := by_key P trim w l nd each
  have sum : (l.map w).sum=l.length*ways (b+e.toNat) a := by
    clear each q mem nd
    induction l <;> simp_all [Nat.succ_mul,w,Nat.add_comm]
  rw [←sum]
  apply (q.image (List.cons 0) (by simp)).congr
  intro t
  rw [anchored (by simp)]
  simp only [mem,P]
  grind

theorem insert_free {a b L : Nat} (g : Size (Words true e (b::c)) L) :
    Size (Words true e (a::b::c)) (L * ways (b+e.toNat) a) := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := g
  let P := fun t : Code => t.count 0=a ∧ Ink e t
  let w := fun _ : Code => ways (b+e.toNat) a
  have each : ∀ v ∈ l, Size (fun t => P t ∧ trim t=v) (w v) := by
    intro v h
    have f := expansions e v a
    rw [group _ ((mem _).mp h) b rfl] at f
    apply f.congr
    intro t;unfold P Expands;grind
  have q := by_key P trim w l nd each
  have sum : (l.map w).sum=l.length*ways (b+e.toNat) a := by
    clear each q mem nd
    induction l <;> simp_all [Nat.succ_mul,w,Nat.add_comm]
  rw [←sum]
  apply q.congr
  intro t
  rw [start_free (by simp),mem]
  unfold P;grind

end Rook.Insert

-- Products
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

theorem base (s e : Bool) : Size (Words s e []) 1 := by
  apply (singleton []).congr
  intro u
  simp only [Words,content_nil]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  simp [h,Track]

theorem core_count (c : Code) (p : Positive c) :
    Size (Words false false c) (coreCount c) := by
  induction c with
  | nil => exact base _ _
  | cons a c ih =>
    have u := p a (.head _)
    have g := ih (fun i h => p i (.tail _ h))
    cases c with
    | nil => exact one_level _ _ _ (.inr u)
    | cons b t =>
      have v := p b (.tail _ (.head _))
      cases a with
      | zero => omega
      | succ a =>
        have h := insert_anchored (a:=a) g
        have e : ways (b+false.toNat) a = choose (a+1+b-2) (b-1) := by
          simp only [ways,Bool.toNat_false,Nat.add_zero]
          rw [choose_sym _ _ (by omega),show b+a-1=a+1+b-2 by omega,
            show a+1+b-2-a=b-1 by omega]
        rw [e,Nat.mul_comm] at h
        exact h

theorem high_count (c : Code) (p : Positive c) :
    Size (Words false true c) (highCount c) := by
  induction c with
  | nil => exact base _ _
  | cons a c ih =>
    have u := p a (.head _)
    have g := ih (fun i h => p i (.tail _ h))
    cases c with
    | nil => exact one_level _ _ _ (.inr u)
    | cons b t =>
      cases a with
      | zero => omega
      | succ a =>
        have h := insert_anchored (a:=a) g
        have e : ways (b+true.toNat) a = choose (a+1+b-1) b := by
          simp only [ways,Bool.toNat_true]
          rw [choose_sym _ _ (by omega),show b+1+a-1=a+1+b-1 by omega,
            show a+1+b-1-a=b by omega]
        rw [e,Nat.mul_comm] at h
        exact h

theorem tail_count (c : Code) :
    Size (Words true true c) (tailCount c) := by
  induction c with
  | nil => exact base _ _
  | cons a c ih =>
    cases c with
    | nil => exact one_level _ _ _ (.inl ⟨rfl,rfl⟩)
    | cons b t =>
      have h := insert_free (a:=a) ih
      have e : ways (b+true.toNat) a = choose (a+b) b := by
        simp only [ways,Bool.toNat_true]
        rw [choose_sym _ _ (by omega),show b+1+a-1=a+b by omega,
          show a+b-a=b by omega]
      rw [e,Nat.mul_comm] at h
      exact h

theorem tail_order (c : Code) : Tiles.tailWeight 0 c = tailCount c := by
  suffices ∀ (d : Code) (a : Nat), Tiles.tailWeight a d=tailCount (a::d) by
    cases c with
    | nil => rfl
    | cons a t =>
      rw [this]
      simp [tailCount,product,choose_self]
  intro d
  induction d with
  | nil => intro a;rfl
  | cons b t ih =>
    intro a
    rw [Tiles.tailWeight,ih]
    rfl

end Rook.Insert

-- Bridge
namespace Rook.Insert
open Short Local Finite
variable {n d M q : Nat} {x : Word n} {c : Nat → Nat}

theorem as_list (x : Word n) : List.ofFn x=(List.finRange n).map x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.finRange_succ,List.map_cons,List.map_map,ih]
    rfl

theorem counts (x : Word n) (i : Nat) : (List.ofFn x).count i=mult x i := by
  classical
  rw [as_list,List.count_eq_countP,List.countP_map,mult,tally]
  apply List.countP_congr
  intro j _
  simp

theorem list_inj {y : Word n} (h : List.ofFn x=List.ofFn y) : x=y := by
  funext i
  have e := congrArg (fun l => l[i.val]?) h
  rw [List.getElem?_eq_getElem (by simp),List.getElem?_eq_getElem (by simp),
    List.getElem_ofFn,List.getElem_ofFn] at e
  exact Option.some.inj e

theorem list_word {u : Code} (h : u.length=n) : ∃ x : Word n, List.ofFn x=u := by
  subst n
  exact ⟨fun i => u[i.val], List.ofFn_getElem⟩

def Trace (d q : Nat) (x : Word n) :=
  (n=0 → q=d) ∧ (∀ i, i.val=0 → x i≤q) ∧
  (∀ i, x i<d) ∧ (∀ i j, j.val=i.val+1 → x j≤x i+1) ∧
  ∀ i, i.val+1=n → x i+1=d

theorem trace (x : Word n) (q d : Nat) :
    Track false d q (List.ofFn x) ↔ Trace d q x := by
  induction n generalizing q with
  | zero => simp [Trace,Track]
  | succ n ih =>
    rw [List.ofFn_succ,Track,ih]
    constructor
    · rintro ⟨e,b,⟨l,u,v,r,w⟩⟩
      refine ⟨by omega,?_,?_,?_,?_⟩
      · intro i h
        rw [show i=0 from Fin.ext h];exact e
      · intro i;cases i using Fin.cases
        · exact b
        exact v _
      · intro i j h
        cases j using Fin.cases
        · simp at h
        rename_i j
        cases i using Fin.cases
        · exact u j (by simpa using h)
        rename_i i
        exact r i j (by simpa using h)
      intro i h
      cases i using Fin.cases
      · exact l (by simpa using h.symm)
      rename_i t
      exact w t (by simpa using h)
    rintro ⟨_,l,b,u,v⟩
    refine ⟨l _ rfl,b _,?_,?_,?_,?_,?_⟩
    · intro h;exact v 0 (by simp [h])
    · intro i h;exact u 0 i.succ (by simp [h])
    · intro i;exact b i.succ
    · intro i j h;exact u i.succ j.succ (by simp [h])
    intro i h;exact v i.succ (by simp [h])

theorem slice_iff (x : Word n) (hn : 0<n) :
    Track false (M+1) 0 (List.ofFn x) ↔ Slice M x := by
  rw [trace]
  constructor
  · rintro ⟨_,a,b,d,e⟩
    exact ⟨⟨fun i t => Nat.eq_zero_of_le_zero (a i t),d⟩,fun i => Nat.le_of_lt_succ (b i),
      fun i t => Nat.succ.inj (e i t)⟩
  intro s
  exact ⟨by omega,fun i t => Nat.le_of_eq (s.legal.1 i t),
    fun i => Nat.lt_succ_of_le (s.bound i),s.legal.2,fun i t => by rw [s.last i t]⟩

noncomputable def profile (M : Nat) (x : Word n) :=
  (List.range (M+1)).map (mult x)

theorem freq_of (f : Nat → Nat) {i l : Nat} (h : i<l) :
    freq ((List.range l).map f) i=f i := by
  unfold freq
  rw [List.getElem?_eq_getElem (by simp [h])]
  simp

theorem from_profile (s : Slice M x) : Content (profile M x) (List.ofFn x) := by
  intro i
  rw [counts]
  by_cases h : i<M+1
  · exact (freq_of _ h).symm
  rw [freq,List.getElem?_eq_none (by simp [profile];omega)]
  exact (tally_zero _).mpr (fun j g => by have := s.bound j;omega)

theorem profile_exact {u : Code} (h : Content u (List.ofFn x)) (l : u.length=M+1) :
    profile M x=u := by
  apply List.ext_getElem (by simp [profile,l])
  intro i h1 h2
  have eq := h i
  rw [freq,List.getElem?_eq_getElem h2,counts] at eq
  simp [profile,eq]

theorem hits (s : Slice M x) (hn : 0<n) (k : Nat) (l : k≤M) : 0<mult x k := by
  let a : Fin n := ⟨0,hn⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have a0 : a.val=0 := rfl
  have bn : b.val+1=n := by simp [b];omega
  have lo := s.legal.1 _ a0
  have hi := s.last _ bn
  apply Nat.pos_of_ne_zero
  intro e
  have ne := (tally_zero _).mp e
  have t := ne a
  have u := ne b
  have d : a≠b := by intro g;rw [g] at lo;omega
  obtain ⟨i,_,_,r⟩ := Barrier.cross (x:=x) (k:=k) (a:=a) (b:=b)
    s.legal.2 (by omega) (by omega) (by omega)
  exact ne i r

def Profile (n M : Nat) (c : Nat → Nat) (u : Code) :=
  u.length=M+1 ∧ u.sum=n ∧ Positive u ∧ ∀ i, i≤M → freq u i≤c i

theorem actual (v : Vertex M c x) : Profile n M c (profile M x) := by
  refine ⟨by simp [profile],?_,?_,?_⟩
  · have h := content_length (from_profile v.slice)
    rw [List.length_ofFn] at h
    exact h.symm
  · intro a ha
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp ha
    exact hits v.slice v.nonempty i (Nat.le_of_lt_succ (List.mem_range.mp h))
  intro i h
  rw [profile,freq_of _ (Nat.lt_succ_of_le h)]
  exact v.fits _ h

theorem core_fibre {u : Code} (hn : 0<n) (g : Profile n M c u) :
    Size (fun x : Word n => Vertex M c x ∧ profile M x=u) (coreCount u) := by
  have b := bounded (n:=n) (b:=M+1) (fun x => Vertex M c x ∧ profile M x=u)
    (fun x h i => Nat.lt_succ_of_le (h.1.slice.bound i))
  obtain ⟨l,r⟩ := b
  have card : Size (fun x : Word n => Vertex M c x ∧ profile M x=u) l.length := ⟨l,r,rfl⟩
  suffices l.length=coreCount u from this ▸ card
  apply Size.unique _ (core_count u g.2.2.1)
  apply (card.image List.ofFn (fun _ _ _ _ h => list_inj h)).congr
  intro t
  simp only [Words,g.1,Bool.false_eq_true,ite_false]
  constructor
  · rintro ⟨x,⟨v,rfl⟩,rfl⟩
    exact ⟨from_profile v.slice,(slice_iff _ hn).mpr v.slice⟩
  rintro ⟨f,h⟩
  obtain ⟨x,rfl⟩ := list_word ((content_length f).trans g.2.1)
  refine ⟨x,⟨⟨hn,(slice_iff _ hn).mp h,?_⟩,profile_exact f g.1⟩,rfl⟩
  intro i b
  rw [←counts,f i]
  exact g.2.2.2 i b

def spare (M : Nat) (c : Nat → Nat) (u : Code) :=
  (List.range (M+1)).map (fun i => c i - freq u i)

theorem missing (x : Word n) :
    usedTail M c x = spare M c (profile M x) := by
  apply List.map_congr_left
  intro i h
  rw [profile,freq_of _ (List.mem_range.mp h)]

theorem fibre_sum {u : Code} (hn : 0<n) (g : Profile n M c u) :
    Total (fun x : Word n => Vertex M c x ∧ profile M x=u) (weight M c)
      (coreCount u * tailCount (spare M c u)) := by
  obtain ⟨l,r,e⟩ := constant (core_fibre hn g) (tailCount (spare M c u))
  refine ⟨l,r,?_⟩
  rw [←e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y h
  rw [weight,missing,(r.2 y |>.mp h).2,tail_order]

theorem total_sum (c : Nat → Nat) (d : Nat) :
    ((List.range d).map c).sum = total c d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.range_succ,List.map_append,List.sum_append,ih,total];simp

theorem recover {u : Code} (l : u.length=M+1) :
    (List.range (M+1)).map (freq u)=u := by
  apply List.ext_getElem (by simp [l])
  intro i _ h
  simp [freq,List.getElem?_eq_getElem h]

theorem subtract_sum {u : Code} (l : u.length=M+1)
    (b : ∀ i, i≤M → freq u i≤c i) :
    u.sum + (spare M c u).sum=total c (M+1) := by
  have p : ∀ r : List Nat, (∀ i ∈ r, i≤M) →
      (r.map (freq u)).sum + (r.map fun i => c i-freq u i).sum=(r.map c).sum := by
    intro r
    induction r with
    | nil => simp
    | cons i r ih =>
      intro f
      have := ih (fun a h => f a (.tail _ h))
      have := b i (f i (.head _))
      simp only [List.map_cons,List.sum_cons]
      omega
  have a := p (List.range (M+1)) (fun i h => Nat.le_of_lt_succ (List.mem_range.mp h))
  rw [recover l,total_sum c] at a
  exact a

theorem restore {u : Code} (l : u.length=M+1)
    (b : ∀ i, i≤M → freq u i≤c i) : spare M c (spare M c u)=u := by
  apply Eq.trans _ (recover l)
  apply List.map_congr_left
  intro i h
  rw [spare,freq_of _ (List.mem_range.mp h),Nat.sub_sub_self (b _ (Nat.le_of_lt_succ
    (List.mem_range.mp h)))]

def Remainder (h M : Nat) (c : Nat → Nat) (r : Code) :=
  r.length=M+1 ∧ r.sum=h ∧ ∀ i, i≤M → freq r i<c i

theorem back {r : Code} {h : Nat} (eq : n+h=total c (M+1)) (b : Remainder h M c r) :
    Profile n M c (spare M c r) := by
  obtain ⟨l,z,p⟩ := b
  have := subtract_sum l (fun i e => Nat.le_of_lt (p i e))
  refine ⟨by simp [spare],by omega,?_,?_⟩
  · intro a g
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp g
    have := p i (Nat.le_of_lt_succ (List.mem_range.mp m))
    omega
  intro i e
  rw [spare,freq_of _ (Nat.lt_succ_of_le e)]
  omega

theorem outward {u : Code} {h : Nat} (eq : n+h=total c (M+1)) (b : Profile n M c u) :
    Remainder h M c (spare M c u) := by
  obtain ⟨l,z,p,b⟩ := b
  have := subtract_sum l b
  refine ⟨by simp [spare],by omega,?_⟩
  intro i e
  have m : i<u.length := by omega
  have := p _ (List.getElem_mem m)
  have := b i e
  rw [spare,freq_of _ (Nat.lt_succ_of_le e)]
  unfold freq at *
  rw [List.getElem?_eq_getElem m] at *
  simp only [Option.getD_some] at *
  omega

end Rook.Insert

-- Slices
namespace Rook.Insert
open Short Local Finite
variable {n M h : Nat} {c : Nat → Nat}

def summand (M : Nat) (c : Nat → Nat) (r : Code) :=
  coreCount (spare M c r) * tailCount r

theorem sum_bound (u : Code) (a : Nat) (h : a ∈ u) : a≤u.sum := by
  induction u with
  | nil => contradiction
  | cons b u ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    have := ih h
    omega

theorem remainders (h M : Nat) (c : Nat → Nat) :
    ∃ r, Lists (Remainder h M c) r := by
  obtain ⟨r,nd,e⟩ := sublist (Remainder h M c) (Tiles.candidates (M+1) (h+1))
  refine ⟨r,nd,fun u => (e u).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  apply Tiles.candidates_mem (Nat.le_of_eq t.1)
  intro a g
  have := sum_bound u a g
  have := t.2.1
  omega

theorem slice_formula (eq : n+h=total c (M+1)) (hn : 0<n) (r : List Code)
    (hr : Lists (Remainder h M c) r) :
    Total (fun x : Word n => Vertex M c x) (weight M c) (r.map (summand M c)).sum := by
  have row : ∀ t ∈ r, Total (fun x : Word n => Vertex M c x ∧ usedTail M c x=t)
      (weight M c) (summand M c t) := by
    intro t ht
    obtain ⟨l,g,f⟩ := (hr.2 t).mp ht
    have e := restore l (fun i b => Nat.le_of_lt (f i b))
    have p := fibre_sum hn (back eq ⟨l,g,f⟩)
    rw [e] at p
    apply p.congr
    intro x
    rw [missing]
    constructor
    · rintro ⟨v,a⟩;exact ⟨v,by rw [a,e]⟩
    rintro ⟨v,a⟩
    exact ⟨v,by rw [←a,restore (actual v).1 (actual v).2.2.2]⟩
  apply (partition (fun x : Word n => Vertex M c x) (weight M c) (usedTail M c)
    (summand M c) r hr.1 row).congr
  intro x
  rw [hr.2,missing]
  exact ⟨And.left,fun v => ⟨v,outward eq (actual v)⟩⟩

theorem slice_total (eq : n+h=total c (M+1)) (hn : 0<n) :
    ∃ S, Total (Remainder h M c) (summand M c) S ∧
      Total (fun x : Word n => Vertex M c x) (weight M c) S := by
  obtain ⟨r,u⟩ := remainders h M c
  exact ⟨_,⟨r,u,rfl⟩,slice_formula eq hn r u⟩

theorem leftover {α : Type} {P Q : α → Prop} {w : α → Nat} {m k : Nat}
    (all : Total P w m) (part : Total Q w k) (inc : ∀ a, Q a → P a) :
    Total (fun a => P a ∧ ¬ Q a) w (m-k) := by
  obtain ⟨l,⟨nd,e⟩,rfl⟩ := all
  obtain ⟨r,g⟩ := sublist (fun a => ¬Q a) l
  have t : Total (fun a => P a ∧ ¬ Q a) w (r.map w).sum :=
    ⟨r,by simpa only [e] using g,rfl⟩
  have u : Total P w (k+(r.map w).sum) := by
    apply (part.union t (by rintro a h ⟨_,f⟩;contradiction)).congr
    intro a
    by_cases h : Q a
    · simp [h,inc _ h]
    simp [h]
  have := u.unique ⟨l,⟨nd,e⟩,rfl⟩
  rwa [←this,Nat.add_sub_cancel_left]

theorem exceptions {α β : Type} (R : α → β → Prop) (w : α → Nat) {E F : Nat}
    (size : Size (fun b => ∃ x, R x b) E)
    (dis : ∀ x a b, R x a → R x b → a=b)
    (part : ∀ a, (∃ x, R x a) → Total (fun x => R x a) w F) :
    Total (fun x => ∃ a, R x a) w (E*F) := by
  obtain ⟨l,⟨nd,e⟩,rfl⟩ := size
  suffices ∀ t : List β, t.Nodup → (∀ a ∈ t, ∃ x, R x a) →
      Total (fun x => ∃ a ∈ t, R x a) w (t.length*F) by
    apply (this l nd (fun a => (e a).mp)).congr
    intro x
    exact ⟨by rintro ⟨a,_,h⟩; exact ⟨a,h⟩,by rintro ⟨a,h⟩;exact ⟨a,(e a).mpr ⟨x,h⟩,h⟩⟩
  intro t
  induction t with
  | nil => intros;exact ⟨[],by simp [Lists]⟩
  | cons a t ih =>
    intro u g
    obtain ⟨na,r⟩ := List.nodup_cons.mp u
    have y := ih r (fun b h => g b (.tail _ h))
    rw [List.length_cons,Nat.succ_mul]
    apply (y.union (part a (g _ (.head _))) (by
      rintro x ⟨b,h,f⟩ q
      exact na ((dis x b a f q) ▸ h))).congr
    intro x
    constructor
    · rintro (⟨b,h,f⟩|q)
      · exact ⟨b,.tail _ h,f⟩
      exact ⟨a,.head _,q⟩
    rintro ⟨b,h,rel⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr rel
    exact .inl ⟨b,h,rel⟩

theorem ordinary_one (o : One M c) (eq : n+h=c 0+2+budget M c)
    {S : Nat} (all : Total (fun x : Word n => Vertex M c x) (weight M c) S) :
    Total (fun x : Word n => Vertex M c x ∧ Gives M c x none) (weight M c)
      (S - (c 0-1-h)*(budget M c-(M-1)-h)*((h+1)*factor M c)) := by
  let R := fun (x : Word n) z => Vertex M c x ∧ Gives M c x (some z)
  have size : Size (fun z => ∃ x, R x z) ((c 0-1-h)*(budget M c-(M-1)-h)) := by
    apply (exceptional_count o eq).congr
    intro z
    exact ⟨by rintro ⟨x,p,q,v,m,a,b⟩; exact ⟨x,v,p,q,m,a,b⟩,
      by rintro ⟨x,v,g⟩;obtain ⟨p,q,m,a,b⟩ := g;exact ⟨x,p,q,v,m,a,b⟩⟩
  have part : ∀ z, (∃ x, R x z) → Total (fun x => R x z) (weight M c) ((h+1)*factor M c) := by
    rintro z ⟨x,v,g⟩
    obtain ⟨p,q,m,a,b⟩ := g
    apply (one_weight o eq v m).congr
    intro y
    constructor
    · rintro ⟨w,r⟩
      exact ⟨w,p,q,preserve o r m,a,b⟩
    rintro ⟨w,f⟩
    exact ⟨w,(label_iff o v w (a:=some z) ⟨p,q,m,a,b⟩ f).mpr rfl⟩
  have u := exceptions R (weight M c) size
    (fun _ _ _ g f => Option.some.inj (deterministic o g.1 _ _ g.2 f.2)) part
  apply (leftover all u (by rintro x ⟨z,v,_⟩;exact v)).congr
  intro x
  constructor
  · rintro ⟨v,g⟩
    exact ⟨v,fun p q m => g ⟨(p.val,suffix q),v,p,q,m,rfl,rfl⟩⟩
  rintro ⟨v,f⟩
  refine ⟨v,?_⟩
  rintro ⟨_,_,g⟩
  obtain ⟨p,q,m,_⟩ := g
  exact f p q m

theorem ordinary_joint (o : Both c) (eq : n+h=c 0+4+c 3)
    {S : Nat} (all : Total (fun x : Word n => Vertex 3 c x) (weight 3 c) S) :
    Total (fun x : Word n => Vertex 3 c x ∧ ∀ p j, ¬Joint c x p j) (weight 3 c)
      (S - ((c 0-h)*(c 3-h) - if h=0 then 1 else 0)*(h+1)) := by
  let R := fun (x : Word n) (z : Nat × Nat) => Vertex 3 c x ∧
    ∃ p j, Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2
  have size : Size (fun z => ∃ x, R x z) ((c 0-h)*(c 3-h) - if h=0 then 1 else 0) := by
    apply (extra_count o eq).congr
    intro z
    exact ⟨by rintro ⟨x,p,q,v,m,a,b⟩;exact ⟨x,v,p,q,m,a,b⟩,
      by rintro ⟨x,v,p,q,m,a,b⟩;exact ⟨x,p,q,v,m,a,b⟩⟩
  have part : ∀ z, (∃ x, R x z) → Total (fun x => R x z) (weight 3 c) (h+1) := by
    rintro z ⟨x,v,p,j,m,a,b⟩
    apply (joint_weight o eq v m).congr
    intro y
    constructor
    · rintro ⟨w,r⟩
      exact ⟨w,p,j,persistent o r m,a,b⟩
    rintro ⟨w,i,t,r,u,g⟩
    unfold suffix at *
    have : i=p := by omega
    have : t=j := by omega
    subst i;subst t
    exact ⟨w,joint_walk o v w m r⟩
  have d : ∀ x a b, R x a → R x b → a=b := by
    rintro x a b ⟨v,p,j,m,r,s⟩ ⟨_,i,t,h,g,u⟩
    obtain ⟨rfl,rfl⟩ := pair_unique o v m h
    exact Prod.ext (r.symm.trans g) (s.symm.trans u)
  have u := exceptions R (weight 3 c) size d part
  apply (leftover all u (by rintro x ⟨z,v,_⟩;exact v)).congr
  intro x
  constructor
  · rintro ⟨v,g⟩
    exact ⟨v,fun p q m => g ⟨(p.val,suffix q),v,p,q,m,rfl,rfl⟩⟩
  rintro ⟨v,f⟩
  refine ⟨v,?_⟩
  rintro ⟨_,_,p,q,m,_⟩
  exact f p q m

end Rook.Insert

-- Symmetry
namespace Rook.Insert
open Short Local Finite
variable {M n h : Nat} {x : Word n} {c : Nat → Nat}

theorem reverse_mult (v : Slice M x) (i : Nat) (l : i≤M) :
    mult (reflect M x) i=mult x (M-i) := by
  apply (tally_size (fun j => reflect M x j=i)).unique
  apply (tally_size (fun j => x j=M-i)).bij Fin.rev Fin.rev
  · intro j h
    simp [reflect,Nat.sub_sub_self l,h]
  · intro j h
    have := v.bound j.rev
    unfold reflect at h;omega
  · intro j _;simp
  intro j _;simp

theorem choose_flip (i j : Nat) : choose (i+j) j=choose (j+i) i := by
  rw [choose_sym (i+j) j (by omega), Nat.add_sub_cancel,Nat.add_comm]

theorem flip_product (a b d e : Nat) :
    tailCount [e,d,b,a]=tailCount [a,b,d,e] := by
  simp only [tailCount,product,Nat.mul_one]
  rw [choose_flip e d,choose_flip d b,choose_flip b a]
  ac_rfl

theorem weight_symm (v : Slice 3 x) (c : Nat → Nat) :
    weight 3 (mirror 3 c) (reflect 3 x)=weight 3 c x := by
  unfold weight usedTail
  rw [tail_order,tail_order,show List.range (3+1)=[0,1,2,3] by rfl]
  simp only [List.map_cons,List.map_nil,reverse_mult v 0 (by decide),
    reverse_mult v 1 (by decide),reverse_mult v 2 (by decide),reverse_mult v 3 (by decide)]
  exact flip_product _ _ _ _

theorem reflected_weight {p q : Fin n} (o : One 3 (mirror 3 c))
    (eq : n+h=mirror 3 c 0+2+budget 3 (mirror 3 c))
    (v : Vertex 3 c x) (m : Mark 3 (mirror 3 c) (reflect 3 x) p q) :
    Total (fun y => Vertex 3 c y ∧ Walk (Step 3 c) x y) (weight 3 c)
      ((h+1)*factor 3 (mirror 3 c)) := by
  have e := (one_weight o eq (reversed v) m).image (h:=weight 3 c) (reflect 3) 1
    (by intro a u b g f
        rw [←twice u.1.slice,f,twice g.1.slice])
    (by intro a z
        have g := weight_symm z.1.slice (mirror 3 c)
        rwa [mirror_twice,←Nat.one_mul (weight 3 (mirror 3 c) a)] at g)
  rw [Nat.one_mul] at e
  apply e.congr
  intro y
  constructor
  · rintro ⟨t,⟨u,h⟩,rfl⟩
    have g := reversed u
    have h' := reflection_walk h
    rw [mirror_twice] at g
    rw [mirror_twice,twice v.slice] at h'
    exact ⟨g,h'⟩
  rintro ⟨t,h⟩
  exact ⟨_,⟨reversed t,reflection_walk h⟩,twice t.slice⟩

end Rook.Insert

-- Peak
namespace Rook.Peak
open Short Finite
variable {n M : Nat} {x y : Word n} {i j r : Fin n}

def Top (M : Nat) (x : Word n) :=
  (∀ i, x i≤M) ∧ ∃ r, x r=M

def Rich (M : Nat) (x : Word n) := ∀ k, k<M → 2≤mult x k

def Maximal (x : Word n) :=
  ∀ i j, i.val<j.val → x i<x j → Legal (swap x i j) → False

theorem same (w : Walk Edge x y) : mult y=mult x := by
  induction w with
  | refl => rfl
  | next _ e ih =>
    obtain ⟨_,_,i,j,_,rfl⟩ := e
    exact (mult_swap _ _ _).trans ih

theorem top_transfer (t : Top M x) (e : mult y=mult x) : Top M y := by
  obtain ⟨f,r,g⟩ := t
  constructor
  · intro i
    by_cases a : y i≤M
    · exact a
    have z : mult x (y i)=0 := (tally_zero _).mpr (fun j => by have := f j;omega)
    rw [←e] at z
    exact False.elim ((tally_zero _).mp z i rfl)
  apply Classical.byContradiction
  intro no
  have z : mult y M=0 := (tally_zero _).mpr (fun j h => no ⟨j,h⟩)
  rw [e] at z
  exact (tally_zero _).mp z r g

theorem maximize (l : Legal x) (t : Top M x) :
    ∃ y, Legal y ∧ Walk Edge x y ∧ Top M y ∧ Maximal y := by
  let flip := fun u : Word n => fun i => M-u i
  let P := fun z => ∃ u, Legal u ∧ Walk Edge x u ∧ flip u=z
  obtain ⟨_,⟨y,h,w,rfl⟩,low⟩ := lex_least P (flip x) ⟨x,l,.refl,rfl⟩ n (by omega)
  have u := top_transfer t (same w)
  refine ⟨y,h,w,u,?_⟩
  intro i j ij e s
  have z : P (flip (swap y i j)) :=
    ⟨_,s,w.next ⟨h,s,i,j,by omega,rfl⟩,rfl⟩
  have g := low i i.isLt _ z (by
    intro k b
    simp [flip,swap,flipAt,show k≠i by omega,show k≠j by omega])
  simp [flip,swap] at g
  have := u.1 j
  omega

theorem last_larger (j : Fin n) (h : i.val<j.val) (e : x i<x j) :
    ∃ k, i.val<k.val ∧ x i<x k ∧ ∀ r, k.val<r.val → x r≤x i := by
  obtain ⟨k,⟨l,p⟩,m⟩ := Tail.extreme (fun t => i.val<t.val ∧ x i<x t)
    (fun t => n-t.val) j ⟨h,e⟩
  refine ⟨k,l,p,?_⟩
  intro r d
  exact Nat.le_of_not_gt (fun f => by have := m r ⟨by omega,f⟩;omega)

theorem pull (l : Legal x) (m : Maximal x)
    (pos : 0<i.val) (lt : i.val<j.val) (g : x i<x j)
    (low : ∀ r, r.val+1=i.val → x j≤x r+1)
    (last : ∀ r, j.val<r.val → x r≤x i) : False := by
  apply m i j lt g
  constructor
  · intro a u
    simp [swap,flipAt,show a≠i by omega,show a≠j by omega,l.1 _ u]
  intro a b f
  have := l.2 _ _ f
  by_cases ai : a=i
  · subst a
    by_cases bj : b=j
    · subst b;simp [swap];omega
    simp [swap,flipAt,show b≠i by omega,bj];omega
  by_cases aj : a=j
  · subst a
    have := last b (by omega)
    simp [swap,flipAt,show b≠i by omega,show b≠j by omega,show j≠i by omega];omega
  by_cases bi : b=i
  · subst b
    simpa [swap,flipAt,ai,aj] using low a f.symm
  by_cases bj : b=j
  · subst b
    simp [swap,flipAt,show j≠i by omega,ai,aj];omega
  simpa [swap,flipAt,ai,aj,bi,bj] using this

theorem descending (l : Legal x) (m : Maximal x)
    (t : ∀ j, r.val≤j.val → x j≤x r) (h : r.val≤i.val) :
    ∀ j, i.val≤j.val → x j≤x i := by
  generalize e : i.val=a
  induction a using Nat.strongRecOn generalizing i with
  | ind a ih =>
    by_cases u : i=r
    · subst i;rwa [←e]
    let b : Fin n := ⟨i.val-1,by omega⟩
    have z : b.val+1=i.val := by simp [b];omega
    have cut := ih b.val (by omega) (i:=b) (by omega) rfl
    intro j g
    apply Nat.le_of_not_gt
    intro d
    have ne : i≠j := by intro v;rw [v] at d;omega
    obtain ⟨k,p,q,s⟩ := last_larger j (by omega) d
    apply pull l m (i:=i) (by omega) p q _ s
    intro v f
    have : v=b := by omega
    rw [this]
    have := cut k (by omega)
    omega

def Gap (x : Word n) (r p : Fin n) :=
  p.val<r.val ∧ ∃ i, i.val=p.val+1 ∧ x i≤x p

theorem forced_rise (l : Legal x) {p : Fin n} (h : ∀ j, Gap x r j → x j≤x p)
    (t : Fin n) (u : t.val≤r.val) (v : x p<x t) : x t+r.val=x r+t.val := by
  generalize e : r.val-t.val=a
  induction a using Nat.strongRecOn generalizing t with
  | ind a ih =>
    by_cases eq : t=r
    · rw [eq,Nat.add_comm]
    let j : Fin n := ⟨t.val+1,by omega⟩
    have tj : j.val=t.val+1 := rfl
    have step : x j=x t+1 := by
      have := l.2 t j tj
      by_cases z : x j≤x t
      · have := h t ⟨by omega,j,tj,z⟩;omega
      omega
    have := ih (r.val-j.val) (by omega) j (by omega) (by omega) rfl
    omega

theorem post (l : Legal x) (rich : Rich M x)
    (endM : x r=M) (first : ∀ i, i.val<r.val → x i<M)
    (p : Fin n) (e : Gap x r p) (h : ∀ j, Gap x r j → x j≤x p) :
    ∃ j, r.val≤j.val ∧ x j=x p+1 := by
  have sm := first p e.1
  by_cases eq : x p+1=M
  · exact ⟨r,by omega,by omega⟩
  have ge := rich (x p+1) (by omega)
  apply Classical.byContradiction
  intro no
  have all : ∀ j, x j=x p+1 → j.val<r.val :=
    fun j h => Nat.lt_of_not_ge (fun le => no ⟨j,le,h⟩)
  have ex : ∃ j, x j=x p+1 := (tally_size _).exists (Nat.lt_of_lt_of_le (by decide) ge)
  obtain ⟨j,g⟩ := ex
  have v := forced_rise l h j (Nat.le_of_lt (all j g)) (by omega)
  have le : mult x (x p+1)≤1 := by
    apply Nat.le_trans _ (Nat.le_of_eq ((tally_size (fun i => i=j)).unique (singleton _)))
    apply tally_mono
    intro i k
    have := forced_rise l h i (Nat.le_of_lt (all i k)) (by omega)
    omega
  omega

theorem ramp (l : Legal x) (m : Maximal x) (t : Top M x) (rich : Rich M x)
    (endM : x r=M) (first : ∀ i, i.val<r.val → x i<M) :
    ∀ p, p.val≤r.val → x p=p.val := by
  have clean : ∀ p, ¬ Gap x r p := by
    intro s e
    obtain ⟨p,b,g⟩ := Tail.extreme (Gap x r) (fun j => M-x j) s e
    have high : ∀ j, Gap x r j → x j≤x p := by
      intro j h;have := g j h;have := t.1 j;omega
    obtain ⟨j,h,a⟩ := post l rich endM first p b high
    obtain ⟨pr,i,pi,low⟩ := b
    have ne : i≠j := by intro y;rw [y] at low;omega
    obtain ⟨k,u,v,w⟩ := last_larger (x:=x) (i:=i) j (by omega) (by omega)
    have le : j.val≤k.val := by
      apply Nat.le_of_not_gt
      intro f;have := w j f;omega
    have d := descending l m (r:=r) (i:=j)
      (fun z _ => by have := t.1 z;omega) h k le
    apply pull l m (i:=i) (by omega) u v _ w
    intro z f
    have : z=p := by omega
    rw [this];omega
  intro p h
  generalize d : p.val=a
  induction a using Nat.strongRecOn generalizing p with
  | ind a ih =>
    by_cases b : p.val=0
    · rw [l.1 _ b];omega
    let i : Fin n := ⟨p.val-1,by omega⟩
    have ip : p.val=i.val+1 := by simp [i];omega
    have := ih i.val (by omega) (p:=i) (by omega) rfl
    have := l.2 i p ip
    by_cases g : x p≤x i
    · exact False.elim (clean i ⟨by omega,p,ip,g⟩)
    omega

def Normal (M : Nat) (x : Word n) :=
  (∀ i, i.val<M → x i=i.val) ∧
  ∀ i j, M≤i.val → i.val≤j.val → x j≤x i

theorem normal (l : Legal x) (m : Maximal x) (t : Top M x) (rich : Rich M x) :
    Normal M x := by
  obtain ⟨r,f,g⟩ := Tail.extreme (fun i => x i=M) Fin.val _ (Classical.choose_spec t.2)
  have first : ∀ i, i.val<r.val → x i<M := by
    intro i h
    have := t.1 i
    by_cases e : x i=M
    · have := g i e;omega
    omega
  have h := ramp l m t rich f first
  have eq := h r (by omega)
  exact ⟨fun i e => h i (by omega),fun i j b e =>
    descending l m (r:=r) (fun a _ => by have := t.1 a;omega) (by omega) j e⟩

theorem first_agrees (t : Normal M x) (u : Normal M y) (e : mult x=mult y)
    (a : Fin n) (same : ∀ j, j.val<a.val → x j=y j) : x a≤y a := by
  by_cases b : a.val<M
  · rw [t.1 a b,u.1 a b];omega
  apply Nat.le_of_not_gt
  intro gt
  have d : mult x (x a) ≤ mult y (x a) := by rw [e];omega
  obtain ⟨i,h,g⟩ := donor d a rfl (by omega)
  by_cases z : i.val<a.val
  · exact g ((same i z).trans h)
  have := u.2 a i (by omega) (by omega)
  omega

theorem unique (t : Normal M x) (u : Normal M y) (e : mult x=mult y) : x=y := by
  funext i
  generalize d : i.val=a
  induction a using Nat.strongRecOn generalizing i with
  | ind a ih =>
    have f : ∀ j, j.val<i.val → x j=y j := fun j h => ih j.val (by omega) j rfl
    exact Nat.le_antisymm (first_agrees t u e i f)
      (first_agrees u t e.symm i (fun j h => (f j h).symm))

theorem connected (l : Legal x) (r : Legal y) (t : Top M x)
    (rich : Rich M x) (e : mult x=mult y) : Walk Edge x y := by
  obtain ⟨u,a,g,f,p⟩ := maximize l t
  obtain ⟨v,b,h,k,q⟩ := maximize r (top_transfer t e.symm)
  have s := normal a p f (by unfold Rich;rw [same g];exact rich)
  have w := normal b q k (by unfold Rich;rw [same h,←e];exact rich)
  have : u=v := unique s w (by rw [same g,same h,e])
  subst v
  exact g.join h.rev

end Rook.Peak

-- Split
namespace Rook.Runs
open Rook.Insert Finite
open Census (Bounds)
variable {a q k d : Nat} {A B u v t w : Code}

def Under (k : Nat) (u : Code) := ∀ a ∈ u, a<k

theorem restricted (h : Track e k q u) : Under k u := by
  induction u generalizing q with
  | nil => simp [Under]
  | cons a u ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|g
    · exact h.2.1
    exact ih h.2.2 b g

theorem legal_track : Track true d q u ↔ Bounds q u ∧ Under d u := by
  induction u generalizing q with
  | nil => simp [Track,Bounds,Under]
  | cons a u ih =>
    simp only [Track,Bounds,ih]
    simp [Under]
    grind

theorem alphabet (h : Content A u) : Under A.length u := by
  intro i e
  have p := List.count_pos_iff.mpr e
  rw [h i] at p
  by_cases f : i<A.length
  · exact f
  simp [freq,List.getElem?_eq_none (by omega : A.length≤i)] at p

theorem root : Words false true A u ↔ Content A u ∧ Bounds 0 u := by
  simp only [Words,legal_track,Bool.false_eq_true,ite_false]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,alphabet h.1⟩⟩

theorem before (l : q≤k) (e : k ∉ u) :
    Bounds q (u++k::w) ↔ Track false k q u ∧ Bounds (k+1) w := by
  induction u generalizing q with
  | nil => simp [Bounds,Track];omega
  | cons a u ih =>
    simp at e
    simp only [List.cons_append,Bounds,Track]
    by_cases h : a≤q
    · rw [ih (by omega) e.2]
      have : a<k := by omega
      simp [h,this]
    simp [h]

theorem before_inv (h : Track false k q u) :
    Bounds q (u++k::w) ↔ Bounds (k+1) w := by
  induction u generalizing q with
  | nil => simp [Track] at h; simp [h,Bounds]
  | cons a u ih =>
    simp only [List.cons_append,Bounds]
    exact ⟨fun g => (ih h.2.2).mp g.2,fun g =>
      ⟨h.1,(ih h.2.2).mpr g⟩⟩

theorem confined (l : q≤k) (e : k ∉ w) (b : Bounds q w) : Under k w := by
  induction w generalizing q with
  | nil => simp [Under]
  | cons a w ih =>
    simp at e
    have := b.1
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    exact ih (by omega) e.2 b.2 i h

def shift (k : Nat) (v : Code) := v.map (fun a => a+(k+1))

def glue (k : Nat) (u v t : Code) := u ++ k::(shift k v ++ t)

theorem split_after (e : k ∉ w) (b : Bounds (q+(k+1)) w) :
    ∃ v t, Bounds q v ∧ Track true k k t ∧ shift k v ++ t=w := by
  induction w generalizing q with
  | nil => exact ⟨[],[],by simp [Bounds],by simp [Track],rfl⟩
  | cons a w ih =>
    have f := b.1
    by_cases l : a<k
    · have u : Bounds k (a::w) := ⟨by omega,b.2⟩
      exact ⟨[],a::w,by simp [Bounds],legal_track.mpr ⟨u,confined (by omega) e u⟩,rfl⟩
    simp at e
    have eq : a-(k+1)+(k+1)=a := by omega
    have h : Bounds (a-(k+1)+1+(k+1)) w := by rw [show a-(k+1)+1+(k+1)=a+1 by omega];exact b.2
    obtain ⟨v,t,g,r,s⟩ := ih e.2 h
    exact ⟨(a-(k+1))::v,t,⟨by omega,g⟩,r,by simp only [shift,List.map_cons,List.cons_append,eq]; exact congrArg _ s⟩

theorem after_inv (h : Bounds q v) (g : Track true k k t) :
    Bounds (q+(k+1)) (shift k v ++ t) := by
  induction v generalizing q with
  | nil =>
    cases t with
    | nil => exact True.intro
    | cons a t =>
      obtain ⟨b,_⟩ := legal_track.mp g
      exact ⟨Nat.le_trans b.1 (by omega),b.2⟩
  | cons a v ih =>
    have := h.1
    change Bounds _ ((a+(k+1))::(shift k v++t))
    refine ⟨by omega,?_⟩
    rw [show a+(k+1)+1=a+1+(k+1) by omega]
    exact ih h.2

variable {i : Nat}

theorem count_low (g : Under k u) (a : k≤i) : u.count i=0 :=
  List.count_eq_zero_of_not_mem (fun e => by have := g _ e;omega)

theorem shift_count (k : Nat) (v : Code) (i : Nat) :
    (shift k v).count (i+(k+1))=v.count i := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    change ((a+(k+1))::shift k v).count _=_
    simp [List.count_cons,ih]

theorem shift_zero (v : Code) (h : i≤k) :
    (shift k v).count i=0 := by
  apply List.count_eq_zero_of_not_mem
  intro m
  obtain ⟨a,_,e⟩ := List.mem_map.mp m
  omega

theorem decomp_content (a : Under A.length u) (b : Under A.length t) :
    Content (A++1::B) (glue A.length u v t) ↔ Content A (u++t) ∧ Content B v := by
  have small (i : Nat) (l : i<A.length) :
      (glue A.length u v t).count i = (u++t).count i ∧
      freq (A++1::B) i = freq A i := by
    simp [glue,freq,List.getElem?_append_left l,List.count_append,
      shift_zero v (Nat.le_of_lt l),show A.length≠i by omega]
  have large (i : Nat) :
      (glue A.length u v t).count (i+(A.length+1)) = v.count i ∧
      freq (A++1::B) (i+(A.length+1)) = freq B i := by
    have r : A.length≤i+(A.length+1) := by omega
    simp only [glue,freq,List.count_append,List.count_cons,shift_count,
      List.getElem?_append_right r,count_low a r,count_low b r,
      show i+(A.length+1)-A.length=i+1 by omega,beq_iff_eq,
      show A.length≠i+(A.length+1) by omega,ite_false,Nat.zero_add,Nat.add_zero]
    simp
  constructor
  · intro f
    constructor
    · intro i
      by_cases l : i<A.length
      · rw [←(small i l).1,f,(small i l).2]
      simp [List.count_append,count_low a (Nat.le_of_not_lt l),count_low b (Nat.le_of_not_lt l),
        freq,List.getElem?_eq_none (Nat.le_of_not_lt l)]
    intro i
    rw [←(large i).1,f,(large i).2]
  rintro ⟨r,s⟩ i
  rcases Nat.lt_trichotomy i A.length with l|l|l
  · rw [(small i l).1,r,(small i l).2]
  · subst i
    simp [glue,freq,List.count_append,shift_zero v (Nat.le_refl A.length),
      count_low a (Nat.le_refl A.length),count_low b (Nat.le_refl A.length)]
  let j := i-(A.length+1)
  have e : i=j+(A.length+1) := by unfold j;omega
  rw [e,(large j).1,s,(large j).2]

structure Data (A B u v t : Code) : Prop where
  pre : Track false A.length 0 u
  high : Words false true B v
  tail : Track true A.length A.length t
  content : Content A (u++t)

theorem unpack (h : Words false true (A++1::B) w) :
    ∃ u v t, Data A B u v t ∧ glue A.length u v t=w := by
  obtain ⟨f,g⟩ := root.mp h
  have one : w.count A.length=1 := by rw [f];simp [freq]
  obtain ⟨u,y,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0<w.count A.length))
  simp [List.count_append] at one
  obtain ⟨d,r⟩ := before (Nat.zero_le _) (List.count_eq_zero.mp (by omega)) |>.mp g
  obtain ⟨v,t,b,z,eq⟩ := split_after (q:=0) (k:=A.length) (w:=y) (List.count_eq_zero.mp (by omega)) (by simpa using r)
  subst y
  obtain ⟨a,h⟩ := (decomp_content (restricted d) (restricted z)).mp f
  exact ⟨u,v,t,⟨d,root.mpr ⟨h,b⟩,z,a⟩,rfl⟩

theorem pack (h : Data A B u v t) :
    Words false true (A++1::B) (glue A.length u v t) := by
  obtain ⟨d,g,z,a⟩ := h
  obtain ⟨r,b⟩ := root.mp g
  exact root.mpr ⟨(decomp_content (restricted d) (restricted z)).mpr ⟨a,r⟩,
    (before_inv d).mpr (by simpa using after_inv b z)⟩

theorem cut_eq {r s : Code} (f : Under k u) (g : Under k v)
    (e : u++k::r=v++k::s) : u=v ∧ r=s := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simpa using e
    | cons a v =>
      have := g a (.head _)
      have := (List.cons.inj e).1;omega
  | cons a u ih =>
    cases v with
    | nil =>
      have := f a (.head _)
      have := (List.cons.inj e).1;omega
    | cons b v =>
      obtain ⟨rfl,d⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := ih (fun a m => f _ (.tail _ m)) (fun a m => g _ (.tail _ m)) d
      exact ⟨rfl,rfl⟩

theorem equal_split {r s : Code} (l : u.length=v.length)
    (e : u++r=v++s) : u=v ∧ r=s := by
  have := congrArg (List.take u.length) e
  rw [List.take_left,l,List.take_left] at this
  subst v
  exact ⟨rfl,List.append_cancel_left e⟩

theorem shift_inj (h : shift k u=shift k v) : u=v := by
  have := congrArg (List.map (fun i => i-(k+1))) h
  simpa [shift,List.map_map,Function.comp_def] using this

theorem unique {u' v' t' : Code} (f : Data A B u v t) (g : Data A B u' v' t')
    (e : glue A.length u v t=glue A.length u' v' t') :
    u=u' ∧ v=v' ∧ t=t' := by
  obtain ⟨a,h⟩ := cut_eq (restricted f.pre) (restricted g.pre) e
  have l := (content_length f.high.1).trans (content_length g.high.1).symm
  obtain ⟨b,d⟩ := equal_split (by simpa [shift] using l :
    (shift A.length v).length=(shift A.length v').length) h
  exact ⟨a,shift_inj b,d⟩

def Upper (B : Code) := Positive B ∧ B≠[] ∧ ∀ i, i+1<B.length → 2≤freq B i

theorem legal_iff {n : Nat} (x : Word n) :
    Bounds 0 (List.ofFn x) ↔ Legal x := by
  induction n with
  | zero => simp [Bounds,Legal]
  | succ n =>
    suffices ∀ m q (y : Word m), Bounds q (List.ofFn y) ↔
        (∀ i, i.val=0 → y i≤q) ∧ ∀ i j, j.val=i.val+1 → y j≤y i+1 by
      simpa [Legal] using this (n+1) 0 x
    intro m
    induction m with
    | zero => simp [Bounds]
    | succ m ih =>
      intro q y
      rw [List.ofFn_succ,Bounds,ih]
      constructor
      · rintro ⟨a,b,d⟩
        constructor
        · intro i e;rw [show i=0 from Fin.ext e];exact a
        intro i j h
        cases j using Fin.cases
        · simp at h
        rename_i j
        cases i using Fin.cases
        · exact b j (by simpa using h)
        rename_i i
        exact d i j (by simpa using h)
      rintro ⟨a,b⟩
      exact ⟨a 0 rfl,fun i e => b 0 i.succ (by simp [e]),
        fun i j e => b i.succ j.succ (by simp [e])⟩

theorem high_connected {n : Nat} (h : Upper B) (x y : Word n)
    (f : Words false true B (List.ofFn x)) (g : Words false true B (List.ofFn y)) :
    Walk Edge x y := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨hx,lx⟩ := root.mp f
  obtain ⟨hy,ly⟩ := root.mp g
  have mx : ∀ i, mult x i=freq B i := fun i => (counts x i).symm.trans (hx i)
  have my : ∀ i, mult y i=freq B i := fun i => (counts y i).symm.trans (hy i)
  apply Peak.connected (M:=B.length-1) ((legal_iff x).mp lx) ((legal_iff y).mp ly)
  · constructor
    · intro i
      have := alphabet hx _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      omega
    have ne : 0<B.length := List.length_pos_iff.mpr b
    have r : B.length-1<B.length := by omega
    have e : 0<freq B (B.length-1) := by
      unfold freq;rw [List.getElem?_eq_getElem r]
      exact a _ (List.getElem_mem r)
    exact List.mem_ofFn.mp (List.count_pos_iff.mp (by rw [hx];exact e))
  · intro i d;rw [mx];exact c i (by omega)
  exact funext (fun i => (mx i).trans (my i).symm)

end Rook.Runs

-- FreeTail
namespace Rook.Runs
open Short Barrier Finite Rook.Insert
variable {n M : Nat} {x y : Word n} {i j : Fin n}

def FreeEdge (x y : Word n) :=
  Rise x ∧ Rise y ∧ ∃ i j, x i≠x j ∧ y=swap x i j

theorem unchanged (p : Walk FreeEdge x y) : mult y=mult x := by
  induction p with
  | refl => rfl
  | next _ e ih =>
    obtain ⟨_,_,i,j,_,rfl⟩ := e
    exact (mult_swap _ _ _).trans ih

theorem undo (p : Walk FreeEdge x y) : Walk FreeEdge y x := by
  induction p with
  | refl => exact .refl
  | next _ e ih =>
    obtain ⟨a,b,i,j,f,rfl⟩ := e
    exact (Walk.next .refl ⟨b,a,i,j,by simp [swap,f.symm],(swap_swap _ _ _).symm⟩).join ih

theorem trade (l : Rise x) (lt : i.val<j.val) (g : x i<x j)
    (low : ∀ r, r.val+1=i.val → x j≤x r+1)
    (last : ∀ r, j.val<r.val → x r≤x i) : FreeEdge x (swap x i j) := by
  refine ⟨l,?_,i,j,by omega,rfl⟩
  intro a b f
  have := l _ _ f
  by_cases ai : a=i
  · subst a
    by_cases bj : b=j
    · subst b;simp [swap];omega
    simp [swap,flipAt,show b≠i by omega,bj];omega
  by_cases aj : a=j
  · subst a
    have := last b (by omega)
    simp [swap,flipAt,show b≠i by omega,show b≠j by omega,show j≠i by omega];omega
  by_cases bi : b=i
  · subst b
    simpa [swap,flipAt,ai,aj] using low a f.symm
  by_cases bj : b=j
  · subst b
    simp [swap,flipAt,show j≠i by omega,ai,aj];omega
  simpa [swap,flipAt,ai,aj,bi,bj] using this

theorem bound_walk (t : ∀ i, x i<M) (p : Walk FreeEdge x y) :
    ∀ i, y i<M := by
  induction p with
  | refl => exact t
  | next _ e ih =>
    obtain ⟨_,_,i,j,_,rfl⟩ := e
    exact fun a => ih _

theorem sort_tail (l : Rise x) (t : ∀ i, x i<M) :
    ∃ y, Walk FreeEdge x y ∧ Tail.down y := by
  let flip := fun u : Word n => fun i => M-u i
  let P := fun z => ∃ u, Rise u ∧ Walk FreeEdge x u ∧ flip u=z
  obtain ⟨_,⟨y,h,w,rfl⟩,low⟩ := lex_least P (flip x) ⟨x,l,.refl,rfl⟩ n (by omega)
  have u := bound_walk t w
  refine ⟨y,w,?_⟩
  intro i
  generalize e : i.val=a
  induction a using Nat.strongRecOn generalizing i with
  | ind a ih =>
    intro j lt
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨k,ik,g,f⟩ := Peak.last_larger (i:=i) j (by omega) bad
    have step := trade h ik g (by
      intro r v
      have := ih r.val (by omega) r rfl k (by omega)
      omega) f
    have z : P (flip (swap y i k)) := ⟨_,step.2.1,w.next step,rfl⟩
    have d := low i i.isLt _ z (by
      intro r b
      simp [flip,swap,flipAt,show r≠i by omega,show r≠k by omega])
    simp [flip,swap] at d
    have := u k
    omega

theorem sorted_unique (f : Tail.down x) (g : Tail.down y) (e : mult x=mult y) : x=y := by
  apply Peak.unique (M:=0) _ _ e
  · refine ⟨by intros;omega,?_⟩
    intro i j _ l
    by_cases a : i=j
    · subst j;omega
    exact f i j (by omega)
  refine ⟨by intros;omega,?_⟩
  intro i j _ l
  by_cases a : i=j
  · subst j;omega
  exact g i j (by omega)

theorem tail_connected (l : Rise x) (r : Rise y)
    (t : ∀ i, x i<M) (s : ∀ i, y i<M) (e : mult x=mult y) : Walk FreeEdge x y := by
  obtain ⟨a,u,h⟩ := sort_tail l t
  obtain ⟨b,v,g⟩ := sort_tail r s
  have := sorted_unique h g (by rw [unchanged u,unchanged v,e])
  subst b
  exact u.join (undo v)

end Rook.Runs

-- Exchanges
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

theorem Replace.length (r : Replace a b u v) : u.length=v.length := by
  induction r <;> simp_all

theorem Replace.rev (r : Replace a b u v) : Replace b a v u := by
  induction r with
  | head => exact .head _
  | keep a _ ih => exact .keep _ ih

theorem Replace.uses (r : Replace a b u v) : a ∈ u := by
  induction r with
  | head => exact .head _
  | keep _ _ ih => exact .tail _ ih

theorem Switch.rev (r : Switch u v) : Switch v u := by
  induction r with
  | head ne r => exact .head ne.symm r.rev
  | keep _ _ ih => exact .keep _ ih

theorem Switch.length (r : Switch u v) : u.length=v.length := by
  induction r with
  | head _ r => simp [r.length]
  | keep _ _ ih => simp [ih]

theorem replace_put (x : Word n) (i : Fin n) (b : Nat) :
    Replace (x i) b (List.ofFn x) (List.ofFn (Tail.put x i b)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    cases i using Fin.cases with
    | zero =>
      simp [Tail.put]
      exact .head _
    | succ i =>
      simp only [Tail.put,Ne.symm (Fin.succ_ne_zero i),ite_false,Fin.succ_inj]
      exact Replace.keep (x 0) (ih (fun j => x j.succ) i)

theorem get_replace (r : Replace a b (List.ofFn x) v) :
    ∃ i, x i=a ∧ v=List.ofFn (Tail.put x i b) := by
  induction n generalizing v with
  | zero => rw [List.ofFn_zero] at r;cases r
  | succ n ih =>
    rw [List.ofFn_succ] at r
    cases r with
    | head =>
      refine ⟨0,rfl,?_⟩
      rw [List.ofFn_succ];simp [Tail.put,Fin.succ_ne_zero]
    | keep _ h =>
      obtain ⟨i,e,rfl⟩ := ih h
      refine ⟨i.succ,e,?_⟩
      rw [List.ofFn_succ (f:=Tail.put x i.succ b)]
      simp only [Tail.put,Ne.symm (Fin.succ_ne_zero i),ite_false,Fin.succ_inj];rfl

theorem swap_zero (x : Word (n+1)) (j : Fin n) :
    List.ofFn (swap x 0 j.succ)=x j.succ::List.ofFn (Tail.put (fun i => x i.succ) j (x 0)) := by
  rw [List.ofFn_succ]
  simp only [swap,flipAt,Fin.succ_ne_zero,ite_false,Fin.succ_inj]
  congr 2
  funext i
  unfold Tail.put
  split <;> rfl

theorem swap_succ (x : Word (n+1)) (i j : Fin n) :
    List.ofFn (swap x i.succ j.succ)=x 0::List.ofFn (swap (fun t => x t.succ) i j) := by
  rw [List.ofFn_succ]
  simp only [swap,flipAt,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j),ite_false,Fin.succ_inj]
  congr 2
  funext k
  unfold swap flipAt
  split <;> try split
  all_goals rfl

theorem swapped (x : Word n) (i j : Fin n) (h : x i≠x j) :
    Switch (List.ofFn x) (List.ofFn (swap x i j)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ]
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rename_i j
      rw [swap_zero]
      exact .head h (replace_put (fun a => x a.succ) j (x 0))
    · rename_i i
      have eq : swap x i.succ 0=swap x 0 i.succ := by
        funext t
        have z := Fin.succ_ne_zero i
        unfold swap flipAt
        repeat' split
        all_goals first | rfl | omega
      rw [eq,swap_zero]
      exact .head h.symm (replace_put (fun a => x a.succ) i (x 0))
    rw [swap_succ]
    exact .keep _ (ih _ _ _ h)

theorem get_switch (s : Switch (List.ofFn x) v) :
    ∃ i j, x i≠x j ∧ v=List.ofFn (swap x i j) := by
  induction n generalizing v with
  | zero => rw [List.ofFn_zero] at s;cases s
  | succ n ih =>
    rw [List.ofFn_succ] at s
    cases s with
    | head e r =>
      obtain ⟨j,l,rfl⟩ := get_replace r
      refine ⟨0,j.succ,by simpa [l] using e,?_⟩
      rw [swap_zero,l]
    | keep _ h =>
      obtain ⟨i,j,g,rfl⟩ := ih h
      exact ⟨i.succ,j.succ,g,(swap_succ _ _ _).symm⟩

theorem Replace.left (r : Replace a b u v) (t : Code) : Replace a b (u++t) (v++t) := by
  induction r with
  | head => exact .head _
  | keep _ _ ih => exact .keep _ ih

theorem Replace.right (r : Replace a b u v) (t : Code) : Replace a b (t++u) (t++v) := by
  induction t with
  | nil => exact r
  | cons _ _ ih => exact .keep _ ih

theorem Switch.left (r : Switch u v) (t : Code) : Switch (u++t) (v++t) := by
  induction r with
  | head e r => exact .head e (r.left t)
  | keep _ _ ih => exact .keep _ ih

theorem Switch.right (r : Switch u v) (t : Code) : Switch (t++u) (t++v) := by
  induction t with
  | nil => exact r
  | cons _ _ ih => exact .keep _ ih

theorem Switch.across (ne : a≠b) (r : Replace a b u v) (s : Replace b a t w) :
    Switch (u++t) (v++w) := by
  induction r with
  | head l => exact .head ne (s.right l)
  | keep _ _ ih => exact .keep _ ih

theorem Replace.split (l : u.length=v.length) (r : Replace a b (u++t) (v++w)) :
    Replace a b u v ∧ t=w ∨ u=v ∧ Replace a b t w := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons d u ih =>
    cases v with
    | nil => simp at l
    | cons g v =>
      have h := Nat.succ.inj l
      simp only [List.cons_append] at r
      generalize e : v++w=z at r
      cases r with
      | head =>
        obtain ⟨rfl,rfl⟩ := equal_split h e.symm
        exact .inl ⟨.head _,rfl⟩
      | keep _ r =>
        subst z
        rcases ih h r with ⟨f,s⟩|⟨rfl,s⟩
        · exact .inl ⟨.keep _ f,s⟩
        exact .inr ⟨rfl,s⟩

theorem Switch.split (l : u.length=v.length) (r : Switch (u++t) (v++w)) :
    Switch u v ∧ t=w ∨ u=v ∧ Switch t w ∨
      ∃ a b, a≠b ∧ Replace a b u v ∧ Replace b a t w := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons d u ih =>
    cases v with
    | nil => simp at l
    | cons g v =>
      have h := Nat.succ.inj l
      simp only [List.cons_append] at r
      cases r with
      | head ne f =>
        rcases Replace.split h f with ⟨p,e⟩|⟨rfl,e⟩
        · exact .inl ⟨.head ne p,e⟩
        exact .inr (.inr ⟨_,_,ne,.head _,e⟩)
      | keep _ r =>
        rcases ih h r with ⟨f,s⟩|⟨rfl,s⟩|⟨a,b,ne,f,g⟩
        · exact .inl ⟨.keep _ f,s⟩
        · exact .inr (.inl ⟨rfl,s⟩)
        exact .inr (.inr ⟨a,b,ne,.keep _ f,g⟩)

theorem Switch.content (r : Switch u v) (a : Nat) : u.count a=v.count a := by
  generalize e : u.length=n
  obtain ⟨x,rfl⟩ := list_word e
  obtain ⟨i,j,_,rfl⟩ := get_switch r
  rw [counts,counts,mult_swap]

theorem Replace.new_count (r : Replace a b u v) (ne : a≠b) :
    v.count b=u.count b+1 := by
  induction r with
  | head => simp [ne]
  | keep d h ih => simp only [List.count_cons,ih];omega

def Global (A : Code) := Words false true A
def G (A u v : Code) := Global A u ∧ Global A v ∧ Switch u v

def Part (A u : Code) :=
  Track false A.length 0 u ∧ ∀ i, u.count i≤freq A i
def D (A u v : Code) :=
  Part A u ∧ Part A v ∧ (Switch u v ∨ ∃ a b, a≠b ∧ Replace a b u v)

variable {A B : Code}

theorem Global.step (h : Global A u) (s : Switch u v) (b : Census.Bounds 0 v) :
    Global A v := root.mpr ⟨fun i => (s.content i).symm.trans (h.1 i),b⟩

theorem G.rev (h : G A u v) : G A v u := ⟨h.2.1,h.1,h.2.2.rev⟩

theorem G.back (w : Walk (G A) u v) : Walk (G A) v u := by
  induction w with
  | refl => exact .refl
  | next _ e ih => exact (Walk.next .refl e.rev).join ih

theorem to_global (v : Global A (List.ofFn x)) (r : Walk Edge x y) :
    Global A (List.ofFn y) ∧ Walk (G A) (List.ofFn x) (List.ofFn y) := by
  induction r with
  | refl => exact ⟨v,.refl⟩
  | next _ e ih =>
    obtain ⟨_,l,i,j,h,rfl⟩ := e
    have s := swapped _ i j h
    have g := ih.1.step s ((legal_iff _).mpr l)
    exact ⟨g,ih.2.next ⟨ih.1,g,s⟩⟩

theorem from_global (r : Walk (G A) (List.ofFn x) v) :
    ∃ y, List.ofFn y=v ∧ Walk Edge x y := by
  induction r with
  | refl => exact ⟨x,rfl,.refl⟩
  | next _ e ih =>
    obtain ⟨z,rfl,w⟩ := ih
    obtain ⟨i,j,h,rfl⟩ := get_switch e.2.2
    exact ⟨_,rfl,w.next ⟨(legal_iff _).mp (root.mp e.1).2,
      (legal_iff _).mp (root.mp e.2.1).2,i,j,h,rfl⟩⟩

theorem original (v : Global A (List.ofFn x)) (y : Word n) :
    Walk Edge x y ↔ Walk (G A) (List.ofFn x) (List.ofFn y) := by
  refine ⟨fun w => (to_global v w).2,?_⟩
  intro h
  obtain ⟨z,e,r⟩ := from_global h
  rwa [list_inj e] at r

theorem terminal (v : Global A u) (w : Walk (G A) u t) : Global A t := by
  cases w with
  | refl => exact v
  | next _ e => exact e.2.1

theorem upper_connected (h : Upper B) (f : Global B u) (g : Global B v) :
    Walk (G B) u v := by
  obtain ⟨x,rfl⟩ := list_word (content_length f.1)
  obtain ⟨y,rfl⟩ := list_word (content_length g.1)
  exact (original f y).mp (high_connected h x y f g)

theorem Data.part (e : Data A B u v t) : Part A u := by
  refine ⟨e.pre,?_⟩
  intro i
  have := e.content i
  rw [List.count_append] at this
  omega

theorem D.equal (e : D A u v) : u.length=v.length := by
  rcases e.2.2 with s|⟨_,_,_,s⟩ <;> exact s.length

end Rook.Runs

-- Project
namespace Rook.Runs
open Rook.Insert Finite
variable {n k a b : Nat} {x y : Word n} {A B u v t w u' v' t' : Code}

theorem Replace.map (s : Replace a b u v) (f : Nat → Nat) :
    Replace (f a) (f b) (u.map f) (v.map f) := by
  induction s with
  | head => exact .head _
  | keep _ _ ih => exact .keep _ ih

theorem Switch.map (s : Switch u v) (f : Nat → Nat)
    (inj : ∀ a ∈ u, ∀ b ∈ u, f a=f b → a=b) : Switch (u.map f) (v.map f) := by
  induction s with
  | head ne r => exact .head (fun h => ne (inj _ (.head _) _ (.tail _ r.uses) h)) (r.map f)
  | keep _ _ ih =>
    exact .keep _ (ih fun a u b v => inj a (.tail _ u) b (.tail _ v))

theorem Switch.shifted (s : Switch u v) (k : Nat) :
    Switch (shift k u) (shift k v) := s.map _ (by intros;omega)

theorem in_shift (m : a ∈ shift k u) : k<a := by
  obtain ⟨b,_,eq⟩ := List.mem_map.mp m
  omega

theorem unshift (s : Switch (shift k u) (shift k v)) : Switch u v := by
  have := s.map (fun a => a-(k+1)) (by
    intro a h b g f
    have := in_shift h
    have := in_shift g
    omega)
  simpa [shift,List.map_map,Function.comp_def] using this

theorem at_cut (e : List.ofFn x=u++k::v) (h : k ∉ u) (r : k ∉ v) :
    ∃ p, UniqueAt x k p ∧ p.val=u.length := by
  have l : n=u.length+(v.length+1) := by simpa using congrArg List.length e
  let p : Fin n := ⟨u.length,by omega⟩
  have ep : p.val=u.length := rfl
  have g := congrArg (fun w => w[p.val]?) e
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn] at g
  have xp : x p=k := by simpa [ep] using g
  refine ⟨p,⟨xp,?_⟩,ep⟩
  intro i hi
  apply Classical.byContradiction
  intro ne
  have z : mult x k=1 := by
    rw [←counts,e]
    simp [List.count_append,List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem r]
  have a := tally_lt (p:=fun t => t=p) (q:=fun t => x t=k)
    (by rintro _ rfl;exact xp) i hi ne
  rw [(tally_size _).unique (singleton _)] at a
  unfold mult at z
  omega

theorem cut_info (d : Data A B u v t) (b : B≠[]) (pos : Positive B)
    (e : List.ofFn x=glue A.length u v t) :
    ∃ p, Boundary x A.length p ∧ p.val=u.length := by
  have l := restricted d.pre
  have r := restricted d.tail
  obtain ⟨p,h,g⟩ := at_cut e
    (fun i => by have := l _ i;omega) (by
      intro i
      rcases List.mem_append.mp i with k|k
      · have := in_shift k;omega
      have := r _ k;omega)
  have a := (legal_iff _).mp (root.mp (e.symm ▸ pack d)).2
  refine ⟨p,boundary a h ?_,g⟩
  have hp : 0<freq B 0 := by
    cases B with
    | nil => contradiction
    | cons i c => exact pos i (.head _)
  have m : 0 ∈ v := List.count_pos_iff.mp (by rw [d.high.1];exact hp)
  have w : 0+(A.length+1) ∈ List.ofFn x := by
    rw [e,glue]
    exact List.mem_append.mpr (.inr (.tail _ (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨0,m,rfl⟩)))))
  obtain ⟨i,r⟩ := List.mem_ofFn.mp w
  exact ⟨i,by omega⟩

theorem same_cut (d : Data A B u v t) (f : Data A B u' v' t')
    (b : B≠[]) (pos : Positive B)
    (s : Switch (glue A.length u v t) (glue A.length u' v' t')) :
    u.length=u'.length := by
  generalize e : (glue A.length u v t).length=n
  obtain ⟨x,h⟩ := list_word e
  obtain ⟨y,g⟩ := list_word (s.length.symm.trans e)
  obtain ⟨i,ix,ie⟩ := cut_info d b pos h
  obtain ⟨j,jy,je⟩ := cut_info f b pos g
  rw [←h,←g] at s
  obtain ⟨a,r,k,q⟩ := get_switch s
  have ed : Edge x y := ⟨(legal_iff _).mp (by rw [h];exact (root.mp (pack d)).2),
    (legal_iff _).mp (by rw [g];exact (root.mp (pack f)).2),a,r,k,list_inj q⟩
  rw [←ie,←je,(jy.uniq.2 _ (fixed_step ix ed).uniq.1)]

theorem Switch.strip (h : Switch (k::u) (k::v)) : Switch u v := by
  cases h with
  | head ne _ => contradiction
  | keep _ r => exact r

theorem Replace.strip (h : Replace a b (k::u) (k::v)) (e : a≠b) :
    Replace a b u v := by
  cases h with
  | head => contradiction
  | keep _ r => exact r

theorem project_step (d : Data A B u v t) (f : Data A B u' v' t')
    (b : B≠[]) (pos : Positive B)
    (s : Switch (glue A.length u v t) (glue A.length u' v' t')) :
    (D A u u' ∧ v=v') ∨ (u=u' ∧ G B v v') ∨ (u=u' ∧ v=v') := by
  have e := same_cut d f b pos s
  have h : (shift A.length v).length=(shift A.length v').length := by
    simp [shift,content_length d.high.1,content_length f.high.1]
  rcases Switch.split e s with ⟨l,r⟩|⟨rfl,r⟩|⟨a,b,g,l,r⟩
  · have := (equal_split h (List.cons.inj r).2).1
    exact .inl ⟨⟨d.part,f.part,.inl l⟩,shift_inj this⟩
  · right
    rcases Switch.split h r.strip with ⟨z,_⟩|⟨z,_⟩|⟨a,b,_,z,p⟩
    · exact .inl ⟨rfl,d.high,f.high,unshift z⟩
    · exact .inr ⟨rfl,shift_inj z⟩
    have := in_shift z.uses
    have := restricted f.tail a p.rev.uses
    omega
  left
  rcases Replace.split h (r.strip g.symm) with ⟨z,_⟩|⟨z,_⟩
  · have := in_shift z.uses
    have := restricted f.pre b l.rev.uses
    omega
  exact ⟨⟨d.part,f.part,.inr ⟨a,b,g,l⟩⟩,shift_inj z⟩

theorem project_path (d : Data A B u v t) (b : B≠[]) (pos : Positive B)
    (p : Walk (G (A++1::B)) (glue A.length u v t) w) :
    ∃ a y r, Data A B a y r ∧ glue A.length a y r=w ∧ Walk (D A) u a ∧ Walk (G B) v y := by
  induction p with
  | refl => exact ⟨_,_,_,d,rfl,.refl,.refl⟩
  | @next z w _ e ih =>
    obtain ⟨a,y,r,g,rfl,x1,x2⟩ := ih
    obtain ⟨a',y',r',f,rfl⟩ := unpack e.2.1
    refine ⟨_,_,_,f,rfl,?_⟩
    rcases project_step g f b pos e.2.2 with ⟨h,rfl⟩|⟨rfl,h⟩|⟨rfl,rfl⟩
    · exact ⟨x1.next h,x2⟩
    · exact ⟨x1,x2.next h⟩
    exact ⟨x1,x2⟩

theorem project_both (d : Data A B u v t) (f : Data A B u' v' t')
    (b : B≠[]) (pos : Positive B)
    (p : Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u' v' t')) :
    Walk (D A) u u' ∧ Walk (G B) v v' := by
  obtain ⟨a,y,r,g,e,x1,x2⟩ := project_path d b pos p
  obtain ⟨rfl,rfl,_⟩ := unique g f e
  exact ⟨x1,x2⟩

end Rook.Runs

-- Lifting
namespace Rook.Runs
open Rook.Insert Finite Barrier
open Census (Bounds)
variable {n k : Nat} {A B u v t w u' v' t' : Code} {x y : Word n}

theorem tail_test : Track true k k (List.ofFn x) ↔ Rise x ∧ ∀ i, x i<k := by
  rw [legal_track]
  have e : ∀ m q (y : Word m), Bounds q (List.ofFn y) ↔
      (∀ i, i.val=0 → y i≤q) ∧ ∀ i j, j.val=i.val+1 → y j≤y i+1 := by
    intro m
    induction m with
    | zero => simp [Bounds]
    | succ m ih =>
      intro q y
      rw [List.ofFn_succ,Bounds,ih]
      constructor
      · rintro ⟨a,b,d⟩
        constructor
        · intro i e;rw [show i=0 from Fin.ext e];exact a
        intro i j h
        cases j using Fin.cases
        · simp at h
        rename_i j
        cases i using Fin.cases
        · exact b j (by simpa using h)
        rename_i i
        exact d i j (by simpa using h)
      rintro ⟨a,b⟩
      exact ⟨a 0 rfl,fun i e => b 0 i.succ (by simp [e]),
        fun i j e => b i.succ j.succ (by simp [e])⟩

  rw [e]
  constructor
  · rintro ⟨⟨_,h⟩,a⟩
    exact ⟨h,fun i => a _ (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩
  rintro ⟨f,b⟩
  refine ⟨⟨fun i _ => Nat.le_of_lt (b i),f⟩,?_⟩
  intro a h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact b i

theorem tail_move (h : Data A B u v (List.ofFn x)) (w : Walk FreeEdge x y) :
    Data A B u v (List.ofFn y) ∧ Walk (G (A++1::B))
      (glue A.length u v (List.ofFn x)) (glue A.length u v (List.ofFn y)) := by
  induction w with
  | refl => exact ⟨h,.refl⟩
  | @next a b _ e ih =>
    obtain ⟨f,t⟩ := ih
    have r := bound_walk (tail_test.mp f.tail).2 (Walk.next .refl e)
    obtain ⟨_,l,i,j,ne,rfl⟩ := e
    have s := swapped _ i j ne
    have d : Data A B u v (List.ofFn (swap a i j)) := by
      refine ⟨f.pre,f.high,tail_test.mpr ⟨l,r⟩,?_⟩
      intro k
      rw [← (s.right u).content k,f.content]
    exact ⟨d,t.next ⟨pack f,pack d,(.right (.keep _ (s.right _)) _)⟩⟩

theorem align_tail (h : Data A B u v t) (g : Data A B u v t') :
    Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u v t') := by
  have l := content_length h.content
  have r := content_length g.content
  rw [List.length_append] at l r
  obtain ⟨x,rfl⟩ := list_word (n:=A.sum-u.length) (u:=t) (by omega)
  obtain ⟨y,rfl⟩ := list_word (n:=A.sum-u.length) (u:=t') (by omega)
  obtain ⟨a,b⟩ := tail_test.mp h.tail
  obtain ⟨d,e⟩ := tail_test.mp g.tail
  have m : mult x=mult y := by
    funext i
    have := (h.content i).trans (g.content i).symm
    rw [List.count_append,List.count_append,counts,counts] at this
    omega
  exact (tail_move h (tail_connected a d b e m)).2

theorem lift_high (h : Data A B u v t) (p : Walk (G B) v v') :
    Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u v' t) := by
  induction p with
  | refl => exact .refl
  | next _ e ih =>
    exact ih.next ⟨pack ⟨h.pre,e.1,h.tail,h.content⟩,pack ⟨h.pre,e.2.1,h.tail,h.content⟩,
      .right (.keep _ ((e.2.2.shifted _).left _)) _⟩

theorem sorted_tail (h : Data A B u v t) :
    ∃ x : Word t.length, Data A B u v (List.ofFn x) ∧ Tail.down x ∧
      Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u v (List.ofFn x)) := by
  obtain ⟨x,g⟩ := list_word (n:=t.length) (u:=t) rfl
  have f : Data A B u v (List.ofFn x) := by rwa [g]
  obtain ⟨l,b⟩ := tail_test.mp f.tail
  obtain ⟨y,p,a⟩ := sort_tail l b
  obtain ⟨d,r⟩ := tail_move f p
  rw [g] at r
  exact ⟨y,d,a,r⟩

theorem Replace.position {a b : Nat} (r : Replace a b u v) :
    ∃ s t, u=s++a::t ∧ v=s++b::t := by
  induction r with
  | head t => exact ⟨[],t,rfl,rfl⟩
  | keep d _ ih =>
    obtain ⟨s,t,rfl,rfl⟩ := ih
    exact ⟨d::s,t,rfl,rfl⟩

theorem interval {a b z q : Nat} {s : Code}
    (h : Track false k q (s++a::w)) (g : Track false k q (s++b::w))
    (l : min a b≤z) (r : z≤max a b) : Track false k q (s++z::w) := by
  induction s generalizing q with
  | cons x s ih => exact ⟨h.1,h.2.1,ih h.2.2 g.2.2⟩
  | nil =>
    cases w with
    | nil => simp only [List.nil_append,Track,Bool.false_eq_true,false_or] at *;omega
    | cons v w =>
      simp only [List.nil_append,Track] at *
      exact ⟨by omega,by omega,by omega,h.2.2.2⟩

theorem trade_lift {a b : Nat} {s : Code} (d : Data A B (s++a::w) v (List.ofFn x))
    (g : Track false A.length 0 (s++b::w))
    (z : Nat × Word n) (p : Walk (Tail.Trade (min a b) (max a b)) (a,x) z) :
    Data A B (s++z.1::w) v (List.ofFn z.2) ∧
    Walk (G (A++1::B)) (glue A.length (s++a::w) v (List.ofFn x))
      (glue A.length (s++z.1::w) v (List.ofFn z.2)) := by
  induction p with
  | refl => exact ⟨d,.refl⟩
  | @next r z _ e ih =>
    obtain ⟨f,p⟩ := ih
    obtain ⟨_,down,_,_,l,u,i,ne,eq,h⟩ := e
    have front := interval d.pre g l u
    have left : Replace r.1 z.1 (s++r.1::w) (s++z.1::w) := (Replace.head w).right _
    have right : Replace z.1 r.1 (List.ofFn r.2) (List.ofFn z.2) := by
      rw [eq,h];exact replace_put _ _ _
    have diff : r.1≠z.1 := by rw [eq];exact ne
    have pair := Switch.across diff left right
    have c : Content A ((s++z.1::w)++List.ofFn z.2) :=
      fun a => (pair.content a).symm.trans (f.content a)
    have sub : Track true A.length A.length (List.ofFn z.2) := by
      apply tail_test.mpr
      refine ⟨fun j t e => Nat.le_trans (down j t (by omega)) (by omega),?_⟩
      intro j
      exact alphabet c _ (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨j,rfl⟩)))
    have cand : Data A B (s++z.1::w) v (List.ofFn z.2) := ⟨front,d.high,sub,c⟩
    exact ⟨cand,p.next ⟨pack f,pack cand,Switch.across diff left
      (.keep _ (right.right _))⟩⟩

theorem lift_step (d : Data A B u v t) (e : D A u u') :
    ∃ t', Data A B u' v t' ∧
    Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u' v t') := by
  rcases e.2.2 with r|⟨a,b,ne,r⟩
  · have c : Content A (u'++t) := fun k => ((r.left t).content k).symm.trans (d.content k)
    have f : Data A B u' v t := ⟨e.2.1.1,d.high,d.tail,c⟩
    exact ⟨t,f,.next .refl ⟨pack d,pack f,r.left _⟩⟩
  obtain ⟨x,f,down,p⟩ := sorted_tail d
  have count := r.new_count ne
  have m := f.content b
  have b' := e.2.1.2 b
  rw [List.count_append] at m
  obtain ⟨i,h⟩ := List.mem_ofFn.mp (List.count_pos_iff.mp
    (by omega : 0<(List.ofFn x).count b))
  obtain ⟨s,w,rfl,rfl⟩ := r.position
  obtain ⟨y,_,g⟩ := Tail.trade_to (lo:=min a b) (hi:=max a b) (a:=a) (w:=b) down
    (by omega) (by omega) (by omega) (by omega) ⟨i,h⟩
  obtain ⟨l,k⟩ := trade_lift f e.2.1.1 _ g
  exact ⟨_,l,p.join k⟩

theorem lift_run (d : Data A B u v t) (p : Walk (D A) u u') :
    ∃ t', Data A B u' v t' ∧
    Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u' v t') := by
  induction p with
  | refl => exact ⟨t,d,.refl⟩
  | next _ e ih =>
    obtain ⟨_,f,r⟩ := ih
    obtain ⟨_,g,s⟩ := lift_step f e
    exact ⟨_,g,r.join s⟩

theorem split_iff (d : Data A B u v t) (f : Data A B u' v' t')
    (b : B≠[]) (pos : Positive B) :
    Walk (G (A++1::B)) (glue A.length u v t) (glue A.length u' v' t') ↔
      Walk (D A) u u' ∧ Walk (G B) v v' := by
  refine ⟨project_both d f b pos,?_⟩
  rintro ⟨p,q⟩
  obtain ⟨t1,h,r⟩ := lift_run d p
  have g : Data A B u' v' t1 := ⟨h.pre,f.high,h.tail,h.content⟩
  exact r.join ((lift_high h q).join (align_tail g f))

end Rook.Runs

-- Balance
namespace Rook.Runs
open Rook.Insert Finite
variable {A B u v t w : Code}

def stock (A u : Code) := (List.range A.length).map (fun i => freq A i-u.count i)

def weight (A u : Code) := tailCount (stock A u)

theorem stock_freq (A u : Code) (i : Nat) :
    freq (stock A u) i = freq A i-u.count i := by
  by_cases l : i<A.length
  · exact freq_of _ l
  have h := Nat.le_of_not_lt l
  have r : (stock A u).length≤i := by simpa [stock] using h
  simp [freq,List.getElem?_eq_none h,List.getElem?_eq_none r]

theorem balance : Data A B u v t ↔
    Part A u ∧ Global B v ∧ Words true true (stock A u) t := by
  have eq : (stock A u).length=A.length := by simp [stock]
  simp only [Words,ite_true,eq]
  constructor
  · intro h
    refine ⟨h.part,h.high,?_,h.tail⟩
    intro i
    have := h.content i
    rw [List.count_append] at this
    rw [stock_freq];omega
  rintro ⟨a,b,c,d⟩
  refine ⟨a.1,b,d,?_⟩
  intro i
  have := a.2 i
  rw [List.count_append,c,stock_freq];omega

theorem tail_pos (A : Code) : 0<tailCount A := by
  induction A with
  | nil => exact Nat.zero_lt_one
  | cons a A ih =>
    cases A with
    | nil => exact Nat.zero_lt_one
    | cons b l =>
      exact Nat.mul_pos (positive (a:=a+b) (b:=b) (by omega)) ih

theorem high_pos (p : Positive B) : 0<highCount B := by
  induction B with
  | nil => exact Nat.zero_lt_one
  | cons a B ih =>
    have r := p a (.head _)
    have s := ih (fun i e => p i (.tail _ e))
    cases B with
    | nil => exact Nat.zero_lt_one
    | cons b l =>
      exact Nat.mul_pos (positive (a:=a+b-1) (b:=b) (by omega)) s

theorem fill (p : Part A u) (g : Global B v) : ∃ t, Data A B u v t := by
  obtain ⟨t,h⟩ := (tail_count (stock A u)).exists (tail_pos _)
  exact ⟨t,balance.mpr ⟨p,g,h⟩⟩

theorem D.endpoints (h : Part A u) (w : Walk (D A) u v) :
    Part A v ∧ u.length=v.length := by
  induction w with
  | refl => exact ⟨h,rfl⟩
  | next _ e ih => exact ⟨e.2.1,ih.2.trans e.equal⟩

abbrev Block := Code → Prop
def Components (V : Block) (E : Code → Code → Prop) (C : Block) :=
  ∃ x, V x ∧ ∀ z, C z ↔ Walk E x z

def Loc (A : Code) := Components (Part A) (D A)
def Comps (B : Code) := Components (Global B) (G B)

def combine (A B : Code) (C K : Block) (w : Code) :=
  ∃ u v t, Data A B u v t ∧ C u ∧ K v ∧ glue A.length u v t=w

variable {C K C' K' : Block}

theorem Loc.member (c : Loc A C) (m : C u) : Part A u := by
  obtain ⟨x,p,r⟩ := c
  exact (D.endpoints p ((r _).mp m)).1

theorem Comps.member (c : Comps B K) (m : K v) : Global B v := by
  obtain ⟨x,p,r⟩ := c
  exact terminal p ((r _).mp m)

theorem combined (b : B≠[]) (pos : Positive B)
    (d : Data A B u v t) (c : ∀ x, C x ↔ Walk (D A) u x)
    (k : ∀ y, K y ↔ Walk (G B) v y) (w : Code) :
    combine A B C K w ↔ Walk (G (A++1::B)) (glue A.length u v t) w := by
  constructor
  · rintro ⟨x,y,z,f,i,j,rfl⟩
    exact (split_iff d f b pos).mpr ⟨(c _).mp i,(k _).mp j⟩
  intro h
  obtain ⟨x,y,z,f,rfl⟩ := unpack (terminal (pack d) h)
  obtain ⟨i,j⟩ := (split_iff d f b pos).mp h
  exact ⟨_,_,_,f,(c _).mpr i,(k _).mpr j,rfl⟩

theorem components_step (b : B≠[]) (pos : Positive B) (L : Block) :
    Comps (A++1::B) L ↔
      ∃ C K, Loc A C ∧ Comps B K ∧ combine A B C K=L := by
  constructor
  · rintro ⟨w,p,r⟩
    obtain ⟨x,y,z,d,rfl⟩ := unpack p
    refine ⟨Walk (D A) x,Walk (G B) y,⟨x,d.part,fun _ => .rfl⟩,
      ⟨y,d.high,fun _ => .rfl⟩,funext fun u => propext ?_⟩
    exact (combined b pos d (fun _ => Iff.rfl) (fun _ => Iff.rfl) u).trans (r u).symm
  rintro ⟨C,K,⟨x,p,c⟩,⟨y,q,k⟩,rfl⟩
  obtain ⟨_,d⟩ := fill p q
  exact ⟨_,pack d,combined b pos d c k⟩

theorem read_pair (c : Loc A C) (k : Comps B K)
    (e : combine A B C K=combine A B C' K') (i : C u) (j : K v) :
    C' u ∧ K' v := by
  obtain ⟨t,d⟩ := fill (c.member i) (k.member j)
  have h : combine A B C K (glue A.length u v t) := ⟨_,_,_,d,i,j,rfl⟩
  rw [e] at h
  obtain ⟨_,_,_,f,q,r,g⟩ := h
  obtain ⟨rfl,rfl,_⟩ := unique f d g
  exact ⟨q,r⟩

theorem combine_inj (c : Loc A C) (k : Comps B K) (c' : Loc A C') (k' : Comps B K')
    (e : combine A B C K=combine A B C' K') : C=C' ∧ K=K' := by
  have witness {V : Block} {E : Code → Code → Prop} {T : Block} (h : Components V E T) :
      ∃ u, T u := by
    obtain ⟨x,_,r⟩ := h
    exact ⟨x,(r x).mpr .refl⟩
  obtain ⟨_,i⟩ := witness c
  obtain ⟨_,j⟩ := witness k
  obtain ⟨_,a⟩ := witness c'
  obtain ⟨_,b⟩ := witness k'
  exact ⟨funext fun _ => propext ⟨fun h => (read_pair c k e h j).1,
    fun h => (read_pair c' k' e.symm h b).1⟩,
    funext fun _ => propext ⟨fun h => (read_pair c k e i h).2,
    fun h => (read_pair c' k' e.symm a h).2⟩⟩

end Rook.Runs

-- Combine
namespace Rook.Runs
open Rook.Insert Finite
variable {A B H u v t : Code} {C K : Block} {m n : Nat}

theorem count_step (b : B≠[]) (pos : Positive B) (p : Size (Loc A) m)
    (q : Size (Comps B) n) : Size (Comps (A++1::B)) (m*n) := by
  apply ((p.prod q).image (fun z => combine A B z.1 z.2) (by
    rintro ⟨c,k⟩ ⟨i,j⟩ ⟨c',k'⟩ ⟨a,d⟩ e
    obtain ⟨rfl,rfl⟩ := combine_inj i j a d e
    rfl)).congr
  intro L
  rw [components_step b pos L]
  exact ⟨by rintro ⟨⟨C,K⟩,⟨i,j⟩,e⟩;exact ⟨_,_,i,j,e⟩,
    by rintro ⟨C,K,i,j,e⟩;exact ⟨(C,K),⟨i,j⟩,e⟩⟩

def key (k : Nat) (w : Code) := w.takeWhile (fun i => i<k)

theorem read_key {k : Nat} (h : Under k u) (v t : Code) :
    key k (glue k u v t)=u := by
  induction u with
  | nil => simp [key,glue]
  | cons a u ih =>
    have lt := h a (.head _)
    change key k (a::glue k u v t)=_
    simp only [key,List.takeWhile_cons,decide_eq_true lt,ite_true]
    exact congrArg (List.cons a) (ih (fun _ i => h _ (.tail _ i)))

theorem key_size (c : Part A u) (h : C u) (k : Comps B K) (q : Size K n) :
    Size (fun w => combine A B C K w ∧ key A.length w=u) (n*weight A u) := by
  apply ((q.prod (tail_count (stock A u))).image
    (fun z => glue A.length u z.1 z.2) (by
      rintro ⟨v,t⟩ ⟨a,b⟩ ⟨v',t'⟩ ⟨a',b'⟩ e
      obtain ⟨_,rfl,rfl⟩ := unique (balance.mpr ⟨c,k.member a,b⟩)
        (balance.mpr ⟨c,k.member a',b'⟩) e
      rfl)).congr
  intro w
  constructor
  · rintro ⟨⟨v,t⟩,⟨i,j⟩,rfl⟩
    exact ⟨⟨u,v,t,balance.mpr ⟨c,k.member i,j⟩,h,i,rfl⟩,read_key (restricted c.1) _ _⟩
  rintro ⟨⟨x,v,t,d,_,j,rfl⟩,e⟩
  rw [read_key (restricted d.pre)] at e
  subst x
  exact ⟨(v,t),⟨j,(balance.mp d).2.2⟩,rfl⟩

theorem order_step (c : Loc A C) (k : Comps B K) (p : Total C (weight A) m)
    (q : Size K n) : Size (combine A B C K) (m*n) := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := p
  have g := by_key (combine A B C K) (key A.length) (fun u => n*weight A u) l nd
    (fun u i => key_size (c.member ((mem _).mp i)) ((mem _).mp i) k q)
  rw [map_mul (f:=weight A) l n (fun _ _ => rfl),Nat.mul_comm] at g
  apply g.congr
  intro w
  refine ⟨And.left,fun h => ⟨h,(mem _).mpr ?_⟩⟩
  obtain ⟨x,v,t,d,i,_,rfl⟩ := h
  rwa [read_key (restricted d.pre)]

theorem high_component (h : Upper H) (K : Block) : Comps H K ↔ K=Global H := by
  constructor
  · rintro ⟨x,v,r⟩
    exact funext fun z => propext ((r z).trans ⟨terminal v,upper_connected h v⟩)
  rintro rfl
  obtain ⟨x,v⟩ := (high_count H h.1).exists (high_pos h.1)
  exact ⟨x,v,fun _ => ⟨upper_connected h v,terminal v⟩⟩

theorem empty_iff (u : Code) : Part [] u ↔ u=[] := by
  cases u <;> simp [Part,Track]

theorem empty_component (C : Block) : Loc [] C ↔ C=Part [] := by
  constructor
  · intro h
    obtain ⟨x,p,r⟩ := h
    rw [empty_iff] at p
    subst x
    refine funext fun z => propext ((r z).trans ⟨fun w => (D.endpoints
      ((empty_iff _).mpr rfl) w).1,fun a => ?_⟩)
    rw [(empty_iff _).mp a]
    exact .refl
  rintro rfl
  have e := (empty_iff []).mpr rfl
  exact ⟨[],e,fun z => ⟨fun a => by rw [(empty_iff _).mp a];exact .refl,
    fun w => (D.endpoints e w).1⟩⟩

theorem empty_factors : Size (Loc []) 1 ∧ Total (Part []) (weight []) 1 :=
  ⟨(singleton (Part [])).congr (fun C => (empty_component C).symm),
    ⟨[[]],⟨by simp,fun u => by simp [empty_iff]⟩,rfl⟩⟩

end Rook.Runs

-- Plans
namespace Rook.Runs
open Rook.Insert Finite
variable {A B H : Code} {L : List Code}

def Thick (A : Code) := ∀ i ∈ A, 2≤i

inductive Plan : Code → List Code → Code → Prop where
  | high {H : Code} (h : Upper H) : Plan H [] H
  | cut {B H : Code} {L : List Code} (A : Code) (a : Thick A) (p : Plan B L H) : Plan (A++1::B) (A::L) H

theorem Plan.valid (p : Plan B L H) : Positive B ∧ B≠[] := by
  induction p with
  | high h => exact ⟨h.1,h.2.1⟩
  | cut A a p ih =>
    refine ⟨?_,by simp⟩
    intro i e
    rcases List.mem_append.mp e with r|r
    · exact Nat.le_trans (by decide : 1≤2) (a i r)
    rcases List.mem_cons.mp r with rfl|s
    · exact Nat.le_refl _
    exact ih.1 i s

theorem exists_plan (pos : Positive B) (b : B≠[]) : ∃ L H, Plan B L H := by
  induction B with
  | nil => contradiction
  | cons a B ih =>
    have pa := pos a (.head _)
    by_cases z : B=[]
    · subst B
      exact ⟨_,_,.high ⟨pos,b,by simp⟩⟩
    obtain ⟨L,H,p⟩ := ih (fun i e => pos i (.tail _ e)) z
    by_cases e : a=1
    · subst a
      exact ⟨_,_,.cut [] (by simp [Thick]) p⟩
    cases p with
    | high h =>
      refine ⟨_,_,.high ⟨pos,b,?_⟩⟩
      intro i l
      cases i with
      | zero => simpa [freq] using (by omega : 2≤a)
      | succ i => exact h.2.2 i (by simp at l;omega)
    | cut A g p =>
      refine ⟨_,_,.cut (a::A) ?_ p⟩
      intro i m
      rcases List.mem_cons.mp m with rfl|r
      · omega
      exact g i r

def assemble : List Code → Code → Code
  | [],H => H
  | A::L,H => A++1::assemble L H

theorem Plan.eq (p : Plan B L H) : assemble L H=B := by
  induction p with
  | high => rfl
  | cut A _ _ ih => simp only [assemble,ih]

def Tuple : List Code → List Block → Prop
  | [],[] => True
  | A::L,C::T => Loc A C ∧ Tuple L T
  | _,_ => False

def realize : List Code → Code → List Block → Block
  | [],H,_ => Global H
  | A::L,H,C::T => combine A (assemble L H) C (realize L H T)
  | _::_,_,[] => fun _ => False

variable {T S : List Block}

theorem realize_valid (p : Plan B L H) (h : Tuple L T) :
    Comps B (realize L H T) := by
  induction p generalizing T with
  | high g => exact (high_component g _).mpr rfl
  | cut A a p ih =>
    cases T with
    | nil => contradiction
    | cons C T =>
      rw [realize,p.eq]
      exact (components_step p.valid.2 p.valid.1 _).mpr ⟨_,_,h.1,ih h.2,rfl⟩

theorem tuple_unique (p : Plan B L H) (h : Tuple L T) (k : Tuple L S)
    (e : realize L H T=realize L H S) : T=S := by
  induction p generalizing T S with
  | high =>
    cases T <;> cases S <;> first | contradiction | rfl
  | cut A a p ih =>
    cases T with
    | nil => contradiction
    | cons C T =>
      cases S with
      | nil => contradiction
      | cons K S =>
        rw [realize,realize,p.eq] at e
        obtain ⟨rfl,g⟩ := combine_inj h.1 (realize_valid p h.2) k.1 (realize_valid p k.2) e
        rw [ih h.2 k.2 g]

theorem factor (p : Plan B L H) (K : Block) :
    Comps B K ↔ ∃ T, Tuple L T ∧ realize L H T=K ∧
      ∀ S, Tuple L S → realize L H S=K → S=T := by
  refine ⟨fun h => ?_,by rintro ⟨T,t,rfl,_⟩;exact realize_valid p t⟩
  suffices ∃ T, Tuple L T ∧ realize L H T=K by
    obtain ⟨T,t,rfl⟩ := this
    exact ⟨T,t,rfl,fun _ s => tuple_unique p s t⟩
  induction p generalizing K with
  | high g => exact ⟨[],True.intro,((high_component g K).mp h).symm⟩
  | cut A a p ih =>
    obtain ⟨C,Q,c,q,rfl⟩ := (components_step p.valid.2 p.valid.1 _).mp h
    obtain ⟨T,t,rfl⟩ := ih Q q
    exact ⟨C::T,⟨c,t⟩,by rw [realize,p.eq]⟩

def Counts : List Code → List Nat → Prop
  | [],[] => True
  | A::L,n::ns => Size (Loc A) n ∧ Counts L ns
  | _,_ => False

def Weights : List Code → List Block → List Nat → Prop
  | [],[],[] => True
  | A::L,C::T,m::ms => Total C (weight A) m ∧ Weights L T ms
  | _,_,_ => False

theorem component_count (p : Plan B L H) {ns : Code} (n : Counts L ns) :
    Size (Comps B) ns.prod := by
  induction p generalizing ns with
  | high h =>
    cases ns with
    | nil => exact (singleton (Global _)).congr (fun K => (high_component h K).symm)
    | cons => contradiction
  | cut A a p ih =>
    cases ns with
    | nil => contradiction
    | cons m ns => exact count_step p.valid.2 p.valid.1 n.1 (ih n.2)

theorem component_order (p : Plan B L H) (h : Tuple L T) {ms : Code}
    (w : Weights L T ms) :
    Size (realize L H T) (ms.prod * highCount H) := by
  induction p generalizing T ms with
  | high g =>
    cases ms with
    | nil => rw [List.prod_nil,Nat.one_mul];exact high_count _ g.1
    | cons => cases T <;> contradiction
  | cut A a p ih =>
    cases T with
    | nil => contradiction
    | cons C T =>
      cases ms with
      | nil => contradiction
      | cons m ms =>
        rw [List.prod_cons,Nat.mul_assoc,realize,p.eq]
        exact order_step h.1 (realize_valid p h.2) w.1 (ih h.2 w.2)

theorem Part.bound {u : Code} (h : Part A u) : u.length ≤ A.sum := by
  obtain ⟨t,d⟩ := fill h (B:=[]) (v:=[]) (by simp [Global,Words,content_nil,Track])
  have := content_length d.content
  rw [List.length_append] at this;omega

theorem loc_finite (A : Code) : ∃ n, Size (Loc A) n := by
  let l := (Tiles.candidates A.sum A.length).map (Walk (D A))
  obtain ⟨r,d,g⟩ := sublist (Loc A) l
  refine ⟨_,r,⟨d,fun C => (g C).trans ⟨And.right,fun c => ⟨?_,c⟩⟩⟩,rfl⟩
  obtain ⟨x,h,f⟩ := c
  exact List.mem_map.mpr ⟨x,Tiles.candidates_mem h.bound (restricted h.1),
    funext fun u => propext (f u).symm⟩

theorem counts_exist (L : List Code) : ∃ ns, Counts L ns := by
  induction L with
  | nil => exact ⟨[],True.intro⟩
  | cons A L ih =>
    obtain ⟨n,a⟩ := loc_finite A
    obtain ⟨ns,b⟩ := ih
    exact ⟨n::ns,a,b⟩

theorem weights_exist (h : Tuple L T) : ∃ ms, Weights L T ms := by
  induction L generalizing T with
  | nil =>
    cases T with
    | nil => exact ⟨[],True.intro⟩
    | cons => contradiction
  | cons A L ih =>
    cases T with
    | nil => contradiction
    | cons C T =>
      obtain ⟨ms,q⟩ := ih h.2
      obtain ⟨r,d,g⟩ := sublist C (Tiles.candidates A.sum A.length)
      refine ⟨(r.map (weight A)).sum::ms,⟨r,⟨d,?_⟩,rfl⟩,q⟩
      intro u
      exact (g u).trans ⟨And.right,fun c => ⟨Tiles.candidates_mem
        (Loc.member h.1 c).bound (restricted (Loc.member h.1 c).1),c⟩⟩

end Rook.Runs

-- Interface
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A u v : Code} {n M : Nat} {x y : Word n}

theorem Part.nonempty (a : A≠[]) (p : Part A u) : 0<u.length := by
  cases u with
  | nil => have h := p.1; simp [Track] at h;have := List.length_pos_iff.mpr a;omega
  | cons => simp

theorem part_iff (l : A.length=M+1) (x : Word n) :
    Part A (List.ofFn x) ↔ Vertex M (freq A) x := by
  constructor
  · intro h
    have hn : 0<n := by simpa using h.nonempty (by intro e;simp [e] at l)
    have e := h.1
    rw [l,slice_iff x hn] at e
    exact ⟨hn,e,fun i _ => by rw [← Insert.counts]; exact h.2 i⟩
  intro h
  have r := (slice_iff x h.nonempty).mpr h.slice
  rw [← l] at r
  refine ⟨r,?_⟩
  intro i
  by_cases g : i≤M
  · rw [Insert.counts];exact h.fits _ g
  rw [count_low (restricted r) (by omega)]
  exact Nat.zero_le _

theorem local_step (l : A.length=M+1) :
    D A (List.ofFn x) (List.ofFn y) ↔ Step M (freq A) x y := by
  simp only [D,part_iff l,Step]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro (s|⟨a,b,g,r⟩)
    · obtain ⟨i,j,h,t⟩ := get_switch s
      have e := list_inj t
      exact ⟨fun f => h (by have := congrFun (f.trans e) i;simpa [swap] using this),
        .inl ⟨i,j,e⟩⟩
    obtain ⟨i,f,t⟩ := get_replace r
    have e := list_inj t
    subst y
    exact ⟨fun w => g (by have := congrFun w i;simpa [Tail.put,f] using this),
      .inr ⟨i,fun j h => by simp [Tail.put,h]⟩⟩
  rintro ⟨ne,⟨i,j,rfl⟩|⟨i,h⟩⟩
  · left
    apply swapped
    intro e
    apply ne
    funext a
    by_cases p : a=i
    · subst a;simpa [swap] using e
    by_cases q : a=j
    · subst a;simpa [swap] using e.symm
    simp [swap,flipAt,p,q]
  right
  have g : x i≠y i := by
    intro e
    apply ne
    funext t
    by_cases b : t=i
    · rwa [b]
    exact (h t b).symm
  have e : y=Tail.put x i (y i) := by
    funext t
    by_cases b : t=i <;> simp [Tail.put,b,h]
  refine ⟨x i,y i,g,?_⟩
  conv => rhs;rw [e]
  exact replace_put _ _ _

theorem local_path (l : A.length=M+1) (x y : Word n) :
    Walk (D A) (List.ofFn x) (List.ofFn y) ↔ Walk (Step M (freq A)) x y := by
  constructor
  · intro h
    suffices ∀ u, Walk (D A) (List.ofFn x) u →
        ∃ z, List.ofFn z=u ∧ Walk (Step M (freq A)) x z by
      obtain ⟨z,e,p⟩ := this _ h
      rwa [list_inj e] at p
    intro u w
    induction w with
    | refl => exact ⟨_,rfl,.refl⟩
    | @next u v _ e ih =>
      obtain ⟨z,rfl,p⟩ := ih
      obtain ⟨t,rfl⟩ := list_word (e.equal.symm.trans List.length_ofFn)
      exact ⟨_,rfl,p.next ((local_step l).mp e)⟩
  intro h
  induction h with
  | refl => exact .refl
  | next _ e ih => exact ih.next ((local_step l).mpr e)

theorem cover (p : Part A u) {i : Nat} (b : i<A.length) : 0<u.count i := by
  obtain ⟨x,e⟩ := list_word (n:=u.length) (u:=u) rfl
  rw [←e] at p ⊢
  have v := (part_iff (A:=A) (M:=A.length-1) (by omega) x).mp p
  rw [Insert.counts]
  exact hits v.slice v.nonempty i (by omega)

theorem part_exists (a : Thick A) : ∃ u, Part A u := by
  by_cases e : A=[]
  · subst A;exact ⟨[],(empty_iff _).mpr rfl⟩
  have h := List.length_pos_iff.mpr e
  let M := A.length-1
  have l : A.length=M+1 := by unfold M;omega
  have c : ∀ i, i≤M → 1≤freq A i := by
    intro i t
    have b : i<A.length := by omega
    rw [freq,List.getElem?_eq_getElem b]
    exact Nat.le_trans (by decide : 1≤2) (a _ (List.getElem_mem b))
  have q : ∀ j, j≤M+1 → j≤total (freq A) j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro b
      have := c j (by omega)
      have := ih (by omega)
      rw [total];omega
  obtain ⟨x,v,_⟩ := sorted_exists c (Nat.le_refl (M+1)) (q _ (Nat.le_refl _))
  exact ⟨_,(part_iff l x).mpr v⟩

end Rook.Runs

-- Flow
namespace Rook.Runs
open Rook.Insert
variable {A L R u v w t : Code} {p q r d k a b i : Nat}

def Flow : Nat → Nat → Code → Prop
  | p,q,[] => q≤p
  | p,q,a::u => a≤p ∧ Flow (a+1) q u

theorem Flow.weaken (f : Flow p q u) (h : p≤a) (g : b≤q) : Flow a b u := by
  induction u generalizing p a with
  | nil => simp [Flow] at *;omega
  | cons i u ih =>
    exact ⟨Nat.le_trans f.1 h,ih f.2 (Nat.le_refl _)⟩

theorem Flow.link (f : Flow p q u) (g : Flow q r v) : Flow p r (u++v) := by
  induction u generalizing p with
  | nil => exact g.weaken f (Nat.le_refl _)
  | cons i u ih => exact ⟨f.1,ih f.2⟩

def add (d : Nat) (u : Code) := u.map (fun i => d+i)

theorem Flow.add (f : Flow p q u) (d : Nat) : Flow (d+p) (d+q) (Runs.add d u) := by
  induction u generalizing p with
  | nil => exact Nat.add_le_add_left f _
  | cons i u ih => exact ⟨Nat.add_le_add_left f.1 _,ih f.2⟩

theorem Flow.track (f : Flow p d u) (h : Under d u) (l : p≤d) :
    Track false d p u := by
  induction u generalizing p with
  | nil => exact .inr (Nat.le_antisymm l f)
  | cons i u ih =>
    have g := h i (.head _)
    exact ⟨f.1,g,ih f.2 (fun _ m => h _ (.tail _ m)) g⟩

theorem flat (k : Nat) : Flow 0 (if k=0 then 0 else 1) (List.replicate k 0) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [List.replicate_succ,ite_eq_right (by omega)]
    refine ⟨Nat.le_refl _,?_⟩
    by_cases z : k=0
    · subst k;exact Nat.le_refl _
    rw [ite_eq_right z] at ih
    exact ih.weaken (by omega) (by omega)

theorem flat_start (h : 0<k) (g : Flow 0 q u) :
    Flow 0 (1+q) (List.replicate k 0++add 1 u) := by
  have e := flat k
  rw [ite_eq_right (by omega)] at e
  exact e.link (by simpa using g.add 1)

theorem at_add (d : Nat) (u : Code) (i : Nat) : (add d u).count (d+i)=u.count i := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change ((d+a)::add d u).count _=_
    simp [List.count_cons,ih]

theorem below_add (u : Code) (l : i<d) : (add d u).count i=0 := by
  apply List.count_eq_zero_of_not_mem
  intro h
  obtain ⟨_,_,e⟩ := List.mem_map.mp h
  omega

def Fits (A u : Code) := ∀ i, u.count i≤freq A i

theorem Fits.under (f : Fits A u) : Under A.length u := by
  intro i h
  have pos := List.count_pos_iff.mpr h
  have r := f i
  by_cases b : i<A.length
  · exact b
  simp [freq,List.getElem?_eq_none (Nat.le_of_not_lt b)] at r
  omega

theorem Fits.extend (f : Fits A (u++v)) (l : p+q≤a) :
    Fits (a::A) ((List.replicate p 0 ++ add 1 u) ++ (List.replicate q 0 ++ add 1 v)) := by
  intro i
  cases i with
  | zero =>
    simpa [List.count_append,below_add _ (by decide : 0<1),freq] using l
  | succ i =>
    have := f i
    rw [List.count_append] at this
    rw [Nat.add_comm i 1]
    simp only [List.count_append,at_add]
    rw [Nat.add_comm 1 i];simpa [freq,List.count_replicate] using this

theorem Thick.sum (e : Thick A) : 2*A.length≤A.sum := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have := e _ (.head _)
    have := ih (fun i h => e _ (.tail _ h))
    simp;omega

theorem Thick.lower (e : Thick A) (a : A≠[]) : 2≤A.sum := by
  have := e.sum
  have := List.length_pos_iff.mpr a
  omega

theorem left_band (e : Thick A) (l : p+A.length≤A.sum) :
    ∃ u w, Fits A (u++w) ∧ u.length+p=A.sum ∧ w.length=p ∧
      Flow 0 A.length u ∧ Flow A.length A.length w ∧
      (p+A.length=A.sum → Flow 0 A.length w) := by
  induction A generalizing p with
  | nil =>
    simp at l
    subst p
    exact ⟨[],[],by simp [Fits],rfl,rfl,Nat.le_refl _,Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons a A ih =>
    have aa := e _ (.head _)
    have h : Thick A := fun _ i => e _ (.tail _ i)
    have := h.sum
    simp only [List.sum_cons,List.length_cons] at l ⊢
    let y := min p (A.sum-A.length)
    let z := p-y
    have yz : z+y=p ∧ z<a ∧ y+A.length≤A.sum ∧ (0<z → y+A.length=A.sum) := by
      unfold z y;omega
    obtain ⟨u,w,f,i,j,b,c,g⟩ := ih h yz.2.2.1
    refine ⟨List.replicate (a-z) 0++add 1 u,List.replicate z 0++add 1 w,
      f.extend (by omega),?_,?_,?_,?_,?_⟩
    · simp [add];omega
    · simp [add];omega
    · rw [Nat.add_comm A.length]; exact flat_start (by omega) b
    · rw [Nat.add_comm A.length]
      by_cases s : z=0
      · simpa [s] using c.add 1
      exact (flat_start (by omega) (g (yz.2.2.2 (by omega)))).weaken (by omega) (by omega)
    intro r
    rw [Nat.add_comm A.length]
    exact flat_start (by omega) (g (by omega))

theorem right_band (e : Thick A) (lo : A.length≤q) (hi : p+q≤A.sum) :
    ∃ v t, Fits A (v++t) ∧ v.length=p ∧ t.length=q ∧ Flow 0 0 v ∧ Flow 0 A.length t := by
  induction A generalizing p q with
  | nil =>
    simp at hi
    obtain ⟨rfl,rfl⟩ := hi
    exact ⟨[],[],by simp [Fits],rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons a A ih =>
    have aa := e _ (.head _)
    have h : Thick A := fun _ i => e _ (.tail _ i)
    have := h.sum
    simp only [List.sum_cons,List.length_cons] at hi lo ⊢
    let z := min p (a-1)
    let r := min (a-z) (q-A.length)
    have zr : z+r≤a ∧ 0<r ∧ r≤q ∧ z≤p ∧ A.length≤q-r ∧ (p-z)+(q-r)≤A.sum ∧
        (z=0 → p=0) := by unfold r z;omega
    obtain ⟨v,t,f,i,j,b,c⟩ := ih h zr.2.2.2.2.1 zr.2.2.2.2.2.1
    refine ⟨List.replicate z 0++add 1 v,List.replicate r 0++add 1 t,
      f.extend zr.1,?_,?_,?_,?_⟩
    · simp [add];omega
    · simp [add];omega
    · by_cases s : z=0
      · have : v=[] := List.length_eq_zero_iff.mp (by omega)
        simp [s,this,add,Flow]
      exact (flat_start (by omega) b).weaken (Nat.le_refl _) (by omega)
    rw [Nat.add_comm A.length]
    exact flat_start (by omega) c

end Rook.Runs

-- Collapse
namespace Rook.Runs
open Rook.Insert Local Finite
variable {L R A : Code} {n M d a k : Nat} {x y : Word n} {c : Nat → Nat}

def squeeze (k d i : Nat) := min (d+1) (i+1-k)
def cap (L R : Code) (d i : Nat) :=
  if i=0 then L.sum else if i=d+1 then R.sum else 2
def profileOf (L R : Code) (d : Nat) := L ++ List.replicate d 2 ++ R

theorem length_profile (L R : Code) (d : Nat) :
    (profileOf L R d).length=L.length+d+R.length := by simp [profileOf,Nat.add_assoc]

theorem sum_profile (L R : Code) (d : Nat) :
    (profileOf L R d).sum=L.sum+d*2+R.sum := by simp [profileOf,Nat.add_assoc]

theorem left_freq (R : Code) (d : Nat) (h : a<L.length) :
    freq (profileOf L R d) a=freq L a := by
  simp [profileOf,freq,List.getElem?_append_left h]

theorem mid_freq (L R : Code) (h : a<d) :
    freq (profileOf L R d) (L.length+a)=2 := by
  simp [profileOf,freq,List.getElem?_append_right,List.getElem?_append_left,
    h]

theorem right_freq (L R : Code) (d a : Nat) :
    freq (profileOf L R d) (L.length+d+a)=freq R a := by
  simp [profileOf,freq,List.getElem?_append_right,Nat.add_assoc]

theorem interval_bound (x : Word n) (k : Nat)
    (h : ∀ i, i<A.length → mult x (k+i)≤freq A i) :
    tally (fun j => k≤x j ∧ x j<k+A.length)≤A.sum := by
  induction A generalizing k with
  | nil =>
    have g := (tally_zero (n:=n) (fun j => k≤x j ∧ x j<k+0)).mpr (by simp)
    exact Nat.le_of_eq g
  | cons a A ih =>
    have b : mult x k≤a := h 0 (by simp)
    have s := ih (k+1) (by
      intro i e
      rw [show k+1+i=k+(i+1) by omega]
      exact h (i+1) (by simp [e]))
    rw [tally_add (S:=fun j => x j=k) (T:=fun j => k+1≤x j ∧ x j<k+1+A.length)
      (by intro i;simp;omega) (by intros;omega),List.sum_cons]
    exact Nat.add_le_add b s

theorem collapsed (l : L≠[]) (r : R≠[]) (e : (profileOf L R d).length=M+1)
    (v : Vertex M (freq (profileOf L R d)) x) :
    Vertex (d+1) (cap L R d) (squeeze L.length d ∘ x) := by
  have h := List.length_pos_iff.mpr l
  have g := List.length_pos_iff.mpr r
  rw [length_profile] at e
  refine ⟨v.nonempty,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro i a;simp only [Function.comp_apply,v.slice.legal.1 _ a,squeeze];omega
  · intro i j a
    have := v.slice.legal.2 i j a
    simp only [Function.comp_apply,squeeze];omega
  · intro i;exact Nat.min_le_left _ _
  · intro i a;simp only [Function.comp_apply,v.slice.last _ a,squeeze];omega
  intro i t
  unfold cap
  split
  · rename_i hi
    apply Nat.le_trans _ (interval_bound (A:=L) x 0 (by
      intro a b
      simpa [left_freq R d b] using v.fits a (by omega)))
    apply tally_mono
    intro j hj
    simp only [Function.comp_apply,squeeze] at hj;omega
  split
  · rename_i hi
    apply Nat.le_trans _ (interval_bound (A:=R) x (L.length+d) (by
      intro a b
      rw [←right_freq L R d a]
      exact v.fits _ (by omega)))
    apply tally_mono
    intro j hj
    have := v.slice.bound j
    simp only [Function.comp_apply,squeeze] at hj;omega
  · rw [←mid_freq L R (d:=d) (a:=i-1) (by omega)]
    apply Nat.le_trans _ (v.fits _ (by omega))
    apply tally_mono
    intro j hj
    simp only [Function.comp_apply,squeeze] at hj;omega

theorem compress_path (l : L≠[]) (r : R≠[]) (e : (profileOf L R d).length=M+1)
    (w : Walk (Step M (freq (profileOf L R d))) x y) :
    Walk (Step (d+1) (cap L R d)) (squeeze L.length d ∘ x) (squeeze L.length d ∘ y) := by
  induction w with
  | refl => exact .refl
  | @next u v _ t ih =>
    by_cases h : squeeze L.length d ∘ u=squeeze L.length d ∘ v
    · rwa [←h]
    refine ih.next ⟨collapsed l r e t.1,collapsed l r e t.2.1,h,?_⟩
    rcases t.2.2.2 with ⟨i,j,rfl⟩|⟨i,g⟩
    · exact .inl ⟨i,j,rfl⟩
    exact .inr ⟨i,fun j a => congrArg _ (g j a)⟩

theorem compress_sorted (f : Increasing x) (k d : Nat) :
    Increasing (squeeze k d ∘ x) := by
  intro i j l
  have := f i j l
  simp only [Function.comp_apply,squeeze];omega

end Rook.Runs

-- Expansion
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A L R u v w t : Code} {p q h n M k d i : Nat} {x : Word n}

def bar (k d : Nat) := add k (List.range d)

theorem bar_flow (k d : Nat) : Flow k (k+d) (bar k d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [bar,add,List.range_succ,List.map_append]
    exact ih.link (v:=[k+d]) ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem bar_count (k d i : Nat) :
    (bar k d).count i = if k≤i ∧ i<k+d then 1 else 0 := by
  induction d with
  | zero => simp [bar,add]
  | succ d ih =>
    rw [bar,add,List.range_succ,List.map_append,List.count_append]
    change (bar k d).count i+[k+d].count i=_
    rw [ih]
    simp only [List.count_cons,List.count_nil,beq_iff_eq];grind

def expanded (k d : Nat) (u w v t : Code) :=
  u ++ bar k d ++ (add (k+d) v ++ w) ++ bar k d ++ add (k+d) t

theorem expanded_fits (f : Fits L (u++w)) (g : Fits R (v++t)) (d : Nat) :
    Fits (profileOf L R d) (expanded L.length d u w v t) := by
  intro i
  have split (s : Code) (a b : Code) (l : Fits s (a++b)) (i : Nat) :
      a.count i+b.count i≤freq s i := by simpa only [List.count_append] using l i
  simp only [expanded,List.count_append,bar_count]
  by_cases l : i<L.length
  · rw [left_freq R d l,below_add v (by omega),below_add t (by omega)]
    have := split L u w f i
    split <;> omega
  have zero := count_low f.under (Nat.le_of_not_lt l)
  rw [List.count_append] at zero
  by_cases a : i<L.length+d
  · have z : freq (profileOf L R d) i=2 := by
      simpa [Nat.add_sub_of_le (Nat.le_of_not_lt l)] using
        mid_freq L R (d:=d) (a:=i-L.length) (by omega)
    rw [z,below_add v a,below_add t a]
    split <;> omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  rw [right_freq,at_add,at_add]
  have := split R v t g j
  split <;> omega

theorem expanded_flow (f : Flow 0 L.length u) (g : Flow L.length L.length w)
    (a : Flow 0 0 v) (b : Flow 0 R.length t) (d : Nat) :
    Flow 0 (profileOf L R d).length (expanded L.length d u w v t) := by
  rw [length_profile]
  exact (((f.link (bar_flow _ d)).link ((a.add (L.length+d)).link
    (g.weaken (by omega) (Nat.le_refl _)))).link (bar_flow _ d)).link (b.add (L.length+d))

theorem expand (l : Thick L) (r : Thick R) (len : (profileOf L R d).length=M+1)
    (eq : n+h=L.sum+d*2+R.sum) (pl : L.length≤p) (pr : p≤L.sum)
    (ql : R.length≤q) (qr : q+h≤R.sum) :
    ∃ x : Word n, Vertex M (freq (profileOf L R d)) x ∧
      ∃ u s t, u.length=p ∧ t.length=q ∧
        List.ofFn (squeeze L.length d ∘ x)=u++(bar L.length d).map (squeeze L.length d)
          ++s++(bar L.length d).map (squeeze L.length d)++t := by
  obtain ⟨u,w,f,lu,lw,fu,fw,_⟩ := left_band (p:=L.sum-p) l (by omega)
  obtain ⟨v,t,g,lv,lt,fv,ft⟩ := right_band (p:=R.sum-q-h) r ql (by omega)
  have b := expanded_fits f g d
  have a : Part (profileOf L R d) (expanded L.length d u w v t) :=
    ⟨(expanded_flow fu fw fv ft d).track b.under (Nat.zero_le _),b⟩
  have m : (expanded L.length d u w v t).length=n := by
    simp [expanded,bar,add];omega
  obtain ⟨x,e⟩ := list_word m
  rw [←e] at a
  let c := squeeze L.length d
  refine ⟨x,(part_iff len _).mp a,u.map c,(add (L.length+d) v++w).map c,
    (add (L.length+d) t).map c,by simp;omega,by simp [add,lt],?_⟩
  simp [←List.map_ofFn,e,expanded,c]

theorem located {a : Nat} (e : List.ofFn x=u++a::v) :
    ∃ i, x i=a ∧ i.val=u.length ∧ suffix i=v.length := by
  have l : n=u.length+(v.length+1) := by simpa using congrArg List.length e
  let i : Fin n := ⟨u.length,by omega⟩
  have ep : i.val=u.length := rfl
  have g := congrArg (fun w => w[i.val]?) e
  rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn] at g
  exact ⟨i,by simpa [ep] using g,ep,by unfold suffix;omega⟩

end Rook.Runs

-- Labels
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

theorem solo_count (L R : Code) (h : Nat) :
    Size (Solo L R h) ((extra L-h)*(extra R-h)) :=
  (Local.interval L.length L.sum h).prod (Local.interval R.length R.sum h)

theorem duo_count (l : Thick L) (r : Thick R) (h : Nat) :
    Size (Duo L R h) ((extra L+1-h)*(extra R+1-h) - if h=0 then 1 else 0) := by
  have a := l.sum
  have b := r.sum
  have g : Size (Box L R h) ((extra L+1-h)*(extra R+1-h)) := by
    rw [show extra L+1=L.sum+1-L.length by unfold extra;omega,
      show extra R+1=R.sum+1-R.length by unfold extra;omega]
    apply ((Local.interval L.length (L.sum+1) h).prod (Local.interval R.length (R.sum+1) h)).congr
    intro z
    unfold Box;omega
  by_cases e : h=0
  · subst h
    apply (remove_one (L.sum,R.sum) g (by unfold Box;simp;omega)).congr
    intro z;simp [Duo]
  simp only [e,ite_false,Nat.sub_zero]
  apply g.congr
  intro z;simp [Duo,e]

def Marked (L R : Code) (z : Index) (x : Word n) :=
  Gives 2 (cap L R 1) (squeeze L.length 1 ∘ x) (some z)

def Joined (L R : Code) (z : Index) (x : Word n) :=
  ∃ p j, Joint (cap L R 2) (squeeze L.length 2 ∘ x) p j ∧ p.val=z.1 ∧ suffix j=z.2

theorem solo_lift (l : Thick L) (r : Thick R)
    (len : (profileOf L R 1).length=M+1) (eq : n+h=(profileOf L R 1).sum)
    (z : Index) (a : Solo L R h z) :
    ∃ x : Word n, Vertex M (freq (profileOf L R 1)) x ∧ Marked L R z x := by
  rw [sum_profile] at eq
  unfold Solo at a
  obtain ⟨x,f,u,s,t,b,c,w⟩ := expand l r len eq a.1.1 (by omega) a.2.1 (by omega)
  have bar1 : (bar L.length 1).map (squeeze L.length 1)=[1] := by
    simp [bar,add,squeeze,List.range_succ]
  rw [bar1] at w
  obtain ⟨p,g,i,_⟩ := located (u:=u) (a:=1) (v:=s++1::t) (x:=squeeze L.length 1 ∘ x)
    (by simpa using w)
  obtain ⟨q,k,j,m⟩ := located (u:=u++[1]++s) (a:=1) (v:=t) (x:=squeeze L.length 1 ∘ x)
    (by simpa using w)
  simp only [List.length_append,List.length_cons,List.length_nil] at j
  have pq : p.val<q.val := by omega
  refine ⟨x,f,p,q,⟨?_,pq,g,k⟩,i.trans b,m.trans c⟩
  simp [Fixed,budget,cap]
  omega

theorem duo_lift (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[])
    (len : (profileOf L R 2).length=M+1) (eq : n+h=(profileOf L R 2).sum)
    (z : Index) (a : Duo L R h z) :
    ∃ x : Word n, Vertex M (freq (profileOf L R 2)) x ∧ Joined L R z x := by
  rw [sum_profile] at eq
  obtain ⟨a,ex⟩ := a
  unfold Box at a
  have gap : z.1+4+z.2<n := by
    by_cases e : h=0
    · have : ¬(z.1=L.sum ∧ z.2=R.sum) := fun w => ex e (Prod.ext w.1 w.2)
      omega
    omega
  obtain ⟨x,f,u,s,t,b,c,w⟩ := expand l r len eq a.1.1 (by omega) a.2.1 a.2.2
  have bar2 : (bar L.length 2).map (squeeze L.length 2)=[1,2] := by
    simp [bar,add,squeeze,List.range_succ];omega
  rw [bar2] at w
  obtain ⟨p,g,ep,_⟩ := located (u:=u) (a:=1) (v:=2::(s++1::2::t)) (x:=squeeze L.length 2 ∘ x)
    (by simpa using w)
  obtain ⟨i,k,ei,_⟩ := located (u:=u++[1]) (a:=2) (v:=s++1::2::t) (x:=squeeze L.length 2 ∘ x)
    (by simpa using w)
  obtain ⟨q,o,eq',sq⟩ := located (u:=u++[1,2]++s) (a:=1) (v:=2::t) (x:=squeeze L.length 2 ∘ x)
    (by simpa using w)
  obtain ⟨j,m,_,sj⟩ := located (u:=u++[1,2]++s++[1]) (a:=2) (v:=t) (x:=squeeze L.length 2 ∘ x)
    (by simpa using w)
  refine ⟨x,f,p,j,⟨?_,i,q,?_,?_,?_,?_,?_,g,k,o,m⟩,ep.trans b,sj.trans c⟩
  · simp [Tight,cap];omega
  all_goals
    have := List.length_pos_iff.mpr l0
    have := List.length_pos_iff.mpr r0
    simp only [suffix,List.length_append,List.length_cons,List.length_nil] at ei eq' sq sj
    omega

end Rook.Runs

-- Lower
namespace Rook.Runs
open Rook.Insert Local Finite
variable {L R A : Code} {d n h M m : Nat} {x y : Word n}

def Outside (A : Code) (n : Nat) (C : Block) :=
  Loc A C ∧ (∃ x : Word n, C (List.ofFn x)) ∧
  ∀ y : Word n, Increasing y → ¬C (List.ofFn y)

def AtLeast (A : Code) (n m : Nat) :=
  ∃ P, Size P m ∧ ∀ C, P C → Outside A n C

theorem lower (l : A.length=M+1) (Z : Index → Prop) (q : Size Z m)
    (E : Index → Word n → Prop)
    (real : ∀ z, Z z → ∃ x, Vertex M (freq A) x ∧ E z x)
    (distinct : ∀ z t x y, Vertex M (freq A) x → Vertex M (freq A) y →
      E z x → E t y → Walk (Step M (freq A)) x y → z=t)
    (out : ∀ z x y, Vertex M (freq A) x → Vertex M (freq A) y →
      E z x → Increasing y → Walk (Step M (freq A)) x y → False) : AtLeast A n m := by
  have f (z : Index) : ∃ x, Z z → Vertex M (freq A) x ∧ E z x := by
    by_cases e : Z z
    · obtain ⟨x,r⟩ := real z e
      exact ⟨x,fun _ => r⟩
    exact ⟨fun _ => 0,fun g => False.elim (e g)⟩
  let w := fun z => Classical.choose (f z)
  have g (z) (a : Z z) : Vertex M (freq A) (w z) ∧ E z (w z) := Classical.choose_spec (f z) a
  have t := q.image (fun z => Walk (D A) (List.ofFn (w z))) (by
    intro z a i b e
    apply distinct z i (w z) (w i) (g z a).1 (g i b).1 (g z a).2 (g i b).2
    rw [← local_path l,e]
    exact .refl)
  refine ⟨_,t,?_⟩
  rintro _ ⟨z,a,rfl⟩
  have v := g z a
  have u := (part_iff l _).mpr v.1
  refine ⟨⟨_,u,fun _ => .rfl⟩,⟨w z,.refl⟩,?_⟩
  intro y s p
  exact out _ _ _ v.1 ((part_iff l _).mp (D.endpoints u p).1) v.2 s ((local_path l _ _).mp p)

theorem one_cap (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[]) :
    One 2 (cap L R 1) := by
  have := l.lower l0
  have := r.lower r0
  refine ⟨by decide,by decide,?_,rfl,by omega⟩
  intro i _
  unfold cap;split <;> first | omega | (split <;> omega)

theorem both_cap (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[]) :
    Both (cap L R 2) := ⟨l.lower l0,r.lower r0,rfl,rfl⟩

theorem solo_bound (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[])
    (eq : n+h=(profileOf L R 1).sum) :
    AtLeast (profileOf L R 1) n ((extra L-h)*(extra R-h)) := by
  have e : (profileOf L R 1).length=L.length+R.length+1 := by rw [length_profile];omega
  have o := one_cap l r l0 r0
  refine lower e _ (solo_count L R h) (Marked L R) (solo_lift l r e eq) ?_ ?_
  · intro z t x y f g a b w
    exact Option.some.inj ((label_iff o (collapsed l0 r0 e f) (collapsed l0 r0 e g)
      (a:=some z) (b:=some t) a b).mp (compress_path l0 r0 e w))
  intro z x y f g a s w
  have v := collapsed l0 r0 e g
  have bad := (label_iff o (collapsed l0 r0 e f) v (a:=some z) a
    (ordinary_label o v (compress_sorted s _ _))).mp (compress_path l0 r0 e w)
  contradiction

theorem duo_bound (l : Thick L) (r : Thick R) (l0 : L≠[]) (r0 : R≠[])
    (eq : n+h=(profileOf L R 2).sum) :
    AtLeast (profileOf L R 2) n
      ((extra L+1-h)*(extra R+1-h) - if h=0 then 1 else 0) := by
  have e : (profileOf L R 2).length=L.length+R.length+1+1 := by rw [length_profile];omega
  have o := both_cap l r l0 r0
  refine lower e _ (duo_count l r h) (Joined L R) (duo_lift l r l0 r0 e eq) ?_ ?_
  · rintro z t x y f g ⟨p,j,a,d,b⟩ ⟨q,i,c,u,v⟩ w
    have k := collapsed l0 r0 e g
    have path := (Local.joint_iff o (collapsed l0 r0 e f) k).mp (compress_path l0 r0 e w)
    obtain ⟨rfl,rfl⟩ := Local.pair_unique o k ((path p j).mp a) c
    exact Prod.ext (d.symm.trans u) (b.symm.trans v)
  rintro z x y f g ⟨p,j,a,_,_⟩ s w
  have path := (Local.joint_iff o (collapsed l0 r0 e f) (collapsed l0 r0 e g)).mp (compress_path l0 r0 e w)
  exact regular _ (compress_sorted s _ _) p j ((path p j).mp a)

end Rook.Runs

-- Separation
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A L R : Code} {M : Nat}

def InteriorTwo (A : Code) :=
  ∃ i, 0<i ∧ i+1<A.length ∧ freq A i=2

theorem interior_split (e : InteriorTwo A) :
    ∃ L R, L≠[] ∧ R≠[] ∧ A=profileOf L R 1 := by
  obtain ⟨i,g,h,t⟩ := e
  have b : i<A.length := by omega
  rw [freq,List.getElem?_eq_getElem b] at t
  have u : A[i]=2 := t
  refine ⟨A.take i,A.drop (i+1),List.length_pos_iff.mp (by simp;omega),
    List.length_pos_iff.mp (by simp;omega),?_⟩
  rw [profileOf,List.append_assoc]
  change A=A.take i++2::A.drop (i+1)
  rw [←u,← List.drop_eq_getElem_cons b,List.take_append_drop]

theorem Thick.cap (a : Thick A) (l : A.length=M+1) (i : Nat) (b : i≤M) : 2≤freq A i := by
  have h : i<A.length := by omega
  unfold freq;rw [List.getElem?_eq_getElem h]
  exact a _ (List.getElem_mem h)

theorem full_split (a : Thick A) (e : InteriorTwo A) :
    ∃ u v, Part A u ∧ Part A v ∧ u.length=A.sum ∧ v.length=A.sum ∧ ¬Walk (D A) u v := by
  obtain ⟨L,R,l0,r0,rfl⟩ := interior_split e
  have l : Thick L := by
    intro i h
    exact a i (by simp [profileOf,h])
  have r : Thick R := by
    intro i h
    exact a i (by simp [profileOf,h])
  have f := solo_bound l r l0 r0 (n:=(profileOf L R 1).sum) (h:=0) rfl
  obtain ⟨P,q,out⟩ := f
  have pl := List.length_pos_iff.mpr l0
  have pr := List.length_pos_iff.mpr r0
  have := l.sum
  have := r.sum
  obtain ⟨C,g⟩ := q.exists (Nat.mul_pos (by unfold extra;omega) (by unfold extra;omega))
  obtain ⟨c,⟨x,w⟩,o⟩ := out C g
  let B := profileOf L R 1
  have h : B.length=L.length+R.length+1 := by unfold B;rw [length_profile];omega
  have s : B.sum=total (freq B) (L.length+R.length+1) := by
    rw [←total_sum,recover h]
  obtain ⟨y,v,t⟩ := sorted_exists (fun i m => Nat.le_trans (by decide : 1≤2)
    (a.cap h i m)) (n:=B.sum) (by have := a.sum;unfold B at *;omega) (Nat.le_of_eq s)
  refine ⟨_,_,c.member w,(part_iff h y).mpr v,List.length_ofFn,List.length_ofFn,?_⟩
  intro p
  obtain ⟨u,_,j⟩ := c
  exact o y t ((j _).mpr (((j _).mp w).join p))

end Rook.Runs

-- Positions
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A B H u v t u' v' t' : Code} {L : List Code} {k i : Nat}

def Positions (A u v : Code) :=
  ∀ i, i+1<A.length → freq A i=1 → u.idxOf i=v.idxOf i

theorem at_left (h : Under k u) (l : k≤i) (v : Code) :
    (u++v).idxOf i = u.length+v.idxOf i := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have := h a (.head _)
    simp only [List.cons_append,List.idxOf_cons,beq_iff_eq,show a≠i by omega,
      ite_false,List.length_cons,ih (fun _ g => h _ (.tail _ g))]
    omega

theorem inside_shift (m : i∈v) (k : Nat) (t : Code) :
    (shift k v++t).idxOf (i+(k+1))=v.idxOf i := by
  induction v with
  | nil => contradiction
  | cons a v ih =>
    change ((a+(k+1))::(shift k v++t)).idxOf _=_
    by_cases e : a=i
    · simp [e]
    have r : i∈v := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    simp [List.idxOf_cons,e,ih r]

theorem pivot (d : Data A B u v t) : (glue A.length u v t).idxOf A.length=u.length := by
  rw [glue,at_left (restricted d.pre) (Nat.le_refl _)]
  simp

theorem later_pivot (d : Data A B u v t) (g : freq B i=1) :
    (glue A.length u v t).idxOf (i+(A.length+1))=u.length+(v.idxOf i+1) := by
  have m : i∈v := List.count_pos_iff.mp (by rw [d.high.1,g];decide)
  rw [glue,at_left (restricted d.pre) (by omega),List.idxOf_cons,inside_shift m]
  simp;omega

theorem cut_positions (a : Thick A) (b : B≠[]) (d : Data A B u v t) (f : Data A B u' v' t') :
    Positions (A++1::B) (glue A.length u v t) (glue A.length u' v' t') ↔
      u.length=u'.length ∧ Positions B v v' := by
  have len := List.length_pos_iff.mpr b
  have shiftfreq (i : Nat) : freq (A++1::B) (i+(A.length+1))=freq B i := by
    simp [freq,List.getElem?_append_right (by omega : A.length≤i+(A.length+1)),show i+(A.length+1)-A.length=i+1 by omega]
  constructor
  · intro h
    have g := h A.length (by simp;omega) (by simp [freq])
    rw [pivot d,pivot f] at g
    refine ⟨g,?_⟩
    intro i p q
    have w := h (i+(A.length+1)) (by simp;omega) (by rw [shiftfreq,q])
    rw [later_pivot d q,later_pivot f q] at w
    omega
  rintro ⟨g,h⟩ i p q
  rcases Nat.lt_trichotomy i A.length with r|r|r
  · have y := a _ (List.getElem_mem r)
    rw [freq,List.getElem?_append_left r,List.getElem?_eq_getElem r] at q
    simp only [Option.getD_some] at q
    omega
  · subst i;rw [pivot d,pivot f,g]
  let j := i-(A.length+1)
  have e : i=j+(A.length+1) := by unfold j;omega
  rw [e,shiftfreq] at q
  rw [e,later_pivot d q,later_pivot f q,g,h j (by simp at p;omega) q]

def Simple (A : Code) := ∀ u v, Part A u → Part A v → u.length=v.length → Walk (D A) u v
def Distinguish (A : Code) :=
  ∀ u v, Global A u → Global A v → (Walk (G A) u v ↔ Positions A u v)

theorem pos_iff (p : Plan B L H) : Distinguish B ↔ ∀ A∈L, Simple A := by
  induction p with
  | high h =>
    refine ⟨by simp,fun _ u v f g => ⟨?_,fun _ => upper_connected h f g⟩⟩
    intro _ i b e
    have := h.2.2 i b;omega
  | @cut B H L A a p ih =>
    obtain ⟨g,b⟩ := p.valid
    simp only [List.forall_mem_cons,←ih]
    constructor
    · intro h
      constructor
      · intro u u' l r e
        obtain ⟨v,s⟩ := (high_count B g).exists (high_pos g)
        obtain ⟨t,d⟩ := fill l s
        obtain ⟨t',f⟩ := fill r s
        have w := (cut_positions a b d f).mpr ⟨e,fun _ _ _ => rfl⟩
        exact ((split_iff d f b g).mp ((h _ _ (pack d) (pack f)).mpr w)).1
      intro v v' l r
      obtain ⟨u,z⟩ := part_exists a
      obtain ⟨t,d⟩ := fill z l
      obtain ⟨t',f⟩ := fill z r
      have w := h _ _ (pack d) (pack f)
      rw [split_iff d f b g,cut_positions a b d f] at w
      exact ⟨fun i => (w.mp ⟨.refl,i⟩).2,fun i => (w.mpr ⟨rfl,i⟩).2⟩
    rintro ⟨x,y⟩ w w' l r
    obtain ⟨u,v,t,d,rfl⟩ := unpack l
    obtain ⟨u',v',t',f,rfl⟩ := unpack r
    rw [split_iff d f b g,cut_positions a b d f,y _ _ d.high f.high]
    exact and_congr ⟨fun e => (D.endpoints d.part e).2,x _ _ d.part f.part⟩ Iff.rfl

end Rook.Runs

-- Criterion
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A B H u v : Code} {L : List Code} {n M : Nat}

def Doubled (A : Code) := ∀ i∈A, i=2
def Direct (A : Code) := A.length≤4 ∨ Doubled A

theorem Doubled.eq (h : Doubled A) (i : Nat) (b : i<A.length) : freq A i=2 := by
  rw [freq,List.getElem?_eq_getElem b];exact h _ (List.getElem_mem b)

theorem small_of_clear (d : Direct A) (e : ¬InteriorTwo A) : A.length≤4 := by
  rcases d with g|g
  · exact g
  by_cases l : A.length≤4
  · exact l
  exact False.elim (e ⟨1,by decide,by omega,g.eq 1 (by omega)⟩)

theorem simple_iff (a : Thick A) (d : Direct A) : Simple A ↔ ¬InteriorTwo A := by
  constructor
  · intro h g
    obtain ⟨u,v,p,q,l,r,b⟩ := full_split a g
    exact b (h u v p q (l.trans r.symm))
  intro e u v p q l
  by_cases z : A=[]
  · subst A
    rw [(empty_iff _).mp p,(empty_iff _).mp q]
    exact .refl
  have len := List.length_pos_iff.mpr z
  have f := small_of_clear d e
  let M := A.length-1
  have m : A.length=M+1 := by unfold M;omega
  generalize h0 : v.length=n at l
  obtain ⟨x,g⟩ := list_word l
  obtain ⟨y,h⟩ := list_word (u:=v) (n:=n) h0
  rw [← g] at p ⊢
  rw [← h] at q ⊢
  apply (local_path m _ _).mpr
  apply no_twos (a.cap m) (by omega) _ ((part_iff m x).mp p) ((part_iff m y).mp q)
  intro i b c
  have := a.cap m i (by omega)
  have : freq A i≠2 := fun t => e ⟨i,b,by omega,t⟩
  omega

theorem Plan.thick (p : Plan B L H) : ∀ A∈L, Thick A := by
  induction p with
  | high => simp
  | cut A a p ih => exact List.forall_mem_cons.mpr ⟨a,ih⟩

theorem positions_criterion (p : Plan B L H) (d : ∀ A∈L, Direct A) :
    Distinguish B ↔ ∀ A∈L, ¬InteriorTwo A := by
  rw [pos_iff p]
  exact ⟨fun f A i => (simple_iff (p.thick _ i) (d _ i)).mp (f A i),
    fun f A i => (simple_iff (p.thick _ i) (d _ i)).mpr (f A i)⟩

end Rook.Runs

-- Scan
namespace Rook.Runs
open Rook.Insert
variable {A u v w : Code} {a b q d : Nat}

theorem raw_switch (s : Switch u v) : Tiles.Raw u v := by
  induction s with
  | head e r =>
    obtain ⟨s,t,rfl,rfl⟩ := r.position
    exact .swap e s t
  | keep a _ ih => exact .keep a ih

theorem raw_iff :
    Tiles.Raw u v ↔ (Switch u v ∨ ∃ a b,a≠b ∧ Replace a b u v) := by
  constructor
  · intro h
    induction h with
    | change e t => exact .inr ⟨_,_,e,.head _⟩
    | swap e m t => exact .inl (.head e ((Replace.head _).right _))
    | keep c _ ih =>
      rcases ih with r|⟨_,_,e,g⟩
      · exact .inl (.keep c r)
      exact .inr ⟨_,_,e,.keep c g⟩
  rintro (r|⟨a,b,e,g⟩)
  · exact raw_switch r
  obtain ⟨s,t,rfl,rfl⟩ := g.position
  exact Tiles.raw_prefix _ (.change e _)

theorem steps_iff : Track false d q u ↔ Tiles.Steps q d u := by
  induction u generalizing q with
  | nil => simp [Track,Tiles.Steps]
  | cons a u ih => simp only [Track,Tiles.Steps,ih]

theorem doubled_iff (a : Doubled A) (u : Code) :
    Part A u ↔ Tiles.Double 0 A.length u := by
  constructor
  · intro h
    refine ⟨Nat.zero_le _,steps_iff.mp h.1,fun _ _ => Nat.zero_le _,?_⟩
    intro i
    by_cases e : i<A.length
    · rw [←a.eq i e];exact h.2 i
    rw [count_low (restricted h.1) (Nat.le_of_not_lt e)]
    decide
  intro g
  have h := steps_iff.mpr g.2.1
  refine ⟨h,?_⟩
  intro i
  by_cases e : i<A.length
  · rw [a.eq i e];exact g.2.2.2 i
  rw [count_low (restricted h) (Nat.le_of_not_lt e)]
  exact Nat.zero_le _

theorem doubled_test (a : Doubled A) (p : Part A u) (r : Part A v) :
    Walk (D A) u v ↔ Tiles.scan 0 u=Tiles.scan 0 v := by
  have e : D A=Tiles.Edit A.length := by
    funext x y
    exact propext (by simp only [D,Tiles.Edit,doubled_iff a,raw_iff])
  rw [e]
  exact Tiles.scan_iff ((doubled_iff a _).mp p) ((doubled_iff a _).mp r)

theorem scan_bound (q : Nat) (u : Code) : (Tiles.scan q u).length≤2*u.length := by
  induction u generalizing q with
  | nil => simp [Tiles.scan,Tiles.drops]
  | cons a u ih =>
    have h := ih (a+1)
    unfold Tiles.scan at *
    rw [Tiles.drops]
    split
    · rw [List.flatMap_cons,List.length_append,List.length_cons]
      have b : (Tiles.part (a,q)).length≤2 := by unfold Tiles.part;split <;> simp
      omega
    rw [List.length_cons];omega

end Rook.Runs

-- Marks
namespace Rook.Runs
open Rook.Insert Local Finite
variable {n M : Nat} {c : Nat → Nat} {x y : Word n} {p q i j : Fin n}

def spots (x : Word n) (a : Nat) :=
  (List.finRange n).filter (fun i => x i==a)

theorem spots_size (x : Word n) (a : Nat) : (spots x a).length=mult x a := by
  apply Size.unique _ (tally_size (fun i => x i=a))
  exact ⟨spots x a,⟨List.Pairwise.filter _ (List.nodup_finRange n),
    by simp [spots,List.mem_finRange]⟩,rfl⟩

def pairs (x : Word n) (b : Nat) :=
  (spots x 1).flatMap (fun p => (spots x b).map (Prod.mk p))

theorem pairs_size (x : Word n) (b : Nat) :
    (pairs x b).length=mult x 1*mult x b := by
  rw [←spots_size,←spots_size]
  unfold pairs
  generalize spots x 1=l
  induction l <;> simp_all [Nat.succ_mul,Nat.add_comm]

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

theorem in_options (x : Word n) (b : Nat) (f : Fin n → Fin n → Bool) (p q : Fin n) :
    (p,q) ∈ options x b f ↔ x p=1 ∧ x q=b ∧ f p q=true := by
  simp [options,pairs,spots,List.mem_finRange,and_assoc]

theorem in_single (M : Nat) (c : Nat → Nat) (x : Word n) (p q : Fin n) :
    (p,q) ∈ options x 1 (singleOK M c) ↔ Mark M c x p q := by
  rw [in_options]
  simp only [singleOK,decide_eq_true_eq,Mark,Fixed,Pair]
  grind

theorem in_joint (c : Nat → Nat) (x : Word n) (p j : Fin n) :
    (p,j) ∈ options x 2 (jointOK c x) ↔ Joint c x p j := by
  rw [in_options]
  constructor
  · rintro ⟨a,b,g⟩
    unfold jointOK at g
    split at g
    · rename_i h
      obtain ⟨u,v,l,m,r,t,w⟩ := of_decide_eq_true g
      exact ⟨⟨u,v⟩,⟨p.val+1,h⟩,⟨j.val-1,by omega⟩,l,rfl,by simp;omega,by simp;omega,r,a,t,w,b⟩
    contradiction
  rintro ⟨⟨u,v⟩,i,q,⟨l,d,g,e,r,a,t,w,b⟩⟩
  refine ⟨a,b,?_⟩
  unfold jointOK
  split
  · rename_i h
    simp only [decide_eq_true_eq,show (⟨p.val+1,h⟩ : Fin n)=i by apply Fin.ext;simp;omega,
      show (⟨j.val-1,by omega⟩ : Fin n)=q by apply Fin.ext;simp;omega]
    exact ⟨u,v,l,by omega,r,t,w⟩
  omega

def readPair (l : List (Fin n × Fin n)) : Option Index :=
  l.head?.map (fun z => (z.1.val,z.2.val))

theorem read_eq {l s : List (Fin n × Fin n)}
    (u : ∀ p q i j, (p,q)∈l → (i,j)∈l → p=i ∧ q=j)
    (v : ∀ p q i j, (p,q)∈s → (i,j)∈s → p=i ∧ q=j) :
    readPair l=readPair s ↔ ∀ p q, (p,q)∈l ↔ (p,q)∈s := by
  have r {a : List (Fin n × Fin n)}
      (g : ∀ p q i j, (p,q)∈a → (i,j)∈a → p=i ∧ q=j) (p q) :
      (p,q)∈a ↔ readPair a=some (p.val,q.val) := by
    cases a with
    | nil => simp [readPair]
    | cons z a =>
      obtain ⟨i,j⟩ := z
      simp only [readPair,List.head?_cons,Option.map_some,Option.some.injEq,Prod.mk.injEq]
      exact ⟨fun h => by obtain ⟨rfl,rfl⟩ := g _ _ i j h (.head _);exact ⟨rfl,rfl⟩,
        fun ⟨x,y⟩ => by rw [←Fin.ext x,←Fin.ext y];exact .head _⟩
  constructor
  · intro e p q;rw [r u,r v,e]
  intro e
  cases l with
  | nil =>
    cases s with
    | nil => rfl
    | cons z s => exact False.elim (List.not_mem_nil ((e z.1 z.2).mpr (.head _)))
  | cons z l =>
    exact ((r u _ _).mp (List.Mem.head l)).trans ((r v _ _).mp ((e z.1 z.2).mp (.head _))).symm

end Rook.Runs

-- ShortTest
namespace Rook.Runs
open Rook.Insert Local Finite
variable {n M : Nat} {c : Nat → Nat} {x y : Word n}

theorem single_unique (o : One M c) (v : Vertex M c x) :
    ∀ p q i j, (p,q)∈options x 1 (singleOK M c) →
      (i,j)∈options x 1 (singleOK M c) → p=i ∧ q=j := by
  intro p q i j h g
  obtain ⟨_,l,a,b⟩ := (in_single _ _ _ _ _).mp h
  obtain ⟨_,r,d,e⟩ := (in_single _ _ _ _ _).mp g
  have := only_two (two_ones o v) (by omega) a b d
  have := only_two (two_ones o v) (by omega) a b e
  omega

theorem joint_unique (o : Both c) (v : Vertex 3 c x) :
    ∀ p q i j, (p,q)∈options x 2 (jointOK c x) →
      (i,j)∈options x 2 (jointOK c x) → p=i ∧ q=j :=
  fun _ _ _ _ h g => Local.pair_unique o v ((in_joint _ _ _ _).mp h) ((in_joint _ _ _ _).mp g)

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

theorem dispatch (a : ∀ i, i≤M → 2≤c i) (b : M≤3) :
    ValidMode M c (mode M c) := by
  unfold mode
  split
  · rename_i h
    obtain ⟨rfl,g⟩ := h
    split
    · rename_i f
      exact ⟨rfl,a _ (by decide),a _ (by decide),f,g⟩
    refine ⟨by decide,by decide,?_,g,?_⟩
    · intro i l
      rw [mirror,ite_eq_left l]
      exact a _ (by omega)
    intro _
    change 3≤c 1
    have := a 1 (by decide)
    omega
  split
  · rename_i h
    refine ⟨h.1,b,a,h.2,?_⟩
    intro f
    have := a 2 (by omega)
    omega
  intro i p q
  have g := a i (by omega)
  have : i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl <;> omega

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

theorem four (m : Mode) (o : ValidMode M c m) (v : Vertex M c x) : tests M x m≤4 := by
  cases m with
  | ordinary => exact Nat.zero_le _
  | single => rw [tests,pairs_size];exact Nat.mul_le_mul (two_ones o v) (two_ones o v)
  | reverse =>
    rw [tests,pairs_size]
    exact Nat.mul_le_mul (two_ones o (reversed v)) (two_ones o (reversed v))
  | joint =>
    obtain ⟨rfl,h⟩ := o
    rw [tests,pairs_size]
    exact Nat.mul_le_mul (n1 h v) (n2 h v)

theorem short_test (a : ∀ i, i≤M → 2≤c i) (b : M≤3) (v : Vertex M c x)
    (w : Vertex M c y) (m : Mode) (o : ValidMode M c m) :
    Walk (Step M c) x y ↔ shortKey M c x m=shortKey M c y m := by
  cases m with
  | ordinary => exact ⟨fun _ => rfl,fun _ => no_twos a b o v w⟩
  | single =>
    rw [one_iff o v w,shortKey,shortKey,read_eq (single_unique o v) (single_unique o w)]
    simp only [in_single]
  | reverse =>
    rw [reflected_one v w o,shortKey,shortKey,
      read_eq (single_unique o (reversed v)) (single_unique o (reversed w))]
    simp only [in_single]
  | joint =>
    obtain ⟨rfl,h⟩ := o
    rw [Local.joint_iff h v w,shortKey,shortKey,read_eq (joint_unique h v) (joint_unique h w)]
    simp only [in_joint]

end Rook.Runs

-- Reader
namespace Rook.Runs
open Rook.Insert Local
variable {A B H u v t u' v' t' : Code} {n M : Nat} {L : List Code}

abbrev Label := Nat × (Option Index ⊕ Code)

def asWord (u : Code) : Word u.length :=
  let a := u.toArray
  fun i => a[i.val]'(Nat.lt_of_lt_of_eq i.isLt List.size_toArray.symm)

theorem asWord_eq (u : Code) : List.ofFn (asWord u)=u := by
  simp [asWord]

def label (A u : Code) : Label :=
  (u.length,if A.length≤4 then
    .inl (shortKey (A.length-1) (freq A) (asWord u) (mode (A.length-1) (freq A)))
    else .inr (Tiles.scan 0 u))

theorem label_word (A : Code) (x : Word n) :
    label A (List.ofFn x) =
    (n,if A.length≤4 then
      .inl (shortKey (A.length-1) (freq A) x (mode (A.length-1) (freq A)))
      else .inr (Tiles.scan 0 (List.ofFn x))) := by
  have h (u : Code) (e : u.length=n) (a : List.ofFn x=u) :
      label A u = (n,if A.length≤4 then
        .inl (shortKey (A.length-1) (freq A) x (mode (A.length-1) (freq A)))
        else .inr (Tiles.scan 0 u)) := by
    subst n
    have g : x=asWord u := list_inj (a.trans (asWord_eq u).symm)
    rw [g];rfl
  exact h _ List.length_ofFn rfl

theorem label_iff (a : Thick A) (d : Direct A) (p : Part A u) (r : Part A v) :
    Walk (D A) u v ↔ label A u=label A v := by
  by_cases g : A.length≤4
  · by_cases z : A=[]
    · subst A
      rw [(empty_iff _).mp p,(empty_iff _).mp r];exact ⟨fun _ => rfl,fun _ => .refl⟩
    have len := List.length_pos_iff.mpr z
    have l : A.length=A.length-1+1 := by omega
    by_cases f : u.length=v.length
    · generalize m : v.length=n at f
      obtain ⟨x,rfl⟩ := list_word f
      obtain ⟨y,rfl⟩ := list_word m
      simp only [label_word,g,ite_true,Prod.mk.injEq,Sum.inl.injEq,true_and,local_path l]
      exact short_test (a.cap l) (by omega) ((part_iff l x).mp p)
        ((part_iff l y).mp r) _ (dispatch (a.cap l) (by omega))
    exact ⟨fun w => False.elim (f (D.endpoints p w).2),
      fun h => False.elim (f (congrArg Prod.fst h))⟩
  have h := doubled_test (d.resolve_left g) p r
  simp only [label,g,ite_false,Prod.mk.injEq,Sum.inr.injEq]
  exact ⟨fun w => ⟨(D.endpoints p w).2,h.mp w⟩,fun q => h.mpr q.2⟩

def read (base d : Nat) (w : Code) : Code × Code :=
  let low := fun i => decide (i<base+d)
  ((w.takeWhile low).map (fun i => i-base),(w.dropWhile low).tail)

theorem read_low (h : Under n u) (base : Nat) (v : Code) :
    read base n (add base u++(base+n)::v)=(u,v) := by
  induction u with
  | nil => simp [read,add]
  | cons i u ih =>
    have l := h i (.head _)
    have e := ih (fun _ b => h _ (.tail _ b))
    change read base n ((base+i)::(add base u++(base+n)::v))=_
    unfold read at *
    simp only [List.takeWhile_cons,List.dropWhile_cons,Nat.add_lt_add_iff_left,l,decide_true,
      ite_true,List.map_cons,Nat.add_sub_cancel_left]
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    exact Prod.ext (congrArg (List.cons i) h1) h2

theorem read_data (d : Data A B u v t) (base : Nat) (w : Code) :
    read base A.length (add base (glue A.length u v t)++w)=
      (u,add (base+A.length+1) v++(add base t++w)) := by
  have h : add base (shift A.length v)=add (base+A.length+1) v := by
    simp only [add,shift,List.map_map]
    apply List.map_congr_left;intro a _;simp;omega
  have e := read_low (restricted d.pre) base (add (base+A.length+1) v++(add base t++w))
  rw [←h] at e ⊢
  simpa only [add,glue,List.map_append,List.map_cons,List.append_assoc,List.cons_append] using e

def labels : List Code → Nat → Code → List Label
  | [],_,_ => []
  | A::L,b,w =>
    let z := read b A.length w
    label A z.1 :: labels L (b+A.length+1) z.2

theorem direct_iff (p : Plan B L H) (m : ∀ A∈L, Direct A)
    (f : Global B u) (g : Global B v) (b : Nat) (t t' : Code) :
    Walk (G B) u v ↔ labels L b (add b u++t)=labels L b (add b v++t') := by
  induction p generalizing u v b t t' with
  | high h => exact ⟨fun _ => rfl,fun _ => upper_connected h f g⟩
  | cut A a p ih =>
    obtain ⟨x,y,z,d,rfl⟩ := unpack f
    obtain ⟨x',y',z',e,rfl⟩ := unpack g
    rw [split_iff d e p.valid.2 p.valid.1,labels,labels,read_data d,read_data e,List.cons.injEq]
    exact and_congr (label_iff a (m A (.head _)) d.part e.part)
      (ih (fun i h => m i (.tail _ h)) d.high e.high _ _ _)

theorem direct (p : Plan B L H) (m : ∀ A∈L, Direct A)
    (f : Global B u) (g : Global B v) :
    Walk (G B) u v ↔ labels L 0 u=labels L 0 v := by
  simpa [add] using direct_iff p m f g 0 [] []

end Rook.Runs

-- Linear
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

theorem parse_cut (a : Thick A) (b : B≠[]) (e : parse B=(L,H)) :
    parse (A++1::B)=(A::L,H) := by
  induction A with
  | nil => simp [parse,b,e]
  | cons m A ih =>
    have := a m (.head _)
    rw [List.cons_append,parse,ih (fun _ i => a _ (.tail _ i))]
    simp [show m≠1 by omega]

theorem parse_high (h : Upper H) : parse H=([],H) := by
  induction H with
  | nil => exact False.elim (h.2.1 rfl)
  | cons a H ih =>
    by_cases b : H=[]
    · subst H;rw [parse];simp
    have := List.length_pos_iff.mpr b
    have q : 2≤a := h.2.2 0 (by simp;omega)
    have z : Upper H := ⟨fun _ i => h.1 _ (.tail _ i),b,
      fun i l => h.2.2 (i+1) (by simp;omega)⟩
    rw [parse,ih z];simp [b,show a≠1 by omega]

theorem parse_eq (p : Plan B L H) : parse B=(L,H) := by
  induction p with
  | high h => exact parse_high h
  | cut A a p ih => exact parse_cut a p.valid.2 ih

def classify (B u : Code) := labels (parse B).1 0 u

theorem classify_iff (p : Plan B L H) (m : ∀ A∈L, Direct A)
    {v : Code} (f : Global B u) (g : Global B v) :
    Walk (G B) u v ↔ classify B u=classify B v := by
  simpa only [classify,parse_eq p] using direct p m f g

/-- Unit events are visits to a word or profile entry, emitted symbols,
pair tests and constant work at each cut. Array accesses have unit cost. -/
def localCost (A u : Code) :=
  2*A.length+4*u.length+4+
    if A.length≤4 then 3*u.length+tests (A.length-1) (asWord u) (mode (A.length-1) (freq A))
    else u.length+(Tiles.scan 0 u).length

theorem local_linear (a : Thick A) (p : Part A u) :
    localCost A u≤2*A.length+7*u.length+8 := by
  rw [localCost]
  split
  · rename_i h
    by_cases z : A=[]
    · subst A
      rw [(empty_iff _).mp p];decide
    have := List.length_pos_iff.mpr z
    have l : A.length=A.length-1+1 := by omega
    have v := (part_iff l (asWord u)).mp (by rwa [asWord_eq])
    have := four _ (dispatch (a.cap l) (by omega)) v
    omega
  have := scan_bound 0 u
  omega

def runCost : List Code → Nat → Code → Nat
  | [],_,_ => 0
  | A::L,b,w =>
    let z := read b A.length w
    localCost A z.1+runCost L (b+A.length+1) z.2

theorem run_linear (p : Plan B L H) (f : Global B u) (b : Nat) (t : Code) :
    runCost L b (add b u++t)≤2*B.length+8*u.length := by
  induction p generalizing u b t with
  | high => exact Nat.zero_le _
  | cut A a p ih =>
    obtain ⟨x,y,z,d,rfl⟩ := unpack f
    rw [runCost,read_data d]
    have q := ih d.high (b+A.length+1) (add b z++t)
    have r := local_linear a d.part
    simp only [glue,shift,List.length_append,List.length_cons,List.length_map]
    omega

theorem positive_length (p : Positive B) : B.length≤B.sum := by
  induction B with
  | nil => simp
  | cons i B ih =>
    have := p i (.head _)
    have := ih (fun _ m => p _ (.tail _ m))
    simp;omega

/-- Allocate and fill counters, read out the nonzero profile and parse it,
then extract the component label. -/
def scanCost (B u : Code) := 2*u.length+2*B.length+runCost (parse B).1 0 u

theorem linear (p : Plan B L H) (f : Global B u) : scanCost B u≤14*u.length := by
  have h := run_linear p f 0 []
  simp [add] at h
  have := positive_length p.valid.1
  have := content_length f.1
  simp only [scanCost,parse_eq p]
  omega

end Rook.Runs
