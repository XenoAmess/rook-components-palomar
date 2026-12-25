module

public import Foundation

@[expose] public section

-- Weight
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

theorem residual_emit (q : Nat) (u : Code) :
    residual q (width u) (emit q u) = stock u := by
  induction u generalizing q with
  | nil => simp [width,residual,stock]
  | cons r u ih =>
    cases r with
    | zero =>
      have ne : q ∉ emit (q+1) u := fun e => by have := lo_emit _ _ _ e;omega
      simp only [residual,width,show max 0 1 = 1 by rfl,Nat.add_comm 1 (width u),
        List.range'_succ,List.map_cons,emit,List.count_cons_self,
        List.count_eq_zero_of_not_mem ne,stock]
      rw [←ih (q+1)]
      congr 1
      apply List.map_congr_left
      intro i h
      have := (mem_ramp.mp h).1
      simp [show q≠i by omega]
    | succ a =>
      simp only [residual,width,Nat.max_eq_left (show 1≤a+1 by omega),emit,stock]
      have e : List.range' q (a+1+width u) =
          List.range' q (a+1) ++ List.range' (q+(a+1)) (width u) := by
        simp
      rw [e,List.map_append,←ih (q+(a+1))]
      congr 1
      · conv => rhs; rw [← List.length_range' (s:=q) (step:=1) (n:=a+1),← List.map_const']
        apply List.map_congr_left
        intro i h
        simp only [List.count_append,count_ramp,mem_ramp.mp h,and_self,ite_true]
        omega
      apply List.map_congr_left
      intro i h
      have := (mem_ramp.mp h).1
      simp only [List.count_append,count_ramp,show ¬ (q≤i ∧ i<q+(a+1)) by omega,ite_false,Nat.zero_add]

def gap : Nat → Nat
  | 0 => 1
  | n+1 => 2^n

def coeff : Nat → Nat → Nat
  | 0,h => gap h
  | j+1,h => ((List.range (h+1)).map fun i => gap i * coeff j (h-i)).sum

theorem gap_eq (n : Nat) : gap 0 = 1 ∧ gap 1 = 1 ∧ gap (n+2) = 2*gap (n+1) := by
  simp [gap,Nat.pow_succ,Nat.mul_comm]

theorem free (h : Nat) (t : Code) :
    tailWeight 1 (List.replicate h 1 ++ t) = 2^h * tailWeight 1 t := by
  induction h with
  | zero => simp
  | succ h ih =>
    simp only [List.replicate_succ,List.cons_append,tailWeight,ih,Nat.pow_succ]
    rw [show choose (1+1) 1 = 2 by rfl]
    ac_rfl

theorem reset (b a : Nat) (t : Code) :
    tailWeight b (List.replicate (a+1) 0 ++ t) = tailWeight 0 t := by
  induction a generalizing b with
  | zero =>
    have : choose b 0 = 1 := by cases b <;> rfl
    simp [tailWeight,this]
  | succ a ih =>
    have : choose b 0 = 1 := by cases b <;> rfl
    rw [List.replicate_succ,List.cons_append,tailWeight,Nat.add_zero,this,Nat.one_mul,ih]

theorem stock_zeroes (h : Nat) (t : Code) :
    stock (List.replicate h 0 ++ t) = List.replicate h 1 ++ stock t := by
  induction h <;> simp_all [List.replicate_succ,stock]

theorem factor (i a : Nat) (t : Code) :
    wt (List.replicate i 0 ++ (a+1)::t) = gap i * wt t := by
  unfold wt
  rw [stock_zeroes,stock]
  cases i with
  | zero => simp [gap, reset]
  | succ i =>
    rw [List.replicate_succ,List.cons_append,tailWeight,free,reset]
    rw [show choose (0+1) 1 = 1 by rfl,Nat.one_mul];rfl

theorem terminal (i : Nat) : wt (List.replicate i 0) = gap i := by
  unfold wt
  have z := stock_zeroes i []
  simp [stock] at z
  rw [z]
  cases i with
  | zero => rfl
  | succ i =>
    rw [List.replicate_succ,tailWeight]
    have e := free i []
    simp only [List.append_nil,tailWeight,Nat.mul_one] at e
    rw [e]
    rw [show choose (0+1) 1 = 1 by rfl,Nat.one_mul];rfl

def core : Code → Code
  | [] => []
  | 0::u => core u
  | (a+1)::u => (a+1)::core u

def lead : Code → Nat
  | [] => 0
  | 0::u => lead u + 1
  | (_+1)::_ => 0

theorem strip (u : Code) :
    0 ∉ core u ∧ sig (core u) = sig u := by
  induction u with
  | nil => simp [core]
  | cons a u ih =>
    cases a with
    | zero => simpa [core] using ih
    | succ a => exact ⟨by simp [core,ih.1],keep_sig _ ih.2⟩

theorem split_head (a i : Nat) (s u : Code) :
    core u = (a+1)::s ∧ lead u = i ↔
      ∃ v, core v = s ∧ List.replicate i 0 ++ (a+1)::v = u := by
  induction i generalizing u with
  | zero =>
    cases u with
    | nil => simp [core]
    | cons b u =>
      cases b <;> simp [core,lead,eq_comm]
      exact and_comm
  | succ i ih =>
    cases u with
    | nil => simp [core,List.replicate_succ]
    | cons b u =>
      cases b with
      | zero => simp [core,lead,List.replicate_succ,ih]
      | succ b => simp [lead,List.replicate_succ]

theorem empty (u : Code) : core u = [] → u = List.replicate (holes u) 0 := by
  induction u with
  | nil => simp [holes]
  | cons a u ih =>
    cases a with
    | zero =>
      intro e
      have h : holes (0::u) = holes u+1 := by simp [holes]
      rw [h,List.replicate_succ]
      exact congrArg _ (ih e)
    | succ a => simp [core]

theorem front (i a : Nat) (u : Code) :
    holes (List.replicate i 0 ++ (a+1)::u) = i + holes u := by
  simp [holes,List.count_append]

theorem gaps (s : Code) (ns : 0 ∉ s) (h : Nat) :
    Total (fun u => holes u = h ∧ core u = s) wt (coeff s.length h) := by
  induction s generalizing h with
  | nil =>
    refine ⟨[List.replicate h 0],⟨by simp,?_⟩,by simp [terminal,coeff]⟩
    intro u
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨by simp [holes],?_⟩
      clear ns
      induction h <;> simp_all [List.replicate_succ,core]
    rintro ⟨rfl,e⟩
    exact empty u e
  | cons r s ih =>
    cases r with
    | zero => simp at ns
    | succ a =>
      have nd : 0 ∉ s := fun h => ns (.tail _ h)
      let P := fun u => holes u = h ∧ core u = (a+1)::s
      let w := fun i => gap i * coeff s.length (h-i)
      have row : ∀ i ∈ List.range (h+1), Total (fun u => P u ∧ lead u=i) wt (w i) := by
        intro i hi
        have le := List.mem_range.mp hi
        apply ((ih nd (h-i)).image (h:=wt) (fun v => List.replicate i 0 ++ (a+1)::v)
          (gap i) (by simp) (fun v _ => factor i a v)).congr
        intro u
        constructor
        · rintro ⟨v,⟨hh,cc⟩,rfl⟩
          have e := (split_head a i s _).mpr ⟨v,cc,rfl⟩
          exact ⟨⟨by rw [front];omega,e.1⟩,e.2⟩
        rintro ⟨⟨hh,cc⟩,l⟩
        obtain ⟨v,cv,rfl⟩ := (split_head a i s _).mp ⟨cc,l⟩
        rw [front] at hh
        exact ⟨v,⟨by omega,cv⟩,rfl⟩
      rw [List.length_cons,coeff]
      apply (partition P wt lead w _ List.nodup_range row).congr
      intro u
      refine ⟨fun e => e.1,fun e => ⟨e,?_⟩⟩
      obtain ⟨v,_,eq⟩ := (split_head a (lead u) s u).mp ⟨e.2,rfl⟩
      have b := congrArg holes eq
      rw [front,e.1] at b
      exact List.mem_range.mpr (by omega)

end Rook.Tiles

-- Coeff
namespace Rook.Tiles
open Finite

/-- A tiling with all holes removed. A two consumes exactly two successive
    ones and all other parts consume one letter. -/
def Merge (s t : Code) := 0 ∉ t ∧ sig t = s

theorem merge_head (s t : Code) (a : Nat) :
    Merge s (a::t) ↔
    (a=2 ∧ ∃ r, s=1::1::r ∧ Merge r t) ∨
    (a≠0 ∧ a≠2 ∧ ∃ r, s=a::r ∧ Merge r t) := by
  match a with
  | 0 | 1 | 2 | _+3 =>
    simp [Merge,sig,eq_comm] <;> exact and_comm

theorem merge_len {s t : Code} (m : Merge s t) : t.length ≤ s.length := by
  obtain ⟨n,rfl⟩ := m
  induction t with
  | nil => simp
  | cons a t ih =>
    have := ih (fun h => n (.tail _ h))
    match a with
    | 0 => simp at n
    | 1 | 2 | _+3 => simp [sig];omega

def candidates : Nat → Nat → List Code
  | 0,_ => [[]]
  | n+1,b => []::(List.range b).flatMap (fun a => (candidates n b).map (List.cons a))

theorem candidates_mem {u : Code} {b n : Nat}
    (l : u.length ≤ n) (v : ∀ a ∈ u, a<b) : u ∈ candidates n b := by
  induction n generalizing u with
  | zero => simp at l; simp [l,candidates]
  | succ n ih =>
    cases u with
    | nil => exact .head _
    | cons a u =>
      simp at l
      exact .tail _ (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (v a (.head _)),
        List.mem_map.mpr ⟨u,ih l (fun x h => v x (.tail _ h)),rfl⟩⟩)

theorem merges (s : Code) : ∃ l, Lists (Merge s) l := by
  obtain ⟨l,nd,h⟩ := sublist (Merge s) (candidates s.length (s.sum+1))
  refine ⟨l,nd,fun t => (h t).trans ⟨fun e => e.2,fun m => ⟨?_,m⟩⟩⟩
  apply candidates_mem (merge_len m)
  intro a ha
  have e : width t = s.sum := by rw [mass,m.2,holes,List.count_eq_zero_of_not_mem m.1,Nat.add_zero]
  rw [←e]
  clear e m
  induction t with
  | nil => contradiction
  | cons r t ih =>
    rw [width]
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    have := ih ha
    omega

def Refines (s : Code) (p : Nat → Nat) :=
  ∀ j, Size (fun t => Merge s t ∧ t.length=j) (p j)

theorem refinements (s : Code) : ∃ p, Refines s p := by
  classical
  obtain ⟨l,_,h⟩ := merges s
  have f : ∀ j, ∃ n, Size (fun t => Merge s t ∧ t.length=j) n := by
    intro j
    obtain ⟨t,m⟩ := sublist (fun u => u.length=j) l
    exact ⟨t.length,t,by simpa only [h] using m,rfl⟩
  exact ⟨fun j => Classical.choose (f j),fun j => Classical.choose_spec (f j)⟩

def formula (s : Code) (h : Nat) (p : Nat → Nat) :=
  ((List.range (s.length+1)).map fun j => p j * coeff j h).sum

theorem regroup (s : Code) (h : Nat) {p : Nat → Nat} (hp : Refines s p) :
    Total (Merge s) (fun t => coeff t.length h) (formula s h p) := by
  have row : ∀ j ∈ List.range (s.length+1),
      Total (fun t => Merge s t ∧ t.length=j) (fun t => coeff t.length h) (p j * coeff j h) := by
    intro j _
    have t := constant (hp j) (coeff j h)
    obtain ⟨l,hl,e⟩ := t
    refine ⟨l,hl,?_⟩
    rw [←e]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    exact congrArg (fun i => coeff i h) ((hl.2 a).mp ha).2
  apply (partition (Merge s) (fun t => coeff t.length h) List.length
    (fun j => p j * coeff j h) _ List.nodup_range row).congr
  intro t
  exact ⟨fun h => h.1,fun m => ⟨m,List.mem_range.mpr (Nat.lt_succ_of_le (merge_len m))⟩⟩

theorem weighted (s : Code) (h : Nat) {p : Nat → Nat} (hp : Refines s p) :
    Total (fun u => holes u = h ∧ sig u = s) wt (formula s h p) := by
  obtain ⟨l,⟨nd,mem⟩,sum⟩ := regroup s h hp
  rw [←sum]
  apply (partition (fun u => holes u = h) wt core (fun t => coeff t.length h)
    l nd (fun t ht => gaps t ((mem _).mp ht).1 h)).congr
  intro u
  simp only [mem,Merge,(strip u).1,(strip u).2,not_false_eq_true,true_and]

def localWeight (d : Nat) (u : Code) := tailWeight 0 (residual 0 d u)

theorem orders {s : Code} {d : Nat} (hs : Signature d s)
    {p : Nat → Nat} (hp : Refines s p) :
    Total (fun u => Double 0 d u ∧ scan 0 u=s) (localWeight d) (formula s (d-s.sum) p) := by
  have width_eq : ∀ u, holes u=d-s.sum ∧ sig u=s → width u=d := by
    rintro u ⟨h,e⟩
    have := hs.2
    rw [mass,e,h]
    omega
  have a := weighted s (d-s.sum) hp
  have b := a.image (h:=localWeight d) (emit 0) 1 (by
    intro u hu v hv eq
    exact drops_unique ((width_eq u hu).trans (width_eq v hv).symm)
      (congrArg (drops 0) eq)) (by
    intro u hu
    rw [localWeight,←width_eq u hu,residual_emit,Nat.one_mul]
    rfl)
  rw [Nat.one_mul] at b
  apply b.congr
  intro u
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨build (width_eq _ h),(scan_emit _ _).trans h.2⟩
  rintro ⟨g,e⟩
  obtain ⟨t,rfl,w⟩ := decompose g
  rw [scan_emit] at e
  rw [mass,e] at w
  exact ⟨t,⟨by omega,e⟩,rfl⟩

theorem component_order {d : Nat} {u : Code} (h : Double 0 d u)
    {p : Nat → Nat} (hp : Refines (scan 0 u) p) :
    Total (fun v => Double 0 d v ∧ Walk (Edit d) u v) (localWeight d)
      (formula (scan 0 u) (d-(scan 0 u).sum) p) := by
  apply (orders ((possible _ d).mpr ⟨u,h,rfl⟩) hp).congr
  intro v
  exact ⟨fun a => ⟨a.1,(scan_iff h a.1).mpr a.2.symm⟩,
    fun a => ⟨a.1,((scan_iff h a.1).mp a.2).symm⟩⟩

end Rook.Tiles

-- Census
namespace Rook.Census
open Tiles Examples Finite



abbrev Cap := Nat → Nat
def Fit (c : Cap) (u : Code) := ∀ i, u.count i ≤ c i

def take (c : Cap) (a : Nat) : Cap := fun i => if i=a then c i-1 else c i

def enumerate : Nat → Nat → Cap → List Code
  | 0,_,_ => [[]]
  | n+1,q,c => (List.range (q+1)).flatMap fun a =>
    if c a = 0 then [] else (enumerate n (a+1) (take c a)).map (List.cons a)

theorem fit_cons (c : Cap) (a : Nat) (u : Code) :
    Fit c (a::u) ↔ c a ≠ 0 ∧ Fit (take c a) u := by
  constructor
  · intro h
    have e := h a
    simp at e
    refine ⟨by omega,?_⟩
    intro i
    have := h i
    simp only [List.count_cons,beq_iff_eq,take] at *
    split <;> split at this <;> omega
  rintro ⟨ne,h⟩ i
  have := h i
  simp only [List.count_cons,beq_iff_eq,take] at *
  by_cases eq : i=a
  · subst i; simp only [ite_true] at this ⊢;omega
  simp only [eq,Ne.symm eq,ite_false,Nat.add_zero] at this ⊢
  exact this

theorem enumeration (n q : Nat) (c : Cap) (u : Code) :
    u ∈ enumerate n q c ↔ u.length=n ∧ Bounds q u ∧ Fit c u := by
  induction n generalizing q c u with
  | zero => cases u <;> simp [enumerate,Bounds,Fit]
  | succ n ih =>
    rw [enumerate,List.mem_flatMap]
    constructor
    · rintro ⟨a,h,m⟩
      have l := List.mem_range.mp h
      split at m
      · contradiction
      rename_i ne
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
      obtain ⟨r,b,t⟩ := (ih _ _ _).mp hv
      exact ⟨by simp [r],⟨by omega,b⟩,(fit_cons _ _ _).mpr ⟨ne,t⟩⟩
    rintro ⟨e,b,t⟩
    cases u with
    | nil => contradiction
    | cons a u =>
      obtain ⟨ne,h⟩ := (fit_cons _ _ _).mp t
      refine ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le b.1),?_⟩
      simp only [ne,ite_false]
      exact List.mem_map.mpr ⟨u,(ih _ _ _).mpr ⟨Nat.succ.inj e,b.2,h⟩,rfl⟩

theorem to_bounds {n : Nat} (x : Word n) (hx : Legal x) :
    Bounds 0 (List.ofFn x) := by
  suffices ∀ m q (y : Word m), (∀ i, i.val=0 → y i ≤ q) →
      (∀ i j, j.val=i.val+1 → y j ≤ y i+1) → Bounds q (List.ofFn y) from
    this n 0 x (fun i e => Nat.le_of_eq (hx.1 i e)) hx.2
  intro m
  induction m with
  | zero => simp [Bounds]
  | succ m ih =>
    intro q y z r
    rw [List.ofFn_succ]
    exact ⟨z 0 rfl,ih _ _ (fun i e => r 0 i.succ (by simp [e]))
      (fun i j e => r i.succ j.succ (by simp [e]))⟩

def profile : Code := [0,0,1,1,2,2,3,4]

def rows := [v01234012::rest4,v00123412::rest2,v00112342::rest1,
  v00112234::rest0,v01201234::rest3]

def words := rows.flatten.map List.ofFn

def label (x : Word 8) := scan 0 ((List.ofFn x).takeWhile (· < 3))

def signatures : List Code := [[],[1],[1,1],[1,1,1],[3]]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem full : ∀ u ∈ enumerate 8 0 (fun a => profile.count a), u ∈ words := by
  decide +kernel

theorem rows_ok :
    words.Nodup ∧ words.length=18 ∧
    rows.map List.length = [4,5,5,3,1] ∧
    (rows.zip signatures).all (fun z => z.1.all (fun x => label x == z.2)) = true ∧
    (∀ u ∈ words, u.Perm profile) := by
  decide +kernel

theorem covers (x : Word 8) (h : Legal x) (p : (List.ofFn x).Perm profile) :
    x ∈ rows.flatten := by
  have e := (enumeration 8 0 (fun a => profile.count a) (List.ofFn x)).mpr
    ⟨List.length_ofFn,h |> to_bounds x,fun i => Nat.le_of_eq (p.count_eq i)⟩
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp (full _ e)
  have same : y=x := by
    funext i
    have v := congrArg (fun t : Code => t[i.val]?) eq
    rw [List.getElem?_eq_getElem (by simp),List.getElem?_eq_getElem (by simp),
      List.getElem_ofFn,List.getElem_ofFn] at v
    exact Option.some.inj v
  exact same ▸ hy

theorem census :
    words.Nodup ∧ words.length=18 ∧
    rows.map List.length = [4,5,5,3,1] ∧
    (rows.zip signatures).all (fun z => z.1.all (fun x => label x == z.2)) = true ∧
    ∀ x : Word 8, Legal x ∧ (List.ofFn x).Perm profile ↔ x ∈ rows.flatten := by
  refine ⟨rows_ok.1,rows_ok.2.1,rows_ok.2.2.1,rows_ok.2.2.2.1,?_⟩
  intro x
  refine ⟨fun h => covers x h.1 h.2,fun h => ⟨?_,rows_ok.2.2.2.2 _ (List.mem_map.mpr ⟨x,h,rfl⟩)⟩⟩
  have law : ∀ y ∈ rows.flatten, Legal y := by decide +kernel
  exact law _ h

end Rook.Census

-- Mixed
namespace Rook.Census
open Tiles

def second (a b : Nat) : Code → Code → Bool
  | x::u,y::v => if x=y then second a b u v else x==b && y==a && u==v
  | _,_ => false

def linked : Code → Code → Bool
  | x::u,y::v => if x=y then linked u v else u==v || second x y u v
  | _,_ => false

variable {a b n : Nat} {u v : Code} {c : Code}

theorem second_iff : second a b u v = true ∧ a ≠ b ↔
    a ≠ b ∧ ∃ m t, u=m++b::t ∧ v=m++a::t := by
  constructor
  · induction u generalizing v with
    | nil => simp [second]
    | cons x u ih =>
      cases v with
      | nil => simp [second]
      | cons y v =>
        simp only [second]
        split
        · rintro ⟨h,ne⟩
          obtain ⟨_,m,t,rfl,rfl⟩ := ih ⟨h,ne⟩
          subst y
          exact ⟨ne,x::m,t,rfl,rfl⟩
        simp only [Bool.and_eq_true,beq_iff_eq]
        rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,ne⟩
        exact ⟨ne,[],_,rfl,rfl⟩
  rintro ⟨ne,m,t,rfl,rfl⟩
  refine ⟨?_,ne⟩
  induction m with
  | nil => simp [second,Ne.symm ne]
  | cons x m ih => simp [second,ih]

theorem linked_iff : linked u v = true ↔ Raw u v := by
  constructor
  · induction u generalizing v with
    | nil => simp [linked]
    | cons x u ih =>
      cases v with
      | nil => simp [linked]
      | cons y v =>
        rw [linked]
        split
        · subst y;exact fun h => .keep x (ih h)
        rename_i ne
        simp only [Bool.or_eq_true,beq_iff_eq]
        rintro (rfl|e)
        · exact .change ne _
        obtain ⟨_,m,t,rfl,rfl⟩ := second_iff.mp ⟨e,ne⟩
        exact .swap ne m t
  intro r
  induction r with
  | change ne t => simp [linked,ne]
  | @swap x y ne m t =>
    have s := (second_iff.mpr ⟨ne,m,t,rfl,rfl⟩).1
    simp [linked,ne,s]
  | keep a _ ih => simp [linked,ih]

def capacity (c : Code) (i : Nat) := c[i]?.getD 0

def Slice (n : Nat) (c u : Code) := u.length=n ∧ Bounds 0 u ∧
  Fit (capacity c) u ∧ u.getLast? = some 3

def Local (n : Nat) (c u v : Code) := Slice n c u ∧ Slice n c v ∧ Raw u v

def pool (n : Nat) (c : Code) :=
  (enumerate n 0 (capacity c)).filter (fun u => u.getLast? == some 3)

theorem pool_iff : u ∈ pool n c ↔ Slice n c u := by
  simp [Slice,pool,enumeration,and_assoc]

def chain : List Code → Bool
  | [] => false
  | [_] => true
  | a::b::t => (b::t).any (linked a) && chain (b::t)

def Closed (n : Nat) (c : Code) (l : List Code) :=
  l ≠ [] ∧ l.Nodup ∧ ∀ x ∈ l, Slice n c x ∧ ∀ y, Walk (Local n c) x y ↔ y ∈ l

def test (n : Nat) (c : Code) (l : List Code) : Bool :=
  chain l && decide l.Nodup && l.all (fun x => (pool n c).contains x &&
    (pool n c).all (fun y => l.contains y || !linked x y))

theorem reverse {x y : Code} (h : Walk (Local n c) x y) : Walk (Local n c) y x := by
  induction h with
  | refl => exact .refl
  | next _ e ih => exact (Walk.next .refl ⟨e.2.1,e.1,raw_rev e.2.2⟩).join ih

theorem spanning (l : List Code) (h : chain l = true) (g : ∀ x ∈ l, Slice n c x) :
    ∀ x ∈ l, ∀ y ∈ l, Walk (Local n c) x y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      intro x hx y hy
      simp at hx hy
      subst_vars
      exact .refl
    | cons b t =>
      simp only [chain,Bool.and_eq_true,List.any_eq_true] at h
      obtain ⟨⟨z,hz,e⟩,k⟩ := h
      have sub := ih k (fun v hv => g v (.tail _ hv))
      have step : Local n c a z := ⟨g _ (.head _),g _ (.tail _ hz),linked_iff.mp e⟩
      have to_z : ∀ x ∈ a::b::t, Walk (Local n c) x z := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact .next .refl step
        exact sub x hx z hz
      exact fun x hx y hy => (to_z x hx).join (reverse (to_z y hy))

theorem sound {l : List Code} (h : test n c l = true) : Closed n c l := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,Bool.or_eq_true,pool_iff] at h
  obtain ⟨⟨k,nd⟩,g⟩ := h
  refine ⟨fun e => by simp [e,chain] at k,nd,?_⟩
  intro x hx
  refine ⟨(g x hx).1,fun y => ⟨?_,spanning l k (fun a ha => (g a ha).1) x hx y⟩⟩
  intro w
  induction w with
  | refl => exact hx
  | @next a b _ e ih =>
    rcases (g a ih).2 b e.2.1 with hb|bad
    · exact hb
    simp [linked_iff.mpr e.2.2] at bad

def groupWeight (c : Code) (l : List Code) :=
  (l.map (fun u => tailWeight 0 (c.zipWith (· - ·) ((List.range c.length).map (fun i => u.count i))))).sum

def groups (n : Nat) (c : Code) (ls : List (List Code)) :=
  (∀ l ∈ ls, Closed n c l) ∧ ls.flatten.Nodup ∧ ∀ u, Slice n c u ↔ u ∈ ls.flatten

theorem complete {ls : List (List Code)}
    (h : ls.all (test n c) = true) (nd : ls.flatten.Nodup)
    (e : ∀ u ∈ pool n c, u ∈ ls.flatten) : groups n c ls := by
  have sub := fun l hl => sound ((List.all_eq_true.mp h) l hl)
  refine ⟨sub,nd,fun u => ⟨fun hu => e u (pool_iff.mpr hu),?_⟩⟩
  intro hu
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hu
  exact ((sub l hl).2.2 u hm).1

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def list9 : List (List Code) :=
  [[[0,0,1,2,0,1,2,2,3],
   [0,0,1,2,2,0,1,2,3],
   [0,0,1,2,3,0,1,2,3],
   [0,0,1,2,3,1,2,2,3],
   [0,0,1,2,0,1,2,3,3],
   [0,0,1,2,2,3,1,2,3],
   [0,0,1,2,3,2,1,2,3],
   [0,0,1,2,2,1,2,3,3],
   [0,1,0,1,2,3,2,2,3],
   [0,0,1,1,2,3,2,2,3],
   [0,1,2,0,1,2,3,2,3],
   [0,0,1,2,1,2,3,2,3],
   [0,1,0,1,2,2,3,2,3],
   [0,0,1,1,2,2,3,2,3],
   [0,1,2,0,1,2,2,3,3],
   [0,0,1,2,1,2,2,3,3],
   [0,1,0,1,2,2,2,3,3],
   [0,0,1,1,2,2,2,3,3],
   [0,0,0,1,2,3,1,2,3],
   [0,0,0,1,2,3,2,2,3],
   [0,1,0,0,1,2,3,2,3],
   [0,0,1,0,1,2,3,2,3],
   [0,0,0,1,2,2,3,2,3],
   [0,1,0,0,1,2,2,3,3],
   [0,0,1,0,1,2,2,3,3],
   [0,0,0,1,2,2,2,3,3],
   [0,0,0,1,2,1,2,3,3],
   [0,1,0,0,1,2,2,2,3],
   [0,0,1,0,1,2,2,2,3],
   [0,0,0,1,2,2,1,2,3],
   [0,0,0,1,2,1,2,2,3],
   [0,0,0,1,1,2,3,2,3],
   [0,0,0,1,1,2,2,3,3],
   [0,0,0,1,1,2,2,2,3]],
   [[0,1,2,2,0,1,2,3,3],
   [0,1,2,3,0,1,2,2,3],
   [0,1,2,0,0,1,2,3,3],
   [0,1,2,0,0,1,2,2,3]],
   [[0,1,2,3,2,0,1,2,3],
   [0,1,2,3,0,0,1,2,3],
   [0,1,2,2,3,0,1,2,3],
   [0,1,2,2,0,0,1,2,3]]]

theorem case9 : groups 9 [3,2,3,2] list9 := by
  apply complete <;> decide +kernel

def list8 : List (List Code) :=
  [[[0,1,2,0,0,1,2,3],
   [0,1,2,2,0,1,2,3],
   [0,1,2,3,0,1,2,3],
   [0,1,2,2,3,1,2,3],
   [0,1,1,2,2,3,2,3],
   [0,1,1,2,2,2,3,3],
   [0,1,2,3,2,1,2,3],
   [0,1,1,2,3,2,2,3],
   [0,0,1,2,3,1,2,3],
   [0,0,1,2,0,1,2,3],
   [0,1,2,1,2,3,2,3],
   [0,0,1,2,2,3,2,3],
   [0,1,2,2,1,2,3,3],
   [0,1,2,1,2,2,3,3],
   [0,0,1,2,2,2,3,3],
   [0,1,2,3,1,2,2,3],
   [0,0,1,2,3,2,2,3],
   [0,0,1,2,2,1,2,3],
   [0,1,0,1,2,3,2,3],
   [0,0,1,1,2,3,2,3],
   [0,1,2,0,1,2,3,3],
   [0,0,1,2,1,2,3,3],
   [0,1,0,1,2,2,3,3],
   [0,0,1,1,2,2,3,3],
   [0,1,2,0,1,2,2,3],
   [0,0,1,2,1,2,2,3],
   [0,1,0,1,2,2,2,3],
   [0,0,1,1,2,2,2,3],
   [0,0,0,1,2,3,2,3],
   [0,1,0,0,1,2,3,3],
   [0,0,1,0,1,2,3,3],
   [0,0,0,1,2,2,3,3],
   [0,1,0,0,1,2,2,3],
   [0,0,1,0,1,2,2,3],
   [0,0,0,1,2,2,2,3],
   [0,0,0,1,2,1,2,3],
   [0,0,0,1,1,2,3,3],
   [0,0,0,1,1,2,2,3]]]

theorem case8 : groups 8 [3,2,3,2] list8 := by
  apply complete <;> decide +kernel

def list7 : List (List Code) :=
  [[[0,1,1,2,3,2,3],
   [0,1,2,1,2,3,3],
   [0,1,1,2,2,3,3],
   [0,0,1,2,3,2,3],
   [0,1,0,1,2,3,3],
   [0,0,1,2,2,3,3],
   [0,1,0,1,2,2,3],
   [0,0,1,2,1,2,3],
   [0,0,1,1,2,3,3],
   [0,0,1,1,2,2,3]],
   [[0,1,2,3,1,2,3],
   [0,1,2,0,1,2,3]]]

theorem case7 : groups 7 [2,2,2,2] list7 := by
  apply complete <;> decide +kernel

def before (i : Nat) (u : Code) := (u.takeWhile (· != i)).length
def after (i : Nat) (u : Code) := before i u.reverse

def strict (i a b h : Nat) (u : Code) : Bool :=
  u.count i == 2 && before i u < a-h && after i u < b-h

def singleLabel (h : Nat) (u : Code) :=
  if strict 1 3 5 h u then some (before 1 u,after 1 u) else none

def joint (u : Code) : Bool := u == [0,1,2,0,1,2,3] || u == [0,1,2,3,1,2,3]

theorem mixed :
    groups 9 [3,2,3,2] list9 ∧ groups 8 [3,2,3,2] list8 ∧
    list9.map (groupWeight [3,2,3,2]) = [34,4,4] ∧
    (list9.zip [none,some (1,3),some (1,2)]).all
      (fun z => z.1.all (fun u => singleLabel 1 u == z.2)) = true ∧
    [0,1,2,2,0,0,1,2,3] ∈ list9.flatten ∧ [0,1,2,0,0,1,2,2,3] ∈ list9.flatten ∧
    list8.length = 1 ∧ list8.flatten.all (fun u => singleLabel 2 u == none) = true := by
  refine ⟨case9,case8,?_⟩
  decide +kernel

theorem adjacent :
    groups 7 [2,2,2,2] list7 ∧ list7.map (groupWeight [2,2,2,2]) = [10,2] ∧
    list7.flatten.all (fun u => !(strict 1 2 4 1 u || strict 2 4 2 1 u)) = true ∧
    (list7.zip [false,true]).all (fun z => z.1.all (fun u => joint u == z.2)) = true ∧
    Local 7 [2,2,2,2] [0,1,2,0,1,2,3] [0,1,2,3,1,2,3] := by
  refine ⟨case7,by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_⟩
  · exact pool_iff.mp (by decide +kernel)
  · exact pool_iff.mp (by decide +kernel)
  exact .keep _ (.keep _ (.keep _ (.change (by decide) _)))

end Rook.Census

-- Sorted
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat}

def Increasing (x : Word n) := ∀ i j, i.val ≤ j.val → x i ≤ x j

def CanLower (x : Word n) (c : Nat → Nat) (i : Fin n) :=
  0 < x i ∧ mult x (x i-1) < c (x i-1) ∧ ∀ j, j.val < i.val → x j < x i

def Stable (x : Word n) (c : Nat → Nat) :=
  ∀ i j : Fin n, j.val=i.val+1 → CanLower x c i → x i ≠ x j

theorem change_at (v : Vertex M c x) (i : Fin n) (a : Nat)
    (fit : mult x a < c a) (pos : 0 < i.val) (last : i.val+1 < n) (b : a ≤ M)
    (before : ∀ j, i.val=j.val+1 → a ≤ x j+1)
    (after : ∀ j, j.val=i.val+1 → x j ≤ a+1) :
    Vertex M c (Tail.put x i a) := by
  have eq : ∀ j, j ≠ i → Tail.put x i a j = x j := fun j h => by simp [Tail.put,h]
  refine ⟨v.nonempty,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro j e
    rw [eq j (by omega),v.slice.legal.1 _ e]
  · intro j k e
    by_cases p : j=i
    · subst j
      rw [eq k (by omega)]
      simpa [Tail.put] using after k e
    rw [eq j p]
    by_cases q : k=i
    · subst k;simpa [Tail.put] using before j e
    rw [eq k q]
    exact v.slice.legal.2 _ _ e
  · intro j
    by_cases p : j=i
    · simp [p,Tail.put,b]
    rw [eq _ p]; exact v.slice.bound _
  · intro j h
    rw [eq _ (by omega),v.slice.last _ h]
  intro k l
  by_cases ka : k=a
  · subst k
    by_cases h : x i=a
    · have p : Tail.put x i a=x := by
        funext j
        by_cases j' : j=i <;> simp [Tail.put,j',h]
      rw [p];omega
    have e := tally_insert i (fun j => x j=a) h
    have g : mult (Tail.put x i a) a ≤ 1+mult x a := by
      unfold mult
      rw [←e]
      apply tally_mono
      intro j hj
      by_cases f : j=i
      · exact .inl f
      exact .inr ((eq j f).symm.trans hj)
    omega
  apply Nat.le_trans _ (v.fits k l)
  apply tally_mono
  intro j h
  by_cases f : j=i
  · subst j; simp [Tail.put,Ne.symm ka] at h
  exact (eq j f).symm.trans h

theorem stabilize (v : Vertex M c x) (s : Increasing x) :
    ∃ y, Vertex M c y ∧ Walk (Step M c) x y ∧ Increasing y ∧ Stable y c := by
  let P := fun y => Vertex M c y ∧ Walk (Step M c) x y ∧ Increasing y
  obtain ⟨y,⟨w,r,t⟩,least⟩ := lex_least P x ⟨v,.refl,s⟩ n (by omega)
  refine ⟨y,w,r,t,?_⟩
  intro i j e h f
  obtain ⟨pos,b,lower⟩ := h
  let z := Tail.put y i (y i-1)
  have ne : y ≠ z := by
    intro eq
    have g := congrFun eq i
    simp [z,Tail.put] at g
    omega
  have vi : i.val ≠ 0 := fun a => by have := w.slice.legal.1 i a;omega
  have wz : Vertex M c z := change_at w i _ b (by omega) (by omega)
    (by have := w.slice.bound i;omega)
    (fun k g => by have := w.slice.legal.2 k i g;omega)
    (fun k g => by have : k=j := by omega
                   subst k;omega)
  have tz : Increasing z := by
    intro a b l
    simp only [z,Tail.put]
    by_cases ea : a=i
    · subst a
      have := t i b l
      by_cases eb : b=i <;> simp only [eb,ite_true,ite_false] <;> omega
    by_cases eb : b=i
    · subst b
      have := lower a (by omega)
      simp only [ea,ite_true,ite_false]
      omega
    simpa only [ea,eb,ite_false] using t a b l
  have pz : P z := ⟨wz,r.next ⟨w,wz,ne,.inr ⟨i,fun k h => by simp [z,Tail.put,h]⟩⟩,tz⟩
  have g := least i i.isLt z pz (fun k hk => by simp [z,Tail.put,show k≠i by omega])
  simp [z,Tail.put] at g
  omega

theorem forced (cap : ∀ i, i ≤ M → 2 ≤ c i) (v : Vertex M c x) (s : Increasing x)
    (stable : Stable x c) (w : Vertex M c y) (i : Fin n) (h : CanLower x c i)
    (bad : y i < x i) : False := by
  generalize e : n-i.val = m
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    have b := v.slice.bound i
    have l : i.val+1 < n := by
      apply Nat.lt_of_le_of_ne (by omega)
      intro t
      have := w.slice.last i t
      omega
    let j : Fin n := ⟨i.val+1,l⟩
    have ij : j.val=i.val+1 := rfl
    have inc := s i j (by omega)
    have ne := stable i j ij h
    have xx : x j = x i + 1 := by have := v.slice.legal.2 _ _ ij;omega
    apply ih (n-j.val) (by omega) j _ (by have := w.slice.legal.2 _ _ ij;omega) rfl
    refine ⟨by omega,?_,fun k hk => by have := s k i (by omega);omega⟩
    rw [xx,Nat.add_sub_cancel]
    have rem : mult x (x i) ≤ 1 := by
      rw [←show tally (fun k => k=i)=1 from (tally_size _).unique (singleton i)]
      apply tally_mono
      intro k hk
      by_cases le : k.val < i.val
      · have := h.2.2 k le;omega
      by_cases gt : i.val < k.val
      · have := s j k (by omega);omega
      omega
    have := cap _ b
    omega

theorem unique_first (cap : ∀ i, i ≤ M → 2 ≤ c i) (v : Vertex M c x) (s : Increasing x)
    (stable : Stable x c) (w : Vertex M c y) (t : Increasing y) (i : Fin n)
    (e : ∀ j, j.val < i.val → x j=y j) (bad : y i < x i) : False := by
  have l : 0<i.val := by
    by_cases g : i.val=0
    · have := v.slice.legal.1 i g;omega
    omega
  let j : Fin n := ⟨i.val-1,by omega⟩
  have ij : i.val = j.val+1 := by simp [j];omega
  have := t j i (by omega)
  have := e j (by omega)
  have := v.slice.legal.2 j i ij
  have g : x i - 1 = y i := by omega
  apply forced cap v s stable w i _ bad
  refine ⟨by omega,?_,fun k h => by have := e k h;have := t k i (by omega);omega⟩
  rw [g]
  have more : 1 + mult x (y i) ≤ mult y (y i) := by
    unfold mult
    rw [←tally_insert i (fun k => x k = y i) (by omega)]
    apply tally_mono
    rintro k (rfl|h)
    · rfl
    by_cases earlier : k.val < i.val
    · exact (e k earlier).symm.trans h
    have := s i k (by omega)
    omega
  have := w.fits _ (w.slice.bound i)
  omega

theorem ordered_connected (cap : ∀ i, i ≤ M → 2 ≤ c i) (v : Vertex M c x)
    (s : Increasing x) (w : Vertex M c y) (t : Increasing y) :
    Walk (Step M c) x y := by
  obtain ⟨a,va,pa,ia,sa⟩ := stabilize v s
  obtain ⟨b,vb,pb,ib,sb⟩ := stabilize w t
  have eq : a=b := by
    apply Classical.byContradiction
    intro ne
    have diff : ∃ i, a i ≠ b i := by
      apply Classical.byContradiction
      intro h
      exact ne (funext (fun i => Classical.byContradiction (fun e => h ⟨i,e⟩)))
    obtain ⟨i,h⟩ := diff
    obtain ⟨k,hk,m⟩ := Tail.extreme (fun j => a j ≠ b j) Fin.val i h
    have e : ∀ j, j.val < k.val → a j=b j := by
      intro j l
      exact Classical.byContradiction (fun u => (Nat.not_le_of_gt l) (m j u))
    rcases Nat.lt_or_gt_of_ne hk with l|l
    · exact unique_first cap vb ib sb va ia k (fun j p => (e j p).symm) l
    exact unique_first cap va ia sa vb ib k e l
  subst b
  exact pa.join (rev pb)

end Rook.Local

-- Fill
namespace Rook.Local
open Short Finite
variable {n M k : Nat} {x y : Word n} {c : Nat → Nat}

def Jam (x : Word n) (k : Nat) :=
  (∃ p q, p.val < q.val ∧ x p = k ∧ x q = k ∧ ∀ t, x t=k → t=p ∨ t=q) ∧
  ∃ a b, b.val=a.val+1 ∧ x b<k ∧ k<x a

theorem two_used (h : Jam x k) : mult x k = 2 := by
  obtain ⟨⟨p,q,l,u,v,all⟩,_⟩ := h
  have eq : (fun t => x t = k) = (fun t => t = p ∨ t = q) := by
    funext t
    exact propext ⟨all t,by rintro (rfl|rfl) <;> assumption⟩
  rw [mult,eq,tally_insert _ _ (by omega),
    (tally_size (fun t => t=q)).unique (singleton _)]

theorem interior (v : Vertex M c x) (h : Jam x k) : 0<k ∧ k<M := by
  obtain ⟨_,a,_,_,e,f⟩ := h
  have := v.slice.bound a
  omega

theorem shift (v : Vertex M c x) (small : M≤3) (h : Jam x k) (room : 3 ≤ c k) :
    ∃ y, Vertex M c y ∧ Step M c x y ∧ ¬Jam y k ∧
      ∀ j, 0<j → j<M → j≠k → (Jam y j ↔ Jam x j) := by
  have count := two_used h
  have hk := interior v h
  obtain ⟨_,a,b,ab,l,r⟩ := h
  have bd := v.slice.bound a
  let i := if k=1 then b else a
  have cases' : (k=1 ∧ i=b ∧ x i=0) ∨ (k=2 ∧ i=a ∧ x i=3) := by
    by_cases e : k=1
    · exact .inl ⟨e,by simp [i,e],by simp [i,e];omega⟩
    exact .inr ⟨by omega,by simp [i,e],by simp [i,e];omega⟩
  have ne : x i ≠ k := by omega
  have pos : 0<a.val := by
    by_cases e : a.val=0
    · have := v.slice.legal.1 a e;omega
    omega
  have last : b.val+1<n := by
    by_cases e : b.val+1=n
    · have := v.slice.last b e;omega
    omega
  let y := Tail.put x i k
  have vy : Vertex M c y := by
    apply change_at v i _ (by omega) (by omega) (by omega) (by omega)
    · intro t e
      rcases cases' with ⟨_,p,_⟩|⟨_,p,_⟩
      · have : t=a := by omega
        subst t;omega
      have := v.slice.legal.2 _ _ e
      omega
    intro t e
    rcases cases' with ⟨_,p,_⟩|⟨_,p,_⟩
    · have := v.slice.legal.2 _ _ e
      omega
    have : t=b := by omega
    subst t;omega
  have eq : ∀ t, t≠i → y t = x t := fun t e => by simp [y,Tail.put,e]
  have yi : y i=k := by simp [y,Tail.put]
  refine ⟨y,vy,⟨v,vy,fun g => ne ((congrFun g i).trans yi),.inr ⟨i,eq⟩⟩,?_,?_⟩
  · intro j
    have same : (fun t => y t=k) = (fun t => t=i ∨ x t=k) := by
      funext t
      by_cases e : t=i
      · simp [e,yi]
      simp [eq t e,e]
    have := two_used j
    rw [mult,same,tally_insert _ _ ne] at this
    unfold mult at count
    omega
  intro j lo hi jk
  have mid : ∀ t, y t=j ↔ x t=j := by
    intro t
    by_cases e : t=i
    · subst t;omega
    rw [eq t e]
  have lt : ∀ t, y t<j ↔ x t<j := by
    intro t
    by_cases e : t=i
    · subst t;omega
    rw [eq t e]
  have gt : ∀ t, j<y t ↔ j<x t := by
    intro t
    by_cases e : t=i
    · subst t;omega
    rw [eq t e]
  simp only [Jam,mid,lt,gt]

def Unblocked (x : Word n) (c : Nat → Nat) := ∀ i, Jam x i → 3 ≤ c i

theorem supply (v : Vertex M c x) (small : M≤3) (u : Unblocked x c) (k : Nat) :
    ∃ y, Vertex M c y ∧ Walk (Step M c) x y ∧ ¬Jam y k ∧ ∀ j, Jam y j → Jam x j := by
  by_cases j : Jam x k
  · obtain ⟨y,w,e,h,f⟩ := shift v small j (u k j)
    refine ⟨y,w,.next .refl e,h,?_⟩
    intro i g
    obtain ⟨p,q⟩ := interior w g
    exact (f i p q (by intro eq;subst i;contradiction)).mp g
  exact ⟨x,v,.refl,j,fun _ => id⟩

theorem sortable (v : Vertex M c x) (small : M≤3) (u : Unblocked x c) :
    ∃ y, Vertex M c y ∧ Walk (Step M c) x y ∧ Increasing y := by
  obtain ⟨y,w,a,b,g⟩ := supply v small u 1
  obtain ⟨z,t,l,r,f⟩ := supply w small (fun i e => u i (g i e)) 2
  have free : ¬ CrossedTwice z := by
    rintro ⟨k,p,q,pq,pk,qk,d,h⟩
    have j : Jam z k := ⟨⟨p,q,pq,pk,qk,d⟩,h⟩
    have := interior t j
    by_cases o : k=1
    · rw [o] at j;exact b (f _ j)
    have : k=2 := by omega
    rw [this] at j;contradiction
  obtain ⟨z',t',e,_,h⟩ := sorted t small free
  exact ⟨z',t',a.join (l.join e),h⟩

theorem ordinary (cap : ∀ i, i≤M → 2≤c i) (small : M≤3)
    (v : Vertex M c x) (w : Vertex M c y) (a : Unblocked x c) (b : Unblocked y c) :
    Walk (Step M c) x y := by
  obtain ⟨u,vu,p,i⟩ := sortable v small a
  obtain ⟨t,vt,q,j⟩ := sortable w small b
  exact p.join ((ordered_connected cap vu i vt j).join (rev q))

theorem no_twos (cap : ∀ i, i≤M → 2≤c i) (small : M≤3)
    (big : ∀ i, 0<i → i<M → 3≤c i) (v : Vertex M c x) (w : Vertex M c y) :
    Walk (Step M c) x y :=
  ordinary cap small v w (fun i a => big i (interior v a).1 (interior v a).2)
    (fun i a => big i (interior w a).1 (interior w a).2)

end Rook.Local

-- High
namespace Rook.Local
open Short Finite Barrier
variable {n M : Nat} {x y z : Word n} {c : Nat → Nat} {i j : Fin n}

def Parallel (x y : Word n) :=
  ∀ i, x i = y i ∨ (2 ≤ x i ∧ 2 ≤ y i)

theorem mixed_slice (v : Vertex M c x) (w : Vertex M c y) (sm : M≤3)
    (p : Parallel x y) (h : ∀ i, z i=x i ∨ z i=y i) : Slice M z := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro i b;rcases h i with e|e <;> rw [e]
    · exact v.slice.legal.1 _ b
    exact w.slice.legal.1 _ b
  · intro i j e
    have := v.slice.legal.2 _ _ e
    have := w.slice.legal.2 _ _ e
    have := v.slice.bound j
    have := w.slice.bound j
    have := h i
    have := h j
    have := p i
    omega
  · intro i;rcases h i with e|e <;> rw [e]
    · exact v.slice.bound _
    exact w.slice.bound _
  intro i l
  rcases h i with e|e <;> rw [e]
  · exact v.slice.last _ l
  exact w.slice.last _ l

theorem improve (v : Vertex M c x) (w : Vertex M c y) (sm : M≤3)
    (p : Parallel x y) (h : x i≠y i) :
    ∃ z, Step M c x z ∧ z i=y i ∧ ∀ j, z j=x j ∨ z j=y j := by
  have pos : 0<i.val := by
    by_cases l : i.val=0
    · exact False.elim (h ((v.slice.legal.1 _ l).trans (w.slice.legal.1 _ l).symm))
    omega
  have last : i.val+1<n := by
    by_cases l : i.val+1=n
    · exact False.elim (h ((v.slice.last _ l).trans (w.slice.last _ l).symm))
    omega
  by_cases space : mult x (y i)<c (y i)
  · let z := Tail.put x i (y i)
    have mix : ∀ j, z j=x j ∨ z j=y j := by
      intro j
      by_cases g : j=i <;> simp [z,Tail.put,g]
    have e : z i=y i := by simp [z,Tail.put]
    have sl := mixed_slice v w sm p mix
    have vz : Vertex M c z := by
      apply change_at v i _ space pos last (w.slice.bound i)
      · intro j a
        have := sl.legal.2 _ _ a
        simpa [z,Tail.put,show j≠i by omega] using this
      intro j a
      have := sl.legal.2 _ _ a
      simpa [z,Tail.put,show j≠i by omega] using this
    exact ⟨z,⟨v,vz,fun g => h ((congrFun g i).trans e),
      .inr ⟨i,fun j a => by simp [z,Tail.put,a]⟩⟩,e,mix⟩
  have le : mult y (y i) ≤ mult x (y i) :=
    Nat.le_trans (w.fits _ (w.slice.bound i)) (Nat.le_of_not_gt space)
  obtain ⟨j,g,b⟩ := donor le i rfl h
  have e : x i=y j := by
    have := p i
    have := p j
    have := v.slice.bound i
    have := w.slice.bound i
    have := w.slice.bound j
    omega
  have mix : ∀ k, swap x i j k=x k ∨ swap x i j k=y k := by
    intro k
    by_cases a : k=i
    · simp [a,swap,g]
    by_cases d : k=j
    · simp [d,swap,e]
    simp [swap,flipAt,d,a]
  have eq : swap x i j i=y i := by simp [swap,g]
  exact ⟨_,⟨v,⟨v.nonempty,mixed_slice v w sm p mix,by rw [mult_swap];exact v.fits⟩,
    fun r => h ((congrFun r i).trans eq),.inl ⟨i,j,rfl⟩⟩,eq,mix⟩

theorem parallel_walk (v : Vertex M c x) (w : Vertex M c y)
    (sm : M≤3) (p : Parallel x y) : Walk (Step M c) x y := by
  generalize e : tally (fun j => x j≠y j)=m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases d : ∃ j, x j≠y j
    · obtain ⟨i,h⟩ := d
      obtain ⟨z,t,a,f⟩ := improve v w sm p h
      have lt : tally (fun j => z j≠y j)<m := by
        rw [← e]
        exact tally_lt (fun j ne => by have := f j;omega) i h (fun b => b a)
      exact (Walk.next .refl t).join (ih _ lt t.2.1 (fun j => by
        rcases f j with b|b
        · rw [b];exact p j
        exact .inl b) rfl)
    have eq : x=y := funext (fun i => Classical.byContradiction (fun h => d ⟨i,h⟩))
    subst y
    exact .refl

variable {k : Nat} {p q : Fin n}

theorem admissible_at (s : Slice M x) (lt : p.val<q.val)
    (pk : x p=k) (qk : x q=k) (un : ∀ t, x t=k → t=p ∨ t=q)
    (drop : ∃ a b, b.val=a.val+1 ∧ x b<k ∧ k<x a) : Admissible k p q x := by
  obtain ⟨a,b,ab,lo,hi⟩ := drop
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨n-1, by omega⟩
  have u0 : u.val = 0 := rfl
  have vn : v.val+1 = n := by simp [v]; omega
  have lu := s.legal.1 u u0
  have hv := s.last v vn
  have bd := s.bound a
  have ua : u ≠ a := by intro eq; rw [eq] at lu; omega
  have vb : v ≠ b := by intro eq; rw [eq] at hv; omega
  obtain ⟨i,_,ia,ik⟩ := Barrier.cross (k := k) s.legal.2 (a := u) (b := a)
    (by omega) (by omega) hi
  obtain ⟨j,bj,_,jk⟩ := Barrier.cross (k := k) s.legal.2 (a := b) (b := v)
    (by omega) lo (by omega)
  have ip := un _ ik
  have jq := un _ jk
  refine ⟨s.legal.2,?_,?_,?_,?_,?_⟩
  · intro t h
    rw [s.legal.1 t h]; omega
  · intro t h
    rw [s.last t h]; omega
  · intro l r t ne xl xr xt
    have := un _ xl
    have := un _ xr
    have := un _ xt
    omega
  · refine tally_lt ?_ b lo (by omega)
    intro t tp
    by_cases eq : x t = k
    · have := un _ eq
      omega
    by_cases gt : k < x t
    · have ne : t ≠ u := by intro e; rw [e] at gt; omega
      obtain ⟨w,_,wt,wk⟩ := Barrier.cross s.legal.2 (a := u) (by omega) (by omega) gt
      have := un _ wk
      omega
    omega
  · refine tally_lt ?_ a hi (by omega)
    intro t qt
    by_cases eq : x t = k
    · have := un _ eq
      omega
    by_cases low : x t < k
    · have ne : t ≠ v := by intro e; rw [e] at low; omega
      obtain ⟨w,tw,_,wk⟩ := Barrier.cross s.legal.2 (b := v) (by omega) low (by omega)
      have := un _ wk
      omega
    omega

theorem jam_at (lt : p.val<q.val) (pk : x p=k) (qk : x q=k)
    (adm : Admissible k p q x) : Jam x k := by
  have un := fun i => adm.two p q i (by omega) pk qk
  obtain ⟨v,hv,vq⟩ := witness adm.highs
  obtain ⟨u,hu,pu⟩ := witness adm.lows
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have lo := adm.left a rfl
  have hi := adm.right b (by simp [b]; omega)
  have av : a.val < v.val := by
    have ne : a ≠ v := fun z => by rw [z] at lo; omega
    have a0 : a.val = 0 := rfl
    omega
  have ub : u.val < b.val := by
    have ne : u ≠ b := fun z => by rw [z] at hu; omega
    have bv : b.val = n-1 := rfl
    omega
  obtain ⟨i,a_i,iv,vi⟩ := Barrier.cross adm.rise av lo hv
  obtain ⟨j,uj,j_b,vj⟩ := Barrier.cross adm.rise ub hu hi
  have ip := un i vi
  have jq := un j vj
  have pv : p.val < v.val := by omega
  have uq : u.val < q.val := by omega
  have vu : v.val < u.val := by
    by_cases eq : u = v
    · rw [eq] at hu; omega
    by_cases t : u.val < v.val
    · obtain ⟨r,l,d,e⟩ := Barrier.cross adm.rise t hu hv
      have := un r e
      omega
    omega
  refine ⟨⟨p,q,lt,pk,qk,un⟩,?_⟩
  clear jq ip uj iv vi vj pu ub av lo hi vq
  clear a_i j_b i j a b
  generalize z : u.val = m
  induction m using Nat.strongRecOn generalizing u with
  | ind m ih =>
    let w : Fin n := ⟨u.val-1, by omega⟩
    have wu : u.val = w.val+1 := by simp [w]; omega
    by_cases eq : x w = k
    · have := un w eq
      omega
    by_cases high : k < x w
    · exact ⟨w,u,wu,hu,high⟩
    have ne : v ≠ w := fun e => by rw [e] at hv; omega
    exact ih w.val (by omega) (u := w) (by omega) (by omega) (by omega) rfl

end Rook.Local

-- Pins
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

theorem suffix_size (q : Fin n) :
    tally (fun i : Fin n => q.val<i.val) = suffix q := by
  have e := tally_add (R:=fun i : Fin n => i.val<n) (S:=fun i => i.val<q.val+1)
    (T:=fun i => q.val<i.val) (fun i => by omega) (by intros;omega)
  rw [head_count n n (by omega),head_count _ _ (by omega)] at e
  unfold suffix
  omega

theorem parts (x : Word n) : mult x 0 + mult x 1 + high x = n := by
  have e := tally_add (R:=fun i : Fin n => i.val<n) (S:=fun i => x i≤1)
    (T:=fun i => 1<x i) (fun i => by omega) (by intros;omega)
  have f := tally_add (R:=fun i => x i≤1) (S:=fun i => x i=0)
    (T:=fun i => x i=1) (fun i => by omega) (by intros;omega)
  rw [head_count n n (by omega),f] at e
  exact e.symm

theorem space (o : One M c) (v : Vertex M c x) :
    high x ≤ budget M c ∧
    (high x < budget M c → ∃ a, 2≤a ∧ a≤M ∧ mult x a < c a) := by
  have := o.low
  have := o.high
  have c2 := v.fits 2 o.low
  by_cases eq : M=2
  · have h : high x=mult x 2 := congrArg tally
      (funext (fun i => propext (by have := v.slice.bound i;omega)))
    simp only [h,budget,eq,ite_true]
    exact ⟨c2,fun l => ⟨2,by omega,by omega,l⟩⟩
  have h : high x=mult x 2 + mult x 3 := tally_add
    (fun i => by have := v.slice.bound i;omega) (by intros;omega)
  have c3 := v.fits 3 (by omega)
  simp only [h,budget,eq,ite_false]
  refine ⟨by omega,?_⟩
  intro l
  by_cases b : mult x 2<c 2
  · exact ⟨2,by omega,by omega,b⟩
  exact ⟨3,by omega,by omega,by omega⟩

theorem only_two {i j r : Fin n} (h : mult x 1 ≤ 2) (d : i≠j)
    (a : x i=1) (b : x j=1) (e : x r=1) : r=i ∨ r=j := by
  apply Classical.byContradiction
  intro ne
  have lt := tally_lt (p:=fun t => t=i ∨ t=j) (q:=fun t => x t=1)
    (by rintro t (rfl|rfl) <;> assumption) r e ne
  rw [tally_insert _ _ (by omega),(tally_size (fun t => t=j)).unique (singleton _)] at lt
  unfold mult at h
  omega

theorem admissible (o : One M c) (v : Vertex M c x) (f : Fixed M c p q) :
    Admissible 1 p q x := by
  have m := v.fits 1 (by have := o.low;omega)
  rw [o.two] at m
  have l := v.fits 0 (by omega)
  have r := (space o v).1
  have all := parts x
  obtain ⟨_,a,b⟩ := f
  refine ⟨v.slice.legal.2,fun i h => by rw [v.slice.legal.1 i h];omega,
    fun i h => by rw [v.slice.last i h];have := o.low;omega,fun _ _ _ => only_two m,?_,?_⟩
  · rw [head_count _ _ (by omega)]
    have eq : (fun i => x i<1)=(fun i => x i=0) := funext (fun i => propext (by omega))
    rw [eq]
    unfold mult at *
    omega
  rw [suffix_size]
  unfold high at *
  omega

theorem single_move (ed : Edit x y) :
    (∀ i j, x i<y i → x j<y j → i=j) ∧ (∀ i j, y i<x i → y j<x j → i=j) := by
  rcases ed with ⟨i,j,rfl⟩|⟨i,h⟩
  · constructor <;> intro a b f g
    all_goals
      unfold swap flipAt at f g
      repeat' first | split at f | split at g
      all_goals subst_vars <;> omega
  constructor <;> intro a b f g
  all_goals
    by_cases d : a=i
    · by_cases e : b=i
      · omega
      rw [h b e] at g
      omega
    rw [h a d] at f
    omega

theorem preserve (o : One M c) (w : Walk (Step M c) x y)
    (m : Mark M c x p q) : Mark M c y p q := by
  have f := m.1
  have r : Walk (Move 1 p q) x y := by
    clear m
    induction w with
    | refl => exact .refl
    | next _ e ih =>
      have b := single_move e.2.2.2
      exact ih.next ⟨admissible o e.1 f,admissible o e.2.1 f,b.1,b.2⟩
  exact ⟨f,f.1,Barrier.frozen f.1 m.2.2.1 m.2.2.2 r⟩

theorem two_ones (o : One M c) (v : Vertex M c x) :
    mult x 1 ≤ 2 := o.two ▸ v.fits 1 (by have := o.low;omega)

theorem jam_pair (o : One M c) (v : Vertex M c x) (j : Jam x 1)
    (pair : Pair x p q) : p.val < mult x 0 ∧ suffix q < high x := by
  have u := fun t => @only_two n x p q t (two_ones o v) (by have := pair.1;omega)
    pair.2.1 pair.2.2
  have a := admissible_at v.slice pair.1 pair.2.1 pair.2.2 u j.2
  have l := a.lows
  have r := a.highs
  rw [head_count _ _ (by omega),
    show (fun i => x i<1)=(fun i => x i=0) from funext (fun i => propext (by omega))] at l
  rw [suffix_size] at r
  exact ⟨l,r⟩

theorem comparable (o : One M c) (v : Vertex M c x) (w : Vertex M c y)
    (a : Pair x p q) (b : Pair y p q) {i j : Fin n}
    (lo : x i=0) (hi : 1<x j) (lo' : y j=0) (hi' : 1<y i) :
    j.val < i.val := by
  by_cases ij : i.val<j.val
  · let f : Fin n := ⟨0,v.nonempty⟩
    let r : Fin n := ⟨n-1,by have := v.nonempty;omega⟩
    have f0 : f.val = 0 := rfl
    have rn : r.val+1=n := by simp [r];have := v.nonempty;omega
    have y0 := w.slice.legal.1 _ f0
    have yn := w.slice.last _ rn
    have fi : f ≠ i := fun h => by rw [h] at y0;omega
    have jr : j ≠ r := fun h => by rw [h] at lo';have := o.low;omega
    obtain ⟨u,_,iu,hu⟩ := cross w.slice.legal.2 (a:=f) (by omega) (by omega) hi'
    obtain ⟨t,it,tj,ht⟩ := cross v.slice.legal.2 ij (by omega) hi
    obtain ⟨z,jz,_,hz⟩ := cross w.slice.legal.2 (a:=j) (b:=r) (k:=1)
      (by omega) (by omega) (by have := o.low;omega)
    have d : p≠q := by have := a.1;omega
    have := only_two (two_ones o w) d b.2.1 b.2.2 hu
    have := only_two (two_ones o v) d a.2.1 a.2.2 ht
    have := only_two (two_ones o w) d b.2.1 b.2.2 hz
    omega
  have ne : i ≠ j := fun h => by rw [h] at lo;omega
  omega

theorem zero_sub (o : One M c) (v : Vertex M c x) (w : Vertex M c y)
    (a : Pair x p q) (b : Pair y p q) (le : mult y 0 ≤ mult x 0)
    (i : Fin n) (e : y i=0) : x i=0 := by
  apply Classical.byContradiction
  intro g
  obtain ⟨j,h,k⟩ := donor le i e g
  have d : p≠q := by have := a.1;omega
  have xi : 1<x i := by
    by_cases eq : x i=1
    · rcases only_two (two_ones o v) d a.2.1 a.2.2 eq with rfl|rfl <;>
        have := b.2 <;> omega
    omega
  have yj : 1<y j := by
    by_cases eq : y j=1
    · rcases only_two (two_ones o w) d b.2.1 b.2.2 eq with rfl|rfl <;>
        have := a.2 <;> omega
    omega
  have := comparable o v w a b h xi e yj
  have := comparable o w v b a e yj h xi
  omega

theorem equal_walk (o : One M c) (v : Vertex M c x) (w : Vertex M c y)
    (a : Pair x p q) (b : Pair y p q) (e : mult x 0=mult y 0) : Walk (Step M c) x y := by
  apply parallel_walk v w o.high
  intro i
  have d : p≠q := by have := a.1;omega
  by_cases eq : x i=1
  · rcases only_two (two_ones o v) d a.2.1 a.2.2 eq with rfl|rfl <;> have := b.2 <;> omega
  by_cases f : y i=1
  · rcases only_two (two_ones o w) d b.2.1 b.2.2 f with rfl|rfl <;> have := a.2 <;> omega
  have := zero_sub o v w a b (Nat.le_of_eq e.symm) i
  have := zero_sub o w v b a (Nat.le_of_eq e) i
  omega

end Rook.Local

-- One
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}

theorem drop_bounds (v : Vertex M c x) {i j : Fin n}
    (e : j.val=i.val+1) (a : 1<x i) (b : x j<1) : 0<i.val ∧ j.val+1<n := by
  have l : i.val≠0 := fun h => by have := v.slice.legal.1 i h;omega
  have r : j.val+1≠n := fun h => by have := v.slice.last j h;have := v.slice.bound i;omega
  omega

theorem keep_pair (a : Pair x p q) (i : Fin n) (ne : x i≠1) (r : Nat) :
    Pair (Tail.put x i r) p q := by
  obtain ⟨l,e,f⟩ := a
  have u : p≠i := by intro h;rw [h] at e;omega
  have v : q≠i := by intro h;rw [h] at f;omega
  exact ⟨l,by simp [Tail.put,u,e],by simp [Tail.put,v,f]⟩

theorem more_zero (v : Vertex M c x) (a : Pair x p q)
    (jam : Jam x 1) (room : mult x 0 < c 0) :
    ∃ y, Step M c x y ∧ Pair y p q ∧ high y < high x := by
  obtain ⟨i,j,e,b,h⟩ := jam.2
  have l := drop_bounds v e h b
  let y := Tail.put x i 0
  have eq : y i=0 := by simp [y,Tail.put]
  have sub : ∀ k, k≠i → y k=x k := fun k ne => by simp [y,Tail.put,ne]
  have w : Vertex M c y := change_at v i 0 room l.1 (by omega) (by omega)
    (by intros;omega) (fun k f => by have g : k=j := by omega
                                     subst k;omega)
  refine ⟨y,⟨v,w,fun r => by have := congrFun r i;omega,.inr ⟨i,sub⟩⟩,
    keep_pair a i (by omega) _,?_⟩
  apply tally_lt _ i h (by omega)
  intro k z
  by_cases g : k=i
  · subst k;omega
  rw [sub k g] at z
  exact z

theorem more_high (o : One M c) (v : Vertex M c x) (a : Pair x p q)
    (jam : Jam x 1) (room : high x < budget M c) :
    ∃ y, Step M c x y ∧ Pair y p q ∧ mult y 0 < mult x 0 := by
  obtain ⟨i,j,e,b,h⟩ := jam.2
  have l := drop_bounds v e h b
  obtain ⟨r,u,g,m⟩ := (space o v).2 room
  let y := Tail.put x j r
  have eq : y j=r := by simp [y,Tail.put]
  have sub : ∀ k, k≠j → y k=x k := fun k ne => by simp [y,Tail.put,ne]
  have w : Vertex M c y := change_at v j r m (by omega) l.2 g
    (fun k f => by have ki : k=i := by omega
                   subst k;have := o.high;omega)
    (fun k f => by have := v.slice.legal.2 _ _ f;omega)
  refine ⟨y,⟨v,w,fun t => by have := congrFun t j;omega,.inr ⟨j,sub⟩⟩,
    keep_pair a j (by omega) _,?_⟩
  apply tally_lt _ j (by omega) (by omega)
  intro k z
  by_cases g : k=j
  · subst k;omega
  rw [sub k g] at z
  exact z

def WithPair (M : Nat) (c : Nat → Nat) (x : Word n) (p q : Fin n) (y : Word n) :=
  Vertex M c y ∧ Walk (Step M c) x y ∧ Pair y p q

theorem optimize (v : Vertex M c x) (a : Pair x p q) (f : Word n → Nat) :
    ∃ y, WithPair M c x p q y ∧ ∀ z, Step M c y z → Pair z p q → f y ≤ f z := by
  obtain ⟨_,⟨y,u,rfl⟩,lt⟩ := least_nat (fun m => ∃ z, WithPair M c x p q z ∧ f z=m)
    (f x) ⟨x,⟨v,.refl,a⟩,rfl⟩
  exact ⟨y,u,fun z e h => lt _ ⟨z,⟨e.2.1,u.2.1.next e,h⟩,rfl⟩⟩

theorem saturated (v : Vertex M c x) (a : Pair x p q) :
    ∃ y, WithPair M c x p q y ∧ (Jam y 1 → mult y 0=c 0) := by
  obtain ⟨y,g,m⟩ := optimize v a high
  refine ⟨y,g,?_⟩
  intro j
  by_cases r : mult y 0<c 0
  · obtain ⟨z,t,b,h⟩ := more_zero g.1 g.2.2 j r
    have := m z t b
    omega
  exact Nat.le_antisymm (g.1.fits _ (by omega)) (Nat.le_of_not_gt r)

theorem marked_walk (o : One M c) (v : Vertex M c x) (a : Mark M c x p q)
    (w : Vertex M c y) (b : Mark M c y p q) : Walk (Step M c) x y := by
  obtain ⟨z,⟨u,r,h⟩,d⟩ := saturated v a.2
  obtain ⟨t,⟨l,s,k⟩,g⟩ := saturated w b.2
  have j := jam_at h.1 h.2.1 h.2.2 (admissible o u a.1)
  have f := jam_at k.1 k.2.1 k.2.2 (admissible o l b.1)
  exact r.join ((equal_walk o u l h k ((d j).trans (g f).symm)).join (rev s))

theorem free_one (o : One M c) (v : Vertex M c x) (a : ¬Jam x 1) : Unblocked x c := by
  intro i h
  have := interior v h
  have := o.high
  have ne : i≠1 := fun e => a (e ▸ h)
  rw [show i=2 by omega]
  exact o.rich (by omega)

theorem escape (o : One M c) (v : Vertex M c x) (empty : ∀ p q, ¬Mark M c x p q) :
    ∃ z, Vertex M c z ∧ Walk (Step M c) x z ∧ Unblocked z c := by
  by_cases j : Jam x 1
  · obtain ⟨p,q,l,e,f,_⟩ := j.1
    have a : Pair x p q := ⟨l,e,f⟩
    by_cases small : p.val + 2 + budget M c < n
    · have bound : n ≤ suffix q + 2 + c 0 :=
        Nat.le_of_not_gt (fun t => empty p q ⟨⟨l,small,t⟩,a⟩)
      obtain ⟨y,g,r⟩ := saturated v a
      refine ⟨y,g.1,g.2.1,free_one o g.1 ?_⟩
      intro d
      have := r d
      have := (jam_pair o g.1 d g.2.2).2
      have := parts y
      have := two_used d
      omega
    obtain ⟨y,g,r⟩ := optimize v a (fun t => mult t 0)
    refine ⟨y,g.1,g.2.1,free_one o g.1 ?_⟩
    intro d
    have := (jam_pair o g.1 d g.2.2).1
    have := parts y
    have := two_used d
    obtain ⟨z,w,b,t⟩ := more_high o g.1 g.2.2 d (by omega)
    have := r z w b
    omega
  exact ⟨x,v,.refl,free_one o v j⟩

theorem one_iff (o : One M c) (v : Vertex M c x) (w : Vertex M c y) :
    Walk (Step M c) x y ↔ ∀ p q, Mark M c x p q ↔ Mark M c y p q := by
  constructor
  · exact fun h _ _ => ⟨preserve o h,preserve o (rev h)⟩
  intro e
  by_cases m : ∃ p q, Mark M c x p q
  · obtain ⟨p,q,h⟩ := m
    exact marked_walk o v h w ((e _ _).mp h)
  have b := fun p q h => m ⟨p,q,h⟩
  obtain ⟨z,f,g,a⟩ := escape o v b
  obtain ⟨t,h,k,r⟩ := escape o w (fun p q s => b p q ((e _ _).mpr s))
  exact g.join ((ordinary o.cap o.high f h a r).join (rev k))

end Rook.Local

-- Frame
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

theorem shape (f : Frame p q t) :
    Slice 2 (mask p q t) ∧ Pair (mask p q t) p q ∧
    mult (mask p q t) 0=p.val+(q.val-t) ∧ mult (mask p q t) 1=2 := by
  obtain ⟨a,b,d,g⟩ := f
  have pair : Pair (mask p q t) p q := by
    refine ⟨by omega,?_,?_⟩ <;> simp [mask,show ¬t≤p.val by omega,
      show ¬q.val<p.val by omega]
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,pair,?_,?_⟩
  · intro i h
    simp [mask,show i.val<p.val by omega]
  · intro i j h
    unfold mask
    repeat' split
    all_goals omega
  · intro i
    unfold mask
    repeat' split
    all_goals omega
  · intro i h
    unfold mask
    split <;> try split
    all_goals omega
  · have e := tally_add (R:=fun i : Fin n => i.val<q.val)
      (S:=fun i => i.val<t) (T:=fun i => t≤i.val ∧ i.val<q.val)
      (fun _ => by omega) (by intros;omega)
    rw [head_count _ _ (by omega),head_count _ _ (by omega)] at e
    have r := tally_add (R:=fun i => mask p q t i=0)
      (S:=fun i => i.val<p.val) (T:=fun i => t≤i.val ∧ i.val<q.val)
      (by intro i;unfold mask;repeat' split
          all_goals omega) (by intros;omega)
    rw [head_count _ _ (by omega)] at r
    unfold mult;omega
  · have e : (fun i => mask p q t i=1) = (fun i => i=p ∨ i=q) := by
      funext i
      apply propext
      unfold mask
      repeat' split
      all_goals omega
    rw [mult,e,tally_insert _ _ (by omega),(tally_size (fun i => i=q)).unique (singleton _)]

theorem remove_slot {A : Fin n → Prop} (p : Fin n) (h : A p) :
    tally A = 1+tally (fun i => A i ∧ i≠p) := by
  have e := tally_insert p (fun i => A i ∧ i≠p) (by simp)
  have m : (fun i => i=p ∨ A i ∧ i≠p)=A := by
    funext i
    by_cases u : i=p <;> simp [u,h]
  rwa [m] at e

theorem spend (s : Slice 2 x) (m : mult x 1 = 2) (z : mult x 0 ≤ c 0)
    (o : One 3 c) (space : high x ≤ c 2+c 3)
    (p q r : Fin n) (hp : x p=2) (hq : x q=2) (hr : x r=2)
    (a : p≠q) (b : p≠r) (d : q≠r)
    (last : r.val+1=n) (forced : ∀ i j, j.val=i.val+1 → x i=1 → j=p ∨ j=q) :
    ∃ y, Vertex 3 c y ∧ ∀ i, y i=1 ↔ x i=1 := by
  classical
  let A := fun i => 1<x i
  let B := fun i => A i ∧ i≠p
  let C := fun i => B i ∧ i≠q
  let D := fun i => C i ∧ i≠r
  have e : high x=1+(1+(1+tally D)) := by
    have u : A p := by simp [A,hp]
    have v : B q := by simp [B,A,hq,Ne.symm a]
    have w : C r := by simp [C,B,A,hr,Ne.symm b,Ne.symm d]
    exact (remove_slot p u).trans (congrArg (1+·) ((remove_slot q v).trans
      (congrArg (1+·) (remove_slot r w))))
  have cap2 := o.cap 2 (by omega)
  have cap3 := o.cap 3 (by omega)
  let k := high x - c 2 - 1
  have le : k≤tally D := by unfold k;omega
  obtain ⟨S,sub,count⟩ := (subsets D k).exists (positive le)
  let T := fun i => i=r ∨ S i
  let y : Word n := fun i => if T i then 3 else x i
  have ok : ∀ i, T i → x i=2 ∧ i≠p ∧ i≠q := by
    rintro i (rfl|h)
    · exact ⟨hr,Ne.symm b,Ne.symm d⟩
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,_⟩ := sub i h
    exact ⟨by unfold A at h1;have := s.bound i;omega,h2,h3⟩
  have mix : ∀ i, y i=x i ∨ y i=3 ∧ x i=2 ∧ i≠p ∧ i≠q := by
    intro i
    unfold y
    split
    · exact .inr ⟨rfl,ok i (by assumption)⟩
    exact .inl rfl
  have base : ∀ i, y i=1 ↔ x i=1 := fun i => by have := mix i;omega
  have count3 : mult y 3 = 1+k := by
    have g : (fun i => y i=3)=T := by
      funext i
      have := s.bound i
      apply propext
      unfold y
      by_cases u : T i <;> simp [u,show x i≠3 by omega]
    rw [mult,g,show T=(fun i => i=r ∨ S i) by rfl,
      tally_insert _ _ (fun h => (sub r h).2 rfl),count]

  have count2 : high x=mult y 2 + mult y 3 :=
    tally_add (fun i => by have := mix i;have := s.bound i;omega) (by intros;omega)
  refine ⟨y,⟨by omega,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩,base⟩
  · intro i h;have := mix i;have := s.legal.1 _ h;omega
  · intro i j e
    have := s.legal.2 _ _ e
    have := mix i
    have := mix j
    have := forced i j e
    omega
  · intro i;have := mix i;have := s.bound i;omega
  · intro i h
    have : i=r := by omega
    simp [y,T,this]
  intro j l
  match j with
  | 0 =>
    rw [mult,show (fun i => y i=0)=(fun i => x i=0) from
      funext (fun i => propext (by have := mix i;omega))]
    exact z
  | 1 =>
    rw [mult,show (fun i => y i=1)=(fun i => x i=1) from
      funext (fun i => propext (base i)),o.two]
    exact Nat.le_of_eq m
  | 2 | 3 | _+4 => unfold k at count3;omega

theorem realize_frame (o : One M c) (f : Frame p q t)
    (z : p.val+(q.val-t)=c 0) (u : n≤c 0+2+budget M c)
    (l : M-1≤suffix q) : ∃ x : Word n, Vertex M c x ∧ Pair x p q := by
  let x := mask p q t
  obtain ⟨s,a,b,m⟩ := shape f
  have eq : mult x 0=c 0 := b.trans z
  have g : high x≤budget M c := by have := parts x;change mult x 1=2 at m;omega
  have := o.high
  have := o.low
  by_cases tm : M=2
  · subst M
    refine ⟨x,⟨by omega,s,?_⟩,a⟩
    intro i h
    match i with
    | 0 => exact Nat.le_of_eq eq
    | 1 => exact Nat.le_of_eq (m.trans o.two.symm)
    | 2 =>
      have e : mult x 2=high x := congrArg tally
        (funext (fun j => propext (by have := s.bound j;unfold x;omega)))
      rw [e]
      exact g
    | _+3 => omega
  have e : M=3 := by omega
  subst M
  obtain ⟨l0,l1,l2,l3⟩ := f
  unfold suffix at l
  let i : Fin n := ⟨p.val+1,by omega⟩
  let j : Fin n := ⟨q.val+1,by omega⟩
  let r : Fin n := ⟨n-1,by omega⟩
  have pi : i.val=p.val+1 := rfl
  have qj : j.val=q.val+1 := rfl
  have rn : r.val+1=n := by simp [r];omega
  have h : x i=2 ∧ x j=2 := by
    unfold x mask
    constructor <;> repeat' split
    all_goals omega
  have forced : ∀ a b, b.val=a.val+1 → x a=1 → b=i ∨ b=j := by
    intro v w d k
    unfold x mask at k
    split at k <;> try split at k
    all_goals omega
  obtain ⟨y,v,lab⟩ := spend s m (Nat.le_of_eq eq) o g i j r h.1 h.2 (s.last _ rn)
    (by omega) (by omega) (by omega) rn forced
  exact ⟨y,v,a.1,(lab p).mpr a.2.1,(lab q).mpr a.2.2⟩

def Exceptional (M : Nat) (c : Nat → Nat) (n : Nat) (z : Nat × Nat) :=
  ∃ (x : Word n) (p q : Fin n), Vertex M c x ∧ Mark M c x p q ∧
    p.val=z.1 ∧ suffix q=z.2

theorem reach_bound (s : Slice M x) (p q : Fin n) (e : p.val≤q.val) :
    x q + p.val ≤ x p + q.val := by
  generalize f : q.val=m
  induction m using Nat.strongRecOn generalizing q with
  | ind m ih =>
    by_cases eq : p=q
    · subst q;omega
    let i : Fin n := ⟨q.val-1,by omega⟩
    have a : q.val=i.val+1 := by simp [i];omega
    have := ih i.val (by omega) i (by omega) rfl
    have := s.legal.2 _ _ a
    omega

theorem exceptional_iff (o : One M c) {h : Nat}
    (total : n+h=c 0+2+budget M c) (z : Nat × Nat) :
    Exceptional M c n z ↔
      (1≤z.1 ∧ z.1+h<c 0) ∧ (M-1≤z.2 ∧ z.2+h<budget M c) := by
  constructor
  · rintro ⟨x,p,q,v,⟨⟨l,f,g⟩,_,e,k⟩,a,b⟩
    let j : Fin n := ⟨n-1,by omega⟩
    have jn : j.val+1=n := by simp [j];omega
    have := reach_bound v.slice q j (by omega)
    have := v.slice.last j jn
    have u : p.val≠0 := by intro d;have := v.slice.legal.1 p d;omega
    unfold suffix at *
    omega
  rintro ⟨⟨a,b⟩,u,v⟩
  have := o.low
  let p : Fin n := ⟨z.1,by omega⟩
  let q : Fin n := ⟨n-1-z.2,by omega⟩
  let t := q.val + p.val - c 0
  have ep : p.val=z.1 := rfl
  have eq : suffix q=z.2 := by simp [suffix,q];omega
  have e : q.val+1+z.2=n := by simp [q];omega
  have f : Frame p q t := by unfold t;constructor <;> omega
  obtain ⟨x,w,r⟩ := realize_frame o f (by unfold t;omega) (by omega) (by omega)
  exact ⟨x,p,q,w,⟨⟨r.1,by omega,by omega⟩,r⟩,ep,eq⟩

theorem interval (a b h : Nat) : Size (fun i => a≤i ∧ i+h<b) (b-a-h) := by
  refine ⟨List.range' a (b-a-h),⟨List.nodup_range' _ (by simp),?_⟩,List.length_range'⟩
  intro i
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨k,l,rfl⟩;omega
  intro e
  exact ⟨i-a,by omega,by omega⟩

theorem exceptional_count (o : One M c) {h : Nat} (total : n+h=c 0+2+budget M c) :
    Size (Exceptional M c n) ((c 0-1-h)*(budget M c-(M-1)-h)) :=
  ((interval 1 (c 0) h).prod (interval (M-1) (budget M c) h)).congr
    (fun z => (exceptional_iff o total z).symm)

end Rook.Local

-- Reflection
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x y : Word n} {c : Nat → Nat}

def reflect (M : Nat) (x : Word n) : Word n := fun i => M-x i.rev
def mirror (M : Nat) (c : Nat → Nat) := fun i => if i≤M then c (M-i) else c i

theorem twice (s : Slice M x) : reflect M (reflect M x)=x := by
  funext i
  simp [reflect,Nat.sub_sub_self (s.bound i)]

theorem mirror_twice (c : Nat → Nat) (M : Nat) : mirror M (mirror M c)=c := by
  funext i
  by_cases h : i≤M
  · simp [mirror,h,Nat.sub_sub_self h]
  simp [mirror,h]

theorem reversed (v : Vertex M c x) :
    Vertex M (mirror M c) (reflect M x) := by
  refine ⟨v.nonempty,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro i l
    rw [reflect,v.slice.last i.rev (by rw [Fin.val_rev];omega)]
    omega
  · intro i j e
    have := v.slice.legal.2 j.rev i.rev (by rw [Fin.val_rev,Fin.val_rev];omega)
    unfold reflect
    omega
  · intro i;unfold reflect;omega
  · intro i h
    rw [reflect,v.slice.legal.1 i.rev (by rw [Fin.val_rev];omega)]
    omega
  intro k le
  simp only [mirror,le,ite_true]
  apply Nat.le_trans _ (v.fits (M-k) (by omega))
  apply Nat.le_of_eq
  apply (tally_size (fun i => reflect M x i=k)).unique
  apply (tally_size (fun i => x i=M-k)).bij Fin.rev Fin.rev
  · intro i h
    simp [reflect,Nat.sub_sub_self le,h]
  · intro i h
    have := v.slice.bound i.rev
    unfold reflect at h;omega
  · intro i _;simp
  intro i _;simp

theorem reflection_step (e : Step M c x y) :
    Step M (mirror M c) (reflect M x) (reflect M y) := by
  refine ⟨reversed e.1,reversed e.2.1,?_,?_⟩
  · intro f
    apply e.2.2.1
    rw [←twice e.1.slice,f,twice e.2.1.slice]
  rcases e.2.2.2 with ⟨i,j,rfl⟩|⟨i,g⟩
  · left
    refine ⟨i.rev,j.rev,?_⟩
    funext k
    have eq : k.rev=i ↔ k=i.rev := by rw [←Fin.rev_inj (i:=k),Fin.rev_rev]
    have eq' : k.rev=j ↔ k=j.rev := by rw [←Fin.rev_inj (i:=k),Fin.rev_rev]
    simp only [swap,reflect,flipAt,eq,eq']
    split <;> try split
    all_goals simp
  right
  refine ⟨i.rev,?_⟩
  intro k h
  have g' : k.rev≠i := by intro eq;apply h;rw [←eq,Fin.rev_rev]
  simp [reflect,g k.rev g']

theorem reflection_walk (w : Walk (Step M c) x y) :
    Walk (Step M (mirror M c)) (reflect M x) (reflect M y) := by
  induction w with
  | refl => exact .refl
  | next _ e ih => exact ih.next (reflection_step e)

theorem reflection_iff (v : Vertex M c x) (w : Vertex M c y) :
    Walk (Step M c) x y ↔ Walk (Step M (mirror M c)) (reflect M x) (reflect M y) := by
  refine ⟨reflection_walk,?_⟩
  intro h
  have := reflection_walk h
  rwa [mirror_twice,twice v.slice,twice w.slice] at this

theorem reflected_one (v : Vertex M c x) (w : Vertex M c y) (o : One M (mirror M c)) :
    Walk (Step M c) x y ↔
      ∀ p q, Mark M (mirror M c) (reflect M x) p q ↔
        Mark M (mirror M c) (reflect M y) p q :=
  (reflection_iff v w).trans (one_iff o (reversed v) (reversed w))

end Rook.Local

-- Exist
namespace Rook.Local
open Short Finite
variable {n M : Nat} {x : Word n} {c : Nat → Nat}

def total (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => total c i + c i

def Cuts (n M : Nat) (c f : Nat → Nat) :=
  f 0=0 ∧ f (M+1)=n ∧ ∀ i, i≤M → f i < f (i+1) ∧ f (i+1) ≤ f i+c i

theorem cuts_exist (cap : ∀ i, i≤M → 1≤c i) (lo : M+1≤n) (hi : n≤total c (M+1)) :
    ∃ f, Cuts n M c f := by
  refine ⟨fun i => min (total c i) (n-(M+1)+i),by simp [total],by dsimp;omega,?_⟩
  intro i h
  have := cap i h
  simp only [total]
  omega

theorem build_sorted {f : Nat → Nat} (h : Cuts n M c f) :
    ∃ x : Word n, Vertex M c x ∧ Increasing x ∧
      ∀ k, k≤M → mult x k=f (k+1)-f k := by
  obtain ⟨z,l,d⟩ := h
  have mono : ∀ a b, a≤b → b≤M+1 → f a≤f b := by
    intro a b e g
    induction b with
    | zero => rw [show a=0 by omega];omega
    | succ b ih =>
      by_cases t : a=b+1
      · rw [t];omega
      have := ih (by omega) (by omega)
      have := d b (by omega)
      omega
  have non : 0<n := by have := d 0 (by omega);have := mono (0+1) (M+1) (by omega) (by omega);omega
  have every (i : Fin n) : ∃ k, k≤M ∧ f k≤i.val ∧ i.val<f (k+1) := by
    obtain ⟨k,e,b⟩ := least_nat (fun k => i.val<f (k+1)) M (by omega)
    have := b M (by omega)
    refine ⟨k,this,?_,e⟩
    cases k with
    | zero => omega
    | succ k =>
      by_cases h : i.val<f (k+1)
      · have := b k h;omega
      omega
  let y := fun i => Classical.choose (every i)
  have g : ∀ i, y i≤M ∧ f (y i)≤i.val ∧ i.val<f (y i+1) :=
    fun i => Classical.choose_spec (every i)
  have iff (k : Nat) (u : k≤M) (i : Fin n) :
      y i=k ↔ f k≤i.val ∧ i.val<f (k+1) := by
    have := g i
    constructor
    · intro b;subst k;omega
    intro _h
    by_cases small : k<y i
    · have := mono (k+1) (y i) (by omega) (by omega);omega
    by_cases large : y i<k
    · have := mono (y i+1) k (by omega) (by omega);omega
    omega
  have eq (k : Nat) (u : k≤M) : mult y k=f (k+1)-f k := by
    have := d _ u
    have := mono (k+1) (M+1) (by omega) (by omega)
    have e := tally_add (R:=fun i : Fin n => i.val<f (k+1))
      (S:=fun i => i.val<f k) (T:=fun i => y i=k)
      (fun i => by rw [iff k u i];omega)
      (by intro i p q;rw [iff k u i] at q;omega)
    rw [head_count _ _ (by omega),head_count _ _ (by omega)] at e
    unfold mult;omega
  refine ⟨y,⟨non,⟨⟨?_,?_⟩,fun i => (g i).1,?_⟩,?_⟩,?_,eq⟩
  · intro i h;apply (iff 0 (by omega) i).mpr;have := d 0 (by omega);omega
  · intro i j e
    have := g i
    have := g j
    by_cases ne : y i+1<y j
    · have := mono (y i+1+1) (y j) (by omega) (by omega)
      have := d (y i+1) (by omega)
      omega
    omega
  · intro i h;apply (iff M (by omega) i).mpr;have := d M (by omega);omega
  · intro i h;rw [eq i h];have := d i h;omega
  intro i j e
  have := g i
  have := g j
  by_cases ne : y j<y i
  · have := mono (y j+1) (y i) (by omega) (by omega);omega
  omega

theorem sorted_exists (cap : ∀ i, i≤M → 1≤c i) (lo : M+1≤n) (hi : n≤total c (M+1)) :
    ∃ x : Word n, Vertex M c x ∧ Increasing x := by
  obtain ⟨_,f⟩ := cuts_exist cap lo hi
  obtain ⟨x,v,s,_⟩ := build_sorted f
  exact ⟨x,v,s⟩

def Gives (M : Nat) (c : Nat → Nat) (x : Word n) : Option (Nat × Nat) → Prop
  | none => ∀ p q, ¬ Mark M c x p q
  | some z => ∃ p q, Mark M c x p q ∧ p.val=z.1 ∧ suffix q=z.2

theorem deterministic (o : One M c) (v : Vertex M c x)
    (a b : Option (Nat × Nat)) (u : Gives M c x a) (w : Gives M c x b) : a=b := by
  cases a <;> cases b
  · rfl
  · obtain ⟨p,q,h,_⟩ := w; exact False.elim (u p q h)
  · obtain ⟨p,q,h,_⟩ := u; exact False.elim (w p q h)
  obtain ⟨p,q,⟨_,l,r,s⟩,e,f⟩ := u
  obtain ⟨i,j,⟨_,t,g,h⟩,d,b⟩ := w
  have := only_two (two_ones o v) (show p≠q by omega) r s g
  have := only_two (two_ones o v) (show p≠q by omega) r s h
  have : p=i := by omega
  have : q=j := by omega
  unfold suffix at *
  exact congrArg some (Prod.ext (by omega) (by omega))

theorem gives_exists (M : Nat) (c : Nat → Nat) (x : Word n) :
    ∃ a, Gives M c x a := by
  by_cases ex : ∃ p q, Mark M c x p q
  · obtain ⟨p,q,h⟩ := ex
    exact ⟨some (p.val,suffix q),p,q,h,rfl,rfl⟩
  exact ⟨none,fun p q h => ex ⟨p,q,h⟩⟩

theorem label_iff {y : Word n} (o : One M c) (v : Vertex M c x) (w : Vertex M c y)
    {a b : Option (Nat × Nat)} (u : Gives M c x a) (g : Gives M c y b) :
    Walk (Step M c) x y ↔ a=b := by
  constructor
  · intro h
    apply deterministic o w _ _ _ g
    cases a with
    | none => exact fun p q t => u p q (preserve o (rev h) t)
    | some a =>
      obtain ⟨p,q,k,r,s⟩ := u
      exact ⟨p,q,preserve o h k,r,s⟩
  rintro rfl
  cases a with
  | none =>
    exact (one_iff o v w).mpr (fun p q => iff_of_false (u p q) (g p q))
  | some a =>
    obtain ⟨p,q,h,r,s⟩ := u
    obtain ⟨i,j,k,t,l⟩ := g
    unfold suffix at *
    have pi : p=i := by omega
    have qj : q=j := by omega
    subst i;subst j
    exact marked_walk o v h w k

theorem ordinary_label (o : One M c) (v : Vertex M c x) (s : Increasing x) :
    Gives M c x none := by
  intro p q m
  have h := jam_at m.2.1 m.2.2.1 m.2.2.2 (admissible o v m.1)
  obtain ⟨i,j,e,l,r⟩ := h.2
  have := s i j (by omega)
  omega

theorem label_count (o : One M c) {h : Nat} (lo : M+1≤n)
    (eq : n+h=c 0+2+budget M c) :
    Size (fun a => ∃ x : Word n, Vertex M c x ∧ Gives M c x a)
      (1+(c 0-1-h)*(budget M c-(M-1)-h)) := by
  have hi : n≤total c (M+1) := by
    have := o.high
    have := o.low
    have := o.two
    rcases show M=2 ∨ M=3 by omega with rfl|rfl <;>
      simp [budget,total] at * <;> omega
  obtain ⟨z,v,s⟩ := sorted_exists (c:=c) (fun i e => Nat.le_trans (by decide) (o.cap i e)) lo hi
  have g := (exceptional_count o eq).image some (by simp)
  apply (union (singleton none) g (by rintro _ rfl ⟨_,_,h⟩;contradiction)).congr
  intro a
  constructor
  · rintro (rfl|⟨b,⟨x,p,q,w,h,e,f⟩,rfl⟩)
    · exact ⟨z,v,ordinary_label o v s⟩
    exact ⟨x,w,p,q,h,e,f⟩
  rintro ⟨x,w,g⟩
  cases a with
  | none => exact .inl rfl
  | some a =>
    obtain ⟨p,q,h,e,f⟩ := g
    exact .inr ⟨a,⟨x,p,q,w,h,e,f⟩,rfl⟩

end Rook.Local

-- Joint
namespace Rook.Local
open Short Finite Barrier
variable {n k : Nat} {x y : Word n} {c : Nat → Nat} {p q i j : Fin n}

theorem pin_src (src : Rise x) (dst : Rise y)
    (up : ∀ i j, x i<y i → x j<y j → i=j)
    (down : ∀ i j, y i<x i → y j<x j → i=j) {a b t : Fin n} (lo : x a < k)
    (hi : k < x b) (atval : x t = k) (l : a.val < t.val) (r : t.val < b.val)
    (unique : ∀ i, a.val < i.val → i.val < b.val → x i = k → i = t) :
    y t = k := by
  let u : Fin n := ⟨t.val-1, by omega⟩
  let v : Fin n := ⟨t.val+1, by omega⟩
  have ut : t.val = u.val + 1 := by simp [u]; omega
  have tv : v.val = t.val + 1 := rfl
  have low : x u < k := by
    by_cases z : u = a
    · rwa [z]
    have au : a.val < u.val := by omega
    rcases Nat.lt_trichotomy (x u) k with h | h | h
    · exact h
    · have := unique u au (by omega) h
      omega
    · obtain ⟨i,c,d,f⟩ := cross src au lo h
      have := unique i c (by omega) f
      omega
  have high : k < x v := by
    by_cases z : v = b
    · rwa [z]
    have vb : v.val < b.val := by omega
    rcases Nat.lt_trichotomy (x v) k with h | h | h
    · obtain ⟨i,c,d,f⟩ := cross src vb h hi
      have := unique i (by omega) d f
      omega
    · have := unique v (by omega) vb h
      omega
    · exact h
  have su := dst u t ut
  have sv := dst t v tv
  rcases Nat.lt_trichotomy (y t) k with h | h | h
  · have := down t v (by omega) (by omega)
    omega
  · exact h
  · have := up u t (by omega) (by omega)
    omega

theorem source_step (src : Admissible k p q x) (dst : Rise y)
    (ed : Edit x y) (lt : p.val < q.val)
    (hp : x p = k) (hq : x q = k) : y p = k ∧ y q = k := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have lo := src.left a rfl
  have hi := src.right b (by simp [b]; omega)
  have un := fun i => src.two p q i (by omega) hp hq
  obtain ⟨v,hv,vq⟩ := witness src.highs
  obtain ⟨u,hu,pu⟩ := witness src.lows
  have av : a.val < v.val := by
    have ne : a ≠ v := fun z => by rw [z] at lo; omega
    have av : a.val = 0 := rfl
    omega
  have ub : u.val < b.val := by
    have ne : u ≠ b := fun z => by rw [z] at hu; omega
    have bv : b.val = n-1 := rfl
    omega
  obtain ⟨i,ai,iv,vi⟩ := cross src.rise av lo hv
  obtain ⟨j,uj,jb,vj⟩ := cross src.rise ub hu hi
  have ip := un i vi
  have jq := un j vj
  constructor
  · apply pin_src src.rise dst (single_move ed).1 (single_move ed).2 lo hv hp (by omega) (by omega)
    intro t _ z w
    have := un t w
    omega
  · apply pin_src src.rise dst (single_move ed).1 (single_move ed).2 hu hi hq (by omega) (by omega)
    intro t z _ w
    have := un t w
    omega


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

theorem Both.cap (o : Both c) : ∀ t, t≤3 → 2≤c t := by
  intro t h
  match t with
  | 0 => exact o.a
  | 1 => exact Nat.le_of_eq o.one.symm
  | 2 => exact Nat.le_of_eq o.two.symm
  | 3 => exact o.b
  | _+4 => omega

theorem Both.mirror (o : Both c) : Both (Local.mirror 3 c) := by
  exact ⟨o.b,o.a,o.two,o.one⟩

theorem Blocks.reverse (t : Blocks x p i q j) :
    Blocks (reflect 3 x) j.rev q.rev i.rev p.rev := by
  obtain ⟨l,a,b,d,r,u,v,g,h⟩ := t
  constructor <;> simp [Fin.val_rev,reflect,u,v,g,h] <;> omega

theorem Tight.reverse (t : Tight c p j) : Tight (mirror 3 c) j.rev p.rev := by
  change j.rev.val+4+c 0≤n ∧ suffix p.rev+4+c 3≤n
  simp only [Tight,suffix,Fin.val_rev] at *
  omega

theorem Joint.reverse (m : Joint c x p j) : Joint (mirror 3 c) (reflect 3 x) j.rev p.rev := by
  obtain ⟨h,i,q,e⟩ := m
  exact ⟨h.reverse,q.rev,i.rev,e.reverse⟩

theorem onlyTwo {r s t : Fin n} (h : mult x 2 ≤ 2) (d : r≠s)
    (a : x r=2) (b : x s=2) (e : x t=2) : t=r ∨ t=s := by
  apply Classical.byContradiction
  intro ne
  have lt := tally_lt (p:=fun u => u=r ∨ u=s) (q:=fun u => x u=2)
    (by rintro u (rfl|rfl) <;> assumption) t e ne
  rw [tally_insert _ _ (by omega),(tally_size (fun u => u=s)).unique (singleton _)] at lt
  unfold mult at h
  omega

theorem n1 (o : Both c) (v : Vertex 3 c x) : mult x 1≤2 :=
  Nat.le_trans (v.fits 1 (by decide)) (Nat.le_of_eq o.one)

theorem n2 (o : Both c) (v : Vertex 3 c x) : mult x 2≤2 :=
  Nat.le_trans (v.fits 2 (by decide)) (Nat.le_of_eq o.two)

theorem pair_same (o : Both c) (v : Vertex 3 c x) (e : Pair x p q)
    (g : Pair x i j) : i=p ∧ j=q := by
  obtain ⟨a,b,d⟩ := e
  obtain ⟨l,r,s⟩ := g
  have ne : p≠q := by omega
  have := only_two (n1 o v) ne b d r
  have := only_two (n1 o v) ne b d s
  omega

theorem Blocks.pair (h : Blocks x p i q j) : Pair x p q :=
  ⟨by have := h.pi;have := h.gap;omega,h.xp,h.xq⟩

theorem jam_reflect (e : Jam x 2) : Jam (reflect 3 x) 1 := by
  obtain ⟨⟨u,v,l,b,d,f⟩,a,t,h,k,g⟩ := e
  refine ⟨⟨v.rev,u.rev,by simp only [Fin.val_rev];omega,by simp [reflect,d],
    by simp [reflect,b],?_⟩,t.rev,a.rev,by simp only [Fin.val_rev];omega,?_,?_⟩
  · intro i e
    unfold reflect at e
    have := f i.rev (by omega)
    rcases this with eq|eq <;> rw [←eq,Fin.rev_rev] <;> simp
  · simp only [reflect,Fin.rev_rev];omega
  simp only [reflect,Fin.rev_rev];omega

theorem next_two (v : Vertex 3 c x) (h : Pair x p q)
    (un : ∀ t, x t=1 → t=p ∨ t=q)
    (r : Fin n) (hr : p.val<r.val) (rq : r.val<q.val) (big : 1<x r) :
    ∃ i j : Fin n, i.val=p.val+1 ∧ i.val≤r.val ∧ j.val=q.val+1 ∧
      j.val+1<n ∧ x i=2 ∧ x j=2 := by
  obtain ⟨_,a,b⟩ := h
  let e : Fin n := ⟨n-1,by omega⟩
  have en : e.val+1=n := by simp [e];omega
  have xe := v.slice.last e en
  have bd := reach_bound v.slice q e (by omega)
  let i : Fin n := ⟨p.val+1,by omega⟩
  let j : Fin n := ⟨q.val+1,by omega⟩
  have pi : i.val=p.val+1 := rfl
  have qj : j.val=q.val+1 := rfl
  refine ⟨i,j,pi,by omega,qj,by omega,?_,?_⟩
  · have := v.slice.legal.2 _ _ pi
    have ne : x i≠1 := fun t => by have := un _ t;omega
    by_cases z : x i<1
    · have diff : i≠r := by intro k;rw [k] at z;omega
      obtain ⟨u,l,h,k⟩ := cross v.slice.legal.2 (by omega) z big
      have := un u k
      omega
    omega
  have := v.slice.legal.2 _ _ qj
  have ne : x j≠1 := fun t => by have := un _ t;omega
  by_cases z : x j<1
  · obtain ⟨u,l,h,k⟩ := cross v.slice.legal.2 (a:=j) (b:=e) (by omega) z (by omega)
    have := un u k
    omega
  omega

theorem shape_one (v : Vertex 3 c x) (h : Jam x 1) :
    ∃ p i q j, Blocks x p i q j := by
  obtain ⟨⟨p,q,l,b,d,f⟩,a,t,h,k,g⟩ := h
  have bounds := drop_bounds v h g k
  let s : Fin n := ⟨0,by omega⟩
  let r : Fin n := ⟨n-1,by omega⟩
  have sr : s.val=0 := rfl
  have rn : r.val+1=n := by simp [r];omega
  have vs := v.slice.legal.1 _ sr
  have vr := v.slice.last _ rn
  obtain ⟨u,l1,l2,h1⟩ := cross v.slice.legal.2 (a:=s) (by omega) (by omega) g
  obtain ⟨w,r1,r2,h2⟩ := cross v.slice.legal.2 (b:=r) (by omega) k (by omega)
  have := f _ h1
  have := f _ h2
  obtain ⟨i,j,e,le,y,lt,a1,a2⟩ := next_two v ⟨l,b,d⟩ f a (by omega) (by omega) g
  exact ⟨p,i,q,j,by omega,e,by omega,y,lt,b,a1,d,a2⟩

theorem has_shape (v : Vertex 3 c x) (h : Jam x 1 ∨ Jam x 2) :
    ∃ p i q j, Blocks x p i q j := by
  rcases h with h|h
  · exact shape_one v h
  obtain ⟨u,b,r,s,g⟩ := shape_one (reversed v) (jam_reflect h)
  have := g.reverse
  rw [twice v.slice] at this
  exact ⟨_,_,_,_,this⟩

theorem first_zero (o : Both c) (v : Vertex 3 c x) (a : Pair x p q)
    {t : Fin n} (l : t.val<p.val) : x t=0 := by
  obtain ⟨f,b,d⟩ := a
  have h := fun i => @only_two n x p q i (n1 o v) (by omega) b d
  by_cases low : x t≤1
  · have := h t;omega
  let u : Fin n := ⟨0,v.nonempty⟩
  have u0 : u.val=0 := rfl
  have := v.slice.legal.1 _ u0
  have ne : u≠t := by intro e;rw [e] at this;omega
  obtain ⟨m,_,a,k⟩ := cross v.slice.legal.2 (k:=1) (a:=u) (b:=t) (by omega)
    (by omega) (by omega)
  have := h m k
  omega

theorem last_three (o : Both c) (v : Vertex 3 c x)
    (h : Blocks x p i q j) {t : Fin n} (l : j.val<t.val) : x t=3 := by
  have a := first_zero o.mirror (reversed v) h.reverse.pair
    (t:=t.rev) (by simp only [Fin.val_rev];omega)
  simp only [reflect,Fin.rev_rev] at a
  have := v.slice.bound t
  omega

theorem center (o : Both c) (v : Vertex 3 c x)
    (h : Blocks x p i q j) {t : Fin n} (a : i.val<t.val) (b : t.val<q.val) :
    x t=0 ∨ x t=3 := by
  obtain ⟨_,pi,_,qj,_,e,f,g,k⟩ := h
  have := @only_two n x p q t (n1 o v) (by omega) e g
  have := @onlyTwo n x i j t (n2 o v) (by omega) f k
  have := v.slice.bound t
  omega

theorem dichotomy (o : Both c) (v : Vertex 3 c x)
    (h : Blocks x p i q j) : Jam x 1 ∨ Jam (reflect 3 x) 1 := by
  have a := h.gap
  let t : Fin n := ⟨i.val+1,by omega⟩
  have e : t.val = i.val+1 := rfl
  obtain ⟨b,d,g,l,r,p1,i2,q1,j2⟩ := h
  rcases center o v (p:=p) (j:=j) ⟨b,d,g,l,r,p1,i2,q1,j2⟩ (t:=t)
      (by omega) (by omega) with u|u
  · exact .inl ⟨⟨p,q,by omega,p1,q1,fun _ => only_two (n1 o v) (by omega) p1 q1⟩,
      i,t,e,by omega,by omega⟩
  right
  apply jam_reflect
  refine ⟨⟨i,j,by omega,i2,j2,fun _ => onlyTwo (n2 o v) (by omega) i2 j2⟩,?_⟩
  let A := fun s : Fin n => t.val<s.val ∧ s.val≤q.val ∧ x s<2
  obtain ⟨s,⟨lt,le,z⟩,small⟩ := Tail.extreme A Fin.val q ⟨by omega,by omega,by omega⟩
  let w : Fin n := ⟨s.val-1,by omega⟩
  have ws : s.val=w.val+1 := by simp [w];omega
  refine ⟨w,s,ws,z,?_⟩
  by_cases eq : w=t
  · rw [eq];omega
  have := @onlyTwo n x i j w (n2 o v) (by omega) i2 j2
  by_cases f : x w<2
  · have := small w ⟨by omega,by omega,f⟩;omega
  omega

end Rook.Local

-- Persist
namespace Rook.Local
open Short Finite Barrier
variable {n : Nat} {x y : Word n} {c : Nat → Nat} {p q i j : Fin n}

theorem transfer_left (o : Both c) (e : Step 3 c x y)
    (h : Blocks x p i q j) (b : Tight c p j) (z : Jam x 1) : Blocks y p i q j := by
  have r := h.pair
  obtain ⟨l,r1,r2⟩ := r
  obtain ⟨u,v,_,ed⟩ := e
  have adm := admissible_at u.slice l r1 r2
    (fun _ => only_two (n1 o u) (by omega) r1 r2) z.2
  obtain ⟨a,d⟩ := source_step adm v.slice.legal.2 ed l r1 r2
  have count := parts y
  have := v.fits 0 (by decide)
  have := n1 o v
  obtain ⟨pos,pi,gap,qj,hi,_⟩ := h
  have big : tally (fun s : Fin n => q.val<s.val)<tally (fun s => 1<y s) := by
    rw [suffix_size]
    have := b.2
    unfold suffix at this
    change suffix q < high y
    unfold suffix
    omega
  obtain ⟨t,tt,k⟩ := witness big
  have l1 : p.val<t.val := by
    by_cases sm : t.val<p.val
    · have := first_zero o v ⟨l,a,d⟩ sm;omega
    have ne : p≠t := by intro f;rw [f] at a;omega
    omega
  have l2 : t.val<q.val := by
    have ne : q≠t := by intro f;rw [f] at d;omega
    omega
  obtain ⟨s,r,sp,_,qr,_,f,g⟩ := next_two v ⟨l,a,d⟩
    (fun _ => only_two (n1 o v) (by omega) a d) t l1 l2 tt
  have si : s=i := by omega
  have rj : r=j := by omega
  exact ⟨pos,pi,gap,qj,hi,a,si ▸ f,d,rj ▸ g⟩

theorem blocks_step (o : Both c) (e : Step 3 c x y)
    (h : Blocks x p i q j) (b : Tight c p j) : Blocks y p i q j := by
  rcases dichotomy o e.1 h with z|z
  · exact transfer_left o e h b z
  have s := (transfer_left o.mirror (reflection_step e) h.reverse b.reverse z).reverse
  simpa only [twice e.2.1.slice,Fin.rev_rev] using s

theorem persistent (o : Both c) (w : Walk (Step 3 c) x y)
    (m : Joint c x p j) : Joint c y p j := by
  induction w with
  | refl => exact m
  | next _ e ih =>
    obtain ⟨b,i,q,h⟩ := ih
    exact ⟨b,i,q,blocks_step o e h b⟩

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

theorem represent (o : Both c) (v : Vertex 3 c x) (h : Blocks x p i q j) :
    ∃ t, Window p i q j t ∧ x=pattern p i q j t := by
  have h' := h
  obtain ⟨lo,pi,gap,qj,hi,xp,xi,xq,xj⟩ := h'
  let A := fun s : Fin n => i.val<s.val ∧ s.val≤q.val ∧ x s<2
  obtain ⟨t,⟨it,tq,z⟩,sm⟩ := Tail.extreme A Fin.val q ⟨by omega,by omega,by omega⟩
  refine ⟨t.val,⟨lo,pi,gap,qj,hi,it,tq⟩,?_⟩
  funext s
  by_cases a : s.val<p.val
  · simp [pattern,a,first_zero o v h.pair a]
  by_cases b : j.val<s.val
  · have k := last_three o v h b
    unfold pattern
    repeat' split
    all_goals omega
  by_cases d : s=p ∨ s=i ∨ s=q ∨ s=j
  · rcases d with rfl|rfl|rfl|rfl <;> unfold pattern <;> repeat' split
    all_goals omega
  have val := center o v h (t:=s) (by omega) (by omega)
  by_cases g : t.val≤s.val
  · have low : x s=0 := by
      by_cases e : s=t
      · rw [e] at val ⊢;omega
      by_cases u : 1<x s
      · have lt : t.val<s.val := by omega
        have zt : x t<1 := by have := center o v h it (by omega);omega
        obtain ⟨r,l,k,f⟩ := cross v.slice.legal.2 lt zt u
        have := center o v h (t:=r) (by omega) (by omega)
        omega
      omega
    simp [pattern,low,g,show s.val<q.val by omega]
  have high : x s=3 := by
    by_cases e : x s<2
    · have := sm s ⟨by omega,by omega,e⟩;omega
    omega
  unfold pattern
  repeat' split
  all_goals omega

theorem pattern_ok {t : Nat} (r : Window p i q j t) :
    Slice 3 (pattern p i q j t) ∧ Blocks (pattern p i q j t) p i q j ∧
    mult (pattern p i q j t) 0=p.val+(q.val-t) ∧
    mult (pattern p i q j t) 1=2 ∧ mult (pattern p i q j t) 2=2 ∧
    mult (pattern p i q j t) 3=suffix j+(t-i.val-1) := by
  obtain ⟨a,b,d,e,g,h,l⟩ := r
  let u := pattern p i q j t
  have on : u p=1 ∧ u i=2 ∧ u q=1 ∧ u j=2 := by
    unfold u pattern
    refine ⟨?_,?_,?_,?_⟩ <;> repeat' split
    all_goals omega
  have bound : ∀ s, u s≤3 := by
    intro s
    unfold u pattern
    repeat' split
    all_goals omega
  refine ⟨⟨⟨?_,?_⟩,bound,?_⟩,⟨a,b,d,e,g,on.1,on.2.1,on.2.2.1,on.2.2.2⟩,?_,?_,?_,?_⟩
  · intro s v
    simp [pattern,show s.val<p.val by omega]
  · intro s k z
    unfold pattern
    repeat' split
    all_goals omega
  · intro s v
    unfold pattern
    repeat' split
    all_goals omega
  · have e1 := tally_add (R:=fun s : Fin n => s.val<q.val)
      (S:=fun s => s.val<t) (T:=fun s => t≤s.val ∧ s.val<q.val)
      (fun _ => by omega) (by intros;omega)
    rw [head_count _ _ (by omega),head_count _ _ (by omega)] at e1
    have e2 := tally_add (R:=fun s => pattern p i q j t s=0)
      (S:=fun s => s.val<p.val) (T:=fun s => t≤s.val ∧ s.val<q.val)
      (by intro s;unfold pattern;repeat' split
          all_goals omega) (by intros;omega)
    rw [head_count _ _ (by omega)] at e2
    unfold mult;omega
  · have eq : (fun s => pattern p i q j t s=1)=(fun s => s=p ∨ s=q) := by
      funext s;apply propext;unfold pattern;repeat' split
      all_goals omega
    rw [mult,eq,tally_insert _ _ (by omega),(tally_size (fun s => s=q)).unique (singleton _)]
  · have eq : (fun s => pattern p i q j t s=2)=(fun s => s=i ∨ s=j) := by
      funext s;apply propext;unfold pattern;repeat' split
      all_goals omega
    rw [mult,eq,tally_insert _ _ (by omega),(tally_size (fun s => s=j)).unique (singleton _)]
  have e1 := tally_add (R:=fun s : Fin n => s.val<t)
    (S:=fun s => s.val<i.val+1) (T:=fun s => i.val<s.val ∧ s.val<t)
    (fun _ => by omega) (by intros;omega)
  rw [head_count _ _ (by omega),head_count _ _ (by omega)] at e1
  have e2 := tally_add (R:=fun s => pattern p i q j t s=3)
    (S:=fun s => j.val<s.val) (T:=fun s => i.val<s.val ∧ s.val<t)
    (by intro s;unfold pattern;repeat' split
        all_goals omega) (by intros;omega)
  rw [suffix_size] at e2
  unfold mult;omega

end Rook.Local

-- Window
namespace Rook.Local
open Short Finite
variable {n a b : Nat} {x y : Word n} {c : Nat → Nat} {p q i j : Fin n}

def Feasible (c : Nat → Nat) (p i q j : Fin n) (a : Nat) :=
  Window p i q j a ∧ p.val+(q.val-a) ≤ c 0 ∧ suffix j+(a-i.val-1) ≤ c 3

theorem valid_pat (o : Both c) (w : Window p i q j a) :
    Vertex 3 c (pattern p i q j a) ↔ Feasible c p i q j a := by
  obtain ⟨s,_,z,e,f,g⟩ := pattern_ok w
  constructor
  · intro v
    exact ⟨w,z ▸ v.fits 0 (by decide),g ▸ v.fits 3 (by decide)⟩
  rintro ⟨_,u,t⟩
  refine ⟨by omega,s,?_⟩
  intro k l
  match k with
  | 0 => rw [z];exact u
  | 1 => rw [e,o.one];omega
  | 2 => rw [f,o.two];omega
  | 3 => rw [g];exact t
  | _+4 => omega

theorem shift_right (o : Both c) (h : Feasible c p i q j a)
    (r : Feasible c p i q j (a+1)) :
    Step 3 c (pattern p i q j a) (pattern p i q j (a+1)) := by
  have w := (valid_pat o h.1).mpr h
  have z := (valid_pat o r.1).mpr r
  obtain ⟨⟨l,m,n',d,e,f,g⟩,_⟩ := h
  have := r.1.right
  let u : Fin n := ⟨a,by omega⟩
  have ua : u.val=a := rfl
  refine ⟨w,z,?_,.inr ⟨u,?_⟩⟩
  · intro eq
    have v := congrFun eq u
    unfold pattern at v
    repeat' split at v
    all_goals omega
  intro t ne
  unfold pattern
  repeat' split
  all_goals omega

theorem right_walk (o : Both c) (h : Feasible c p i q j a)
    (r : Feasible c p i q j b) (l : a ≤ b) :
    Walk (Step 3 c) (pattern p i q j a) (pattern p i q j b) := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a;exact .refl
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e];exact .refl
    have z : Feasible c p i q j b := by
      obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7⟩,u,t⟩ := h
      obtain ⟨⟨_,_,_,_,_,_,b7⟩,u',t'⟩ := r
      exact ⟨⟨a1,a2,a3,a4,a5,by omega,by omega⟩,by omega,by omega⟩
    exact (ih z (by omega)).next (shift_right o z r)

theorem blocks_walk (o : Both c) (v : Vertex 3 c x) (w : Vertex 3 c y)
    (h : Blocks x p i q j) (g : Blocks y p i q j) : Walk (Step 3 c) x y := by
  obtain ⟨a,f,rfl⟩ := represent o v h
  obtain ⟨b,d,rfl⟩ := represent o w g
  have h := (valid_pat o f).mp v
  have r := (valid_pat o d).mp w
  rcases Nat.le_total a b with e|e
  · exact right_walk o h r e
  exact rev (right_walk o r h e)

theorem joint_walk (o : Both c) (v : Vertex 3 c x) (w : Vertex 3 c y)
    (h : Joint c x p j) (g : Joint c y p j) : Walk (Step 3 c) x y := by
  obtain ⟨_,i,q,r⟩ := h
  obtain ⟨_,a,b,t⟩ := g
  have : i=a := by have := r.pi;have := t.pi;omega
  have : q=b := by have := r.qj;have := t.qj;omega
  subst a;subst b
  exact blocks_walk o v w r t

theorem exit_right (o : Both c) (v : Vertex 3 c x) (t : Blocks x p i q j)
    (fail : n<suffix j+4+c 0) :
    ∃ y, Vertex 3 c y ∧ Walk (Step 3 c) x y ∧ Increasing y := by
  obtain ⟨a,r,rfl⟩ := represent o v t
  obtain ⟨_,_,u⟩ := (valid_pat o r).mp v
  obtain ⟨lo,pi,gap,qj,hi,_,_⟩ := r
  unfold suffix at fail
  have f : Window p i q j (i.val+1) := ⟨lo,pi,gap,qj,hi,by omega,by omega⟩
  let z := pattern p i q j (i.val+1)
  have vz : Vertex 3 c z := (valid_pat o f).mpr ⟨f,by omega,by omega⟩
  obtain ⟨_,b,c0,_,c2,_⟩ := pattern_ok f
  have w := blocks_walk o v vz t b
  let y := Tail.put z i 0
  have h : y i=0 := by simp [y,Tail.put]
  have e : ∀ k, k≠i → y k=z k := fun k ne => by simp [y,Tail.put,ne]
  have vy : Vertex 3 c y := by
    apply change_at vz i 0 (by unfold z;omega) (by omega) (by omega) (by omega)
    · intros;omega
    intro k l
    simp [z,pattern,l,show i.val+1<q.val by omega]
  have p2 : z i=2 := b.xi
  have step : Step 3 c z y := ⟨vz,vy,fun g => by have := congrFun g i;omega,.inr ⟨i,e⟩⟩
  have lt : mult y 2<mult z 2 := by
    apply tally_lt _ i p2 (by omega)
    intro k q
    by_cases d : k=i
    · subst k;omega
    rwa [e k d] at q
  have clear : Unblocked y c := by
    intro k jam
    have bound := interior vy jam
    have split : Jam y 1 ∨ Jam y 2 := by
      rcases show k=1 ∨ k=2 by omega with rfl|rfl
      · exact .inl jam
      exact .inr jam
    obtain ⟨s,u,t,r,b⟩ := has_shape vy split
    obtain ⟨a,f,eq⟩ := represent o vy b
    have count := (pattern_ok f).2.2.2.2.1
    rw [eq] at lt
    unfold z at lt
    omega
  obtain ⟨u,g,a',s⟩ := sortable vy (by omega) clear
  exact ⟨u,g,(w.next step).join a',s⟩

theorem joint_escape (o : Both c) (v : Vertex 3 c x)
    (empty : ∀ p j, ¬Joint c x p j) :
    ∃ y, Vertex 3 c y ∧ Walk (Step 3 c) x y ∧ Increasing y := by
  by_cases e : Jam x 1 ∨ Jam x 2
  · obtain ⟨p,i,q,j,h⟩ := has_shape v e
    by_cases f : n<suffix j+4+c 0
    · exact exit_right o v h f
    have g : n<p.val+4+c 3 :=
      Nat.lt_of_not_le (fun u => empty _ _ ⟨⟨u,by omega⟩,i,q,h⟩)
    have u : n<suffix p.rev+4+mirror 3 c 0 := by
      change n<suffix p.rev+4+c 3
      rw [suffix,Fin.val_rev];omega
    obtain ⟨y,w,r,s⟩ := exit_right o.mirror (reversed v) h.reverse u
    have a := reflection_walk r
    have b := reversed w
    rw [mirror_twice,twice v.slice] at a
    rw [mirror_twice] at b
    refine ⟨_,b,a,?_⟩
    intro i j l
    have := s j.rev i.rev (by rw [Fin.val_rev,Fin.val_rev];omega)
    unfold reflect;omega
  apply sortable v (by omega)
  intro k h
  have := interior v h
  rcases show k=1 ∨ k=2 by omega with rfl|rfl
  · exact False.elim (e (.inl h))
  exact False.elim (e (.inr h))

theorem joint_iff (o : Both c) (v : Vertex 3 c x) (w : Vertex 3 c y) :
    Walk (Step 3 c) x y ↔ ∀ p j, Joint c x p j ↔ Joint c y p j := by
  refine ⟨fun r _ _ => ⟨persistent o r,persistent o (rev r)⟩,?_⟩
  intro e
  by_cases m : ∃ p j, Joint c x p j
  · obtain ⟨p,j,r⟩ := m
    exact joint_walk o v w r ((e p j).mp r)
  obtain ⟨u,d,f,t⟩ := joint_escape o v (fun p j h => m ⟨p,j,h⟩)
  obtain ⟨z,g,r,k⟩ := joint_escape o w (fun p j h => m ⟨p,j,(e p j).mpr h⟩)
  exact f.join ((ordered_connected o.cap d t g k).join (rev r))

end Rook.Local

-- JointCount
namespace Rook.Local
open Short Finite
variable {n h : Nat} {x y : Word n} {c : Nat → Nat} {p i q j : Fin n}

def Extra (c : Nat → Nat) (n : Nat) (z : Nat × Nat) :=
  ∃ (x : Word n) (p j : Fin n), Vertex 3 c x ∧ Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2

def Rect (c : Nat → Nat) (h : Nat) (z : Nat × Nat) :=
  (1≤z.1 ∧ z.1+h≤c 0) ∧ (1≤z.2 ∧ z.2+h≤c 3)

theorem pair_unique (o : Both c) (v : Vertex 3 c x)
    {a b : Fin n} (g : Joint c x p j) (t : Joint c x a b) : p=a ∧ j=b := by
  obtain ⟨_,i,q,w⟩ := g
  obtain ⟨_,r,s,y⟩ := t
  obtain ⟨d,e⟩ := pair_same o v y.pair w.pair
  have := y.qj
  have := w.qj
  omega

theorem feasible_zero (eq : n+h=c 0+4+c 3) (b : Tight c p j)
    (l : 0<p.val) (pi : i.val=p.val+1) (gap : i.val+1<q.val)
    (qj : j.val=q.val+1) (r : j.val+1<n) :
    Feasible c p i q j (q.val+p.val-c 0) := by
  unfold Tight suffix at b
  unfold Feasible suffix
  exact ⟨⟨l,pi,gap,qj,r,by omega,by omega⟩,by omega,by omega⟩

theorem extra_iff (o : Both c) (eq : n+h=c 0+4+c 3) (z : Nat × Nat) :
    Extra c n z ↔ Rect c h z ∧ (h=0 → z ≠ (c 0,c 3)) := by
  constructor
  · rintro ⟨x,p,j,_,⟨f,i,q,b⟩,p1,q1⟩
    obtain ⟨l,pi,gap,qj,r,_⟩ := b
    unfold Tight suffix at f
    unfold suffix at q1
    refine ⟨by unfold Rect;omega,?_⟩
    rintro h0 rfl
    simp only at p1 q1
    omega
  rintro ⟨u,k⟩
  unfold Rect at u
  have size : z.1+4+z.2<n := by
    by_cases e : h=0
    · have := k e
      by_cases f : z.1=c 0 ∧ z.2=c 3
      · exact False.elim (this (Prod.ext f.1 f.2))
      omega
    omega
  let p : Fin n := ⟨z.1,by omega⟩
  let i : Fin n := ⟨z.1+1,by omega⟩
  let q : Fin n := ⟨n-2-z.2,by omega⟩
  let j : Fin n := ⟨n-1-z.2,by omega⟩
  have l : p.val=z.1 := rfl
  have r : suffix j=z.2 := by simp [suffix,j];omega
  have f : Tight c p j := by unfold Tight;omega
  have g : j.val=q.val+1 := by simp [q,j];omega
  have tj : j.val+1+z.2=n := by simp [j];omega
  have pi : i.val=p.val+1 := rfl
  have ft := feasible_zero eq f (by omega) pi (by omega) g (by omega)
  exact ⟨_,p,j,(valid_pat o ft.1).mpr ft,⟨f,i,q,(pattern_ok ft.1).2.1⟩,l,r⟩

theorem rect_count (c : Nat → Nat) (h : Nat) :
    Size (Rect c h) ((c 0-h)*(c 3-h)) := by
  have p := (interval 1 (c 0+1) h).prod (interval 1 (c 3+1) h)
  simp only [Nat.add_sub_cancel] at p
  apply p.congr
  intro z
  unfold Rect
  omega

theorem remove_one {α : Type} {P : α → Prop} {m : Nat} (z : α)
    (p : Size P m) (h : P z) : Size (fun x => P x ∧ x≠z) (m-1) := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := p
  obtain ⟨r,f⟩ := sublist (fun a => a≠z) l
  have s : Size (fun a => P a ∧ a≠z) r.length := ⟨r,by simpa only [mem] using f,rfl⟩
  have e : Size P (1+r.length) := by
    apply (union (singleton z) s (by rintro _ rfl ⟨_,ne⟩;contradiction)).congr
    intro a
    by_cases eq : a=z <;> simp [eq,h]
  have g := e.unique ⟨l,⟨nd,mem⟩,rfl⟩
  rwa [show l.length-1=r.length by omega]

theorem extra_count (o : Both c) (eq : n+h=c 0+4+c 3) :
    Size (Extra c n) ((c 0-h)*(c 3-h) - if h=0 then 1 else 0) := by
  by_cases e : h=0
  · subst h
    have r := remove_one (c 0,c 3) (rect_count c 0)
      (by unfold Rect;simp only [Nat.add_zero];have := o.a;have := o.b;omega)
    apply r.congr
    intro z
    simp [extra_iff o eq]
  simp only [e,ite_false,Nat.sub_zero]
  apply (rect_count c h).congr
  intro z
  simp [extra_iff o eq,e]

theorem regular (x : Word n) (s : Increasing x) :
    ∀ p j, ¬ Joint c x p j := by
  rintro p j ⟨_,i,q,t⟩
  have := t.gap
  have := t.xi
  have := t.xq
  have := s i q (by omega)
  omega

theorem joint_size (o : Both c) (eq : n+h=c 0+4+c 3) (lo : 4≤n) :
    Size (fun a : Option (Nat × Nat) => ∃ (x : Word n), Vertex 3 c x ∧
      match a with
      | none => ∀ p j, ¬Joint c x p j
      | some z => ∃ p j, Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2)
      (1 + ((c 0-h)*(c 3-h) - if h=0 then 1 else 0)) := by
  have hi : n≤total c (3+1) := by simp [total,o.one,o.two];omega
  obtain ⟨z,v,s⟩ := sorted_exists (M:=3) (c:=c) (fun i e => Nat.le_trans (by decide) (o.cap i e)) lo hi
  have g := (extra_count o eq).image some (by simp)
  apply (union (singleton none) g (by rintro _ rfl ⟨_,_,h⟩;contradiction)).congr
  intro a
  constructor
  · rintro (rfl|⟨b,⟨x,p,j,w,h,e,f⟩,rfl⟩)
    · exact ⟨z,v,regular z s⟩
    exact ⟨x,w,p,j,h,e,f⟩
  rintro ⟨x,w,g⟩
  cases a with
  | none => exact .inl rfl
  | some a =>
    obtain ⟨p,j,h,e,f⟩ := g
    exact .inr ⟨a,⟨x,p,j,w,h,e,f⟩,rfl⟩

theorem window_count (o : Both c) (eq : n+h=c 0+4+c 3)
    (v : Vertex 3 c x) (m : Joint c x p j) :
    Size (fun y => Vertex 3 c y ∧ Walk (Step 3 c) x y) (h+1) := by
  obtain ⟨tight,i,q,b⟩ := m
  have m : Joint c x p j := ⟨tight,i,q,b⟩
  obtain ⟨l,pi,gap,qj,r,_⟩ := b
  have fit : ∀ k, Feasible c p i q j k ↔
      q.val+p.val-c 0 ≤ k ∧ k ≤ q.val+p.val-c 0+h := by
    intro k
    unfold Tight suffix at tight
    unfold Feasible suffix
    constructor
    · rintro ⟨⟨_,_,_,_,_,u,t⟩,d,e⟩;omega
    intro g
    exact ⟨⟨l,pi,gap,qj,r,by omega,by omega⟩,by omega,by omega⟩
  have list : Size (Feasible c p i q j) (h+1) := by
    refine ⟨List.range' (q.val+p.val-c 0) (h+1),⟨List.nodup_range' _ (by simp),?_⟩,
      List.length_range'⟩
    intro k
    rw [fit,List.mem_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨a,g,rfl⟩;omega
    intro e
    exact ⟨k-(q.val+p.val-c 0),by omega,by omega⟩
  apply (list.image (pattern p i q j) (by
    intro a ha b hb e
    have s := (pattern_ok ha.1).2.2.1
    have t := (pattern_ok hb.1).2.2.1
    rw [e] at s
    have := ha.1.right
    have := hb.1.right
    omega)).congr
  intro y
  constructor
  · rintro ⟨a,f,rfl⟩
    have w := (valid_pat o f.1).mpr f
    exact ⟨w,joint_walk o v w m ⟨tight,i,q,(pattern_ok f.1).2.1⟩⟩
  rintro ⟨w,e⟩
  obtain ⟨_,a,b,t⟩ := persistent o e m
  have := t.pi
  have := t.qj
  have : a=i := by omega
  have : b=q := by omega
  subst a;subst b
  obtain ⟨k,f,rfl⟩ := represent o w t
  exact ⟨k,(valid_pat o f).mp w,rfl⟩

end Rook.Local

-- JointWeight
namespace Rook.Local
open Short Finite
variable {n h : Nat} {x y : Word n} {c : Nat → Nat} {p j : Fin n}

noncomputable def usedTail (M : Nat) (c : Nat → Nat) (x : Word n) : List Nat :=
  (List.range (M+1)).map fun i => c i - mult x i

noncomputable def weight (M : Nat) (c : Nat → Nat) (x : Word n) :=
  Tiles.tailWeight 0 (usedTail M c x)

theorem choose_self (m : Nat) : choose m m=1 := by
  have zero : ∀ i k, i<k → choose i k=0 := by
    intro i
    induction i with
    | zero => intro k h;simp [choose,show k≠0 by omega]
    | succ i ih =>
      intro k h
      cases k with
      | zero => omega
      | succ k => rw [choose,ih _ (by omega),ih _ (by omega)]
  induction m with
  | zero => rfl
  | succ m ih => rw [choose,ih,zero _ _ (by omega)]

theorem choose_zero (m : Nat) : choose m 0=1 := by cases m <;> rfl

theorem joint_unit (o : Both c) (v : Vertex 3 c x) (m : Joint c x p j) :
    weight 3 c x=1 := by
  obtain ⟨_,i,q,b⟩ := m
  obtain ⟨k,w,rfl⟩ := represent o v b
  obtain ⟨_,_,_,u,g,_⟩ := pattern_ok w
  rw [weight,usedTail,show List.range (3+1)=[0,1,2,3] by rfl]
  simp only [List.map_cons,List.map_nil,o.one,o.two,u,g,Nat.sub_self,
    Tiles.tailWeight,Nat.zero_add,Nat.add_zero,choose_self,choose_zero,Nat.one_mul]

theorem joint_weight (o : Both c) (eq : n+h=c 0+4+c 3)
    (v : Vertex 3 c x) (m : Joint c x p j) :
    Total (fun y => Vertex 3 c y ∧ Walk (Step 3 c) x y) (weight 3 c) (h+1) := by
  obtain ⟨l,r,e⟩ := window_count o eq v m
  refine ⟨l,r,?_⟩
  have one : l.map (weight 3 c) = l.map (fun _ => 1) := by
    apply List.map_congr_left
    intro t ht
    have z := (r.2 t).mp ht
    exact joint_unit o z.1 (persistent o z.2 m)
  rw [one,←e]
  clear one r e
  induction l <;> simp_all only [List.map_nil,List.sum_nil,List.length_nil,List.map_cons,
    List.sum_cons,List.length_cons,Nat.add_comm]

end Rook.Local

-- Vandermonde
namespace Rook.Local
open Finite

theorem choose_above {i j : Nat} (lt : i<j) : choose i j=0 := by
  induction i generalizing j with
  | zero => simp [choose,show j≠0 by omega]
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => rw [choose,ih (by omega),ih (by omega)]

theorem choose_sym (a b : Nat) (le : b≤a) : choose a b=choose a (a-b) := by
  induction a generalizing b with
  | zero => rw [show b=0 by omega]
  | succ a ih =>
    cases b with
    | zero => simp [choose_zero,choose_self]
    | succ b =>
      by_cases e : a=b
      · subst b
        rw [Nat.sub_self,choose_self,choose_zero]
      rw [show a+1-(b+1)=a-(b+1)+1 by omega,choose,choose,
        ih b (by omega),ih (b+1) (by omega),show a-b=a-(b+1)+1 by omega,Nat.add_comm]

def conv (a b k : Nat) :=
  ((List.range (k+1)).map fun i => choose a i * choose b (k-i)).sum

theorem plus_sum {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun i => f i + g i)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem first_row (a b k : Nat) : conv a b (k+1) = choose b (k+1) +
    ((List.range (k+1)).map fun i => choose a (i+1) * choose b (k-i)).sum := by
  unfold conv
  rw [List.range_succ_eq_map]
  simp [List.map_map,Function.comp_def,choose_zero]

theorem vandermonde (a b k : Nat) : conv a b k = choose (a+b) k := by
  induction a generalizing k with
  | zero =>
    cases k with
    | zero => simp [conv,choose_zero]
    | succ k =>
      rw [first_row]
      have zero : ∀ l : List Nat, (l.map fun i => choose 0 (i+1) * choose b (k-i)).sum=0 := by
        intro l;induction l <;> simp_all [choose]
      rw [zero,Nat.add_zero,Nat.zero_add]
  | succ a ih =>
    cases k with
    | zero => simp [conv,choose_zero]
    | succ k =>
      rw [first_row,Nat.succ_add,show choose (a+b+1) (k+1)=choose (a+b) k+choose (a+b) (k+1) by rw [choose]]
      rw [←ih k,←ih (k+1),first_row a b k]
      have e : ∀ i, choose (a+1) (i+1)*choose b (k-i) =
          choose a i*choose b (k-i) + choose a (i+1)*choose b (k-i) :=
        fun i => by rw [choose,Nat.add_mul]
      simp only [e]
      rw [plus_sum (fun i => choose a i*choose b (k-i))
        (fun i => choose a (i+1)*choose b (k-i))]
      unfold conv
      omega

end Rook.Local

-- Shade
namespace Rook.Local
open Short Finite
variable {n M h a t : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}

def gray (x : Word n) : Word n := fun i => min 2 (x i)
def palette (M : Nat) (c : Nat → Nat) := fun i => if i=2 then budget M c else c i

theorem grays (o : One M c) (v : Vertex M c x) :
    Vertex 2 (palette M c) (gray x) := by
  refine ⟨v.nonempty,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro i h;simp [gray,v.slice.legal.1 _ h]
  · intro i j h;have := v.slice.legal.2 i j h;unfold gray;omega
  · intro i;exact Nat.min_le_left _ _
  · intro i e;rw [gray,v.slice.last i e];have := o.low;omega
  intro k e
  by_cases f : k=2
  · subst k
    rw [mult,show (fun i => gray x i=2)=(fun i => 1<x i) from
      funext fun i => propext (by unfold gray;omega)]
    exact (space o v).1
  rw [mult,show (fun i => gray x i=k)=(fun i => x i=k) from
    funext fun i => propext (by unfold gray;omega)]
  simp only [palette,f,ite_false]
  exact v.fits _ (by have := o.low;omega)

theorem gray_low {k : Nat} (l : k<2) (e : gray x=y) :
    mult x k=mult y k := by
  subst y
  exact congrArg tally (funext (fun i => propext (by unfold gray;omega)))

theorem palette_ok (o : One M c) : One 2 (palette M c) := by
  have cap := o.cap
  refine ⟨by decide,by decide,?_,o.two,by omega⟩
  intro i l
  unfold palette
  have := o.low
  have := cap i (by omega)
  have := cap 2 (by omega)
  unfold budget
  split <;> try split
  all_goals omega

theorem mark_one (o : One M c) (v : Vertex M c x)
    (m : Mark M c x p q) : mult x 1=2 :=
  two_used (jam_at m.2.1 m.2.2.1 m.2.2.2 (admissible o v m.1))

theorem deficit (o : One M c) (v : Vertex M c x) (m : Mark M c x p q)
    (eq : n+h=c 0+2+budget M c) : c 0-mult x 0≤h := by
  have := parts x
  have := mark_one o v m
  have := (space o v).1
  omega

theorem row_frame (f : Fixed M c p q) (eq : n+h=c 0+2+budget M c)
    (l : 0<p.val) (r : q.val+1<n) (ha : a≤h) :
    Frame p q (q.val+p.val-c 0+a) := by
  unfold Fixed suffix at f
  constructor <;> omega

theorem row_gray (o : One M c) (v : Vertex M c x) (m : Mark M c x p q)
    (eq : n+h=c 0+2+budget M c) (u : c 0-mult x 0=a) :
    gray x=mask p q (q.val+p.val-c 0+a) := by
  have l : 0<p.val := by
    by_cases b : p.val=0
    · have := v.slice.legal.1 p b;have := m.2.2.1;omega
    omega
  have r : q.val+1<n := by
    by_cases b : q.val+1=n
    · have := v.slice.last q b;have := m.2.2.2;have := o.low;omega
    omega
  have ha := deficit o v m eq
  let t := q.val+p.val-c 0+a
  have f : Frame p q t := row_frame m.1 eq l r (by omega)
  obtain ⟨sl,b,z,d⟩ := shape f
  have w := grays o v
  have cap := v.fits 0 (by omega)
  have left := m.1
  unfold Fixed suffix at left
  have g : mult (mask p q t) 0=mult (gray x) 0 := by
    have e := gray_low (x:=x) (k:=0) (by decide) rfl
    unfold t at *
    omega
  have m2 : mult (gray x) 1=2 :=
    (gray_low (x:=x) (k:=1) (by decide) rfl).symm.trans (mark_one o v m)
  have h2 : mult (mask p q t) 2=mult (gray x) 2 := by
    have e : ∀ u : Word n, Slice 2 u → mult u 0 + mult u 1 + mult u 2=n := by
      intro y s
      have eq : mult y 2=high y := congrArg tally
        (funext fun i => propext (by have := s.bound i;omega))
      rw [eq];exact parts y
    have := e _ sl
    have := e _ w.slice
    omega
  have v2 : Vertex 2 (palette M c) (mask p q t) := by
    refine ⟨w.nonempty,sl,?_⟩
    intro i e
    match i with
    | 0 => rw [g];exact w.fits 0 (by decide)
    | 1 => rw [d,←m2];exact w.fits 1 (by decide)
    | 2 => rw [h2];exact w.fits 2 (by decide)
    | _+3 => omega
  have pair : Pair (gray x) p q := by
    exact ⟨m.2.1,by simp [gray,m.2.2.1],by simp [gray,m.2.2.2]⟩
  funext i
  change gray x i=mask p q t i
  have := zero_sub (palette_ok o) v2 w b pair (Nat.le_of_eq g.symm) i
  have := zero_sub (palette_ok o) w v2 pair b (Nat.le_of_eq g) i
  have k := @only_two n (gray x) p q i (by omega) (by have := pair.1;omega) pair.2.1 pair.2.2
  have k' := @only_two n (mask p q t) p q i (by omega) (by have := pair.1;omega) b.2.1 b.2.2
  have := sl.bound i
  have := w.slice.bound i
  by_cases e : i=p
  · subst i;exact pair.2.1.trans b.2.1.symm
  by_cases e' : i=q
  · subst i;exact pair.2.2.trans b.2.2.symm
  omega

end Rook.Local

-- Paint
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

theorem free_count (s : Support u i j r) : high u = 1+(1+(1+tally (free3 u i j r))) := by
  have f := s.sl.last _ s.end3
  have a : 1<u i := by rw [s.pi];omega
  have b : 1<u j ∧ j≠i := ⟨by rw [s.qj];omega,s.d.symm⟩
  have c : (1<u r ∧ r≠i) ∧ r≠j := ⟨⟨by omega,s.e.symm⟩,s.f.symm⟩
  unfold high
  rw [remove_slot i a,remove_slot j b,remove_slot r c]
  rfl

theorem positions (f : Frame p q t) (l : 2≤suffix q) :
    ∃ i j r, Support (mask p q t) i j r := by
  obtain ⟨s,b,_,m⟩ := shape f
  obtain ⟨h,a,k,e⟩ := f
  unfold suffix at l
  let i : Fin n := ⟨p.val+1,by omega⟩
  let j : Fin n := ⟨q.val+1,by omega⟩
  let r : Fin n := ⟨n-1,by omega⟩
  have pi : i.val=p.val+1 := rfl
  have qj : j.val=q.val+1 := rfl
  have rn : r.val+1=n := by simp [r];omega
  refine ⟨i,j,r,s,by omega,by omega,by omega,?_,?_,rn,?_,?_⟩
  · unfold mask;repeat' split
    all_goals omega
  · unfold mask;repeat' split
    all_goals omega
  · intro u v uv hu
    have := only_two (Nat.le_of_eq m) (by omega) b.2.1 b.2.2 hu
    omega
  rintro u (rfl|rfl)
  · exact ⟨p,pi,b.2.1⟩
  exact ⟨q,qj,b.2.2⟩

noncomputable def paint (u : Word n) (r : Fin n) (T : Fin n → Prop) : Word n := by
  classical
  exact fun a => if a=r ∨ T a then 3 else u a

def chosen (y : Word n) (r : Fin n) := fun a => y a=3 ∧ a≠r

theorem painted (s : Support u i j r) {T : Fin n → Prop}
    (f : SubsetOfSize (free3 u i j r) k T) :
    Slice 3 (paint u r T) ∧ gray (paint u r T)=u ∧ mult (paint u r T) 3=k+1 ∧
    chosen (paint u r T) r=T := by
  classical
  let y := paint u r T
  have e : ∀ a, y a=3 ↔ a=r ∨ T a := by
    intro a
    have := s.sl.bound a
    by_cases g : a=r <;> simp [y,paint,g,show u a≠3 by omega]
  have mix : ∀ a, y a=u a ∨ y a=3 ∧ u a=2 ∧ a≠i ∧ a≠j := by
    intro a
    by_cases g : a=r ∨ T a
    · refine .inr ⟨(e a).mpr g,?_⟩
      rcases g with g|g
      · subst a;exact ⟨s.sl.last _ s.end3,s.e.symm,s.f.symm⟩
      obtain ⟨⟨⟨v,l⟩,m⟩,_⟩ := f.1 a g
      exact ⟨by have := s.sl.bound a;omega,l,m⟩
    exact .inl (by simp [y,paint,g])
  change Slice 3 y ∧ gray y=u ∧ mult y 3=k+1 ∧ chosen y r=T
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,?_,?_⟩
  · intro a h
    have := s.sl.legal.1 a h
    have := mix a
    omega
  · intro a b h
    have := mix a
    have := mix b
    have := s.sl.legal.2 _ _ h
    have := s.must _ _ h
    omega
  · intro a
    have := s.sl.bound a
    have := mix a
    omega
  · intro a h
    exact (e a).mpr (.inl (by have := s.end3;omega))
  · funext a
    have := s.sl.bound a
    have := mix a
    unfold gray;omega
  · rw [mult,show (fun a => y a=3)=(fun a => a=r ∨ T a) from
      funext (fun a => propext (e a)),tally_insert _ _ (fun h => (f.1 r h).2 rfl),f.2,Nat.add_comm]
  funext a
  apply propext
  rw [chosen,e]
  have : T a → a≠r := fun h => (f.1 a h).2
  grind

theorem unpaint (s : Support u i j r) (w : Slice 3 y) (eq : gray y=u)
    (m : mult y 3=k+1) :
    SubsetOfSize (free3 u i j r) k (chosen y r) ∧ paint u r (chosen y r)=y := by
  classical
  have hr := w.last r s.end3
  have map : ∀ a, u a = min 2 (y a) := fun a => congrFun eq.symm a
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro a ⟨e,l⟩
    have ne : ¬ (a=i ∨ a=j) := by
      intro h
      obtain ⟨b,g,f⟩ := s.prev a h
      have := w.legal.2 _ _ g
      have := map b
      omega
    exact ⟨⟨⟨by rw [map,e];decide,by omega⟩,by omega⟩,l⟩
  · have e := remove_slot (A:=fun a => y a=3) r hr
    unfold mult at m
    unfold chosen
    omega
  funext a
  have := w.bound a
  have := map a
  by_cases h : a=r
  · subst a;simp [paint,hr]
  simp only [paint,chosen,h,false_or]
  split <;> omega

theorem fillings (s : Support u i j r) (k : Nat) :
    Size (fun y => Slice 3 y ∧ gray y=u ∧ mult y 3=k+1)
      (choose (high u-3) k) := by
  rw [free_count s,show 1+(1+(1+tally (free3 u i j r)))-3=tally (free3 u i j r) by omega]
  apply (subsets _ _).bij (paint u r) (fun y => chosen y r)
  · intro T h
    obtain ⟨w,e,m,_⟩ := painted s h
    exact ⟨w,e,m⟩
  · rintro y ⟨w,e,m⟩;exact (unpaint s w e m).1
  · intro T h;exact (painted s h).2.2.2
  rintro y ⟨w,e,m⟩;exact (unpaint s w e m).2

end Rook.Local

-- Row
namespace Rook.Local
open Finite Short
variable {n M a h t : Nat} {x y : Word n} {c : Nat → Nat} {p q : Fin n}

def Row (M : Nat) (c : Nat → Nat) (p q : Fin n) (a : Nat) (x : Word n) :=
  Vertex M c x ∧ Mark M c x p q ∧ c 0 - mult x 0=a

theorem row_info (o : One M c) (eq : n+h=c 0+2+budget M c)
    (v : Vertex M c x) (m : Mark M c x p q) (ha : a≤h) :
    Frame p q (q.val+p.val-c 0+a) ∧ M-1≤suffix q ∧
    mult (mask p q (q.val+p.val-c 0+a)) 0=c 0-a ∧
    high (mask p q (q.val+p.val-c 0+a))=budget M c-(h-a) ∧ h<c 0 := by
  have b := (exceptional_iff o eq (p.val,suffix q)).mp ⟨x,p,q,v,m,rfl,rfl⟩
  simp only at b
  have f := row_frame m.1 eq b.1.1 (by have := o.low;unfold suffix at b;omega) ha
  have g := m.1
  unfold Fixed suffix at g
  obtain ⟨_,_,r,s⟩ := shape f
  have := parts (mask p q (q.val+p.val-c 0+a))
  exact ⟨f,b.2.1,by omega,by omega,by omega⟩

theorem low_weight (o : One 2 c) (v : Vertex 2 c x) (m : Mark 2 c x p q) :
    weight 2 c x=1 := by
  have r := mark_one o v m
  rw [weight,usedTail,show List.range (2+1)=[0,1,2] by rfl]
  simp only [List.map_cons,List.map_nil,o.two,r,Nat.sub_self,Tiles.tailWeight,Nat.zero_add,
    Nat.add_zero,choose_self,choose_zero,Nat.one_mul]

theorem low_row (o : One 2 c) (eq : n+h=c 0+2+budget 2 c)
    (v : Vertex 2 c x) (m : Mark 2 c x p q) (ha : a≤h) :
    Total (Row 2 c p q a) (weight 2 c) 1 := by
  let u := mask p q (q.val+p.val-c 0+a)
  obtain ⟨f,_,z,g,l⟩ := row_info o eq v m ha
  obtain ⟨sl,b,_,s⟩ := shape f
  have w : Vertex 2 c u := by
    refine ⟨v.nonempty,sl,?_⟩
    intro i e
    match i with
    | 0 => exact Nat.le_trans (Nat.le_of_eq z) (by omega)
    | 1 => exact Nat.le_of_eq (s.trans o.two.symm)
    | 2 =>
      have r : mult u 2 = high u :=
        congrArg tally (funext fun i => propext (by have := sl.bound i;unfold u;omega))
      rw [r]
      change high u=c 2-(h-a) at g
      omega
    | _+3 => omega
  have mu : Mark 2 c u p q := ⟨m.1,b⟩
  refine ⟨[u],⟨by simp,?_⟩,by simp [low_weight o w mu]⟩
  intro y
  rw [List.mem_singleton]
  constructor
  · rintro rfl;exact ⟨w,mu,by unfold u;omega⟩
  rintro ⟨r,k,t⟩
  have gy : gray y=y := funext fun i => Nat.min_eq_right (r.slice.bound i)
  exact gy.symm.trans (row_gray o r k eq t)

theorem high_eq (s : Slice 3 x) (g : gray x=y) :
    high y=mult x 2 + mult x 3 := by
  subst y
  apply tally_add
  · intro i
    have := s.bound i
    unfold gray
    omega
  intro i;intros;omega

theorem high_weight (o : One 3 c) (eq : n+h=c 0+2+budget 3 c) (r : Row 3 c p q a x) :
    weight 3 c x=choose (h-a) (c 3-mult x 3) := by
  obtain ⟨v,m,ha⟩ := r
  have l := mark_one o v m
  have p := parts x
  have g : high x=mult x 2 + mult x 3 := tally_add
    (fun i => by have := v.slice.bound i;omega) (by intros;omega)
  have := v.fits 0 (by decide)
  have := v.fits 2 (by decide)
  have := v.fits 3 (by decide)
  change n+h=c 0+2+(c 2+c 3) at eq
  have u : c 2-mult x 2+(c 3-mult x 3)=h-a := by omega
  rw [weight,usedTail,show List.range (3+1)=[0,1,2,3] by rfl]
  simp only [List.map_cons,List.map_nil,o.two,l,Nat.sub_self,Tiles.tailWeight,Nat.zero_add,
    Nat.add_zero,choose_self,choose_zero,Nat.one_mul,Nat.mul_one,u]

theorem t3_bound (r : Row 3 c p q a x) :
    c 3 - mult x 3 < c 3 := by
  have l := r.1.nonempty
  let i : Fin n := ⟨n-1,by omega⟩
  have m := r.1.slice.last i (by simp [i];omega)
  have pos : mult x 3≠0 := fun z => (tally_zero _).mp z i m
  have := r.1.fits 3 (by decide)
  omega

theorem t3_fit (o : One 3 c) (eq : n+h=c 0+2+budget 3 c) (r : Row 3 c p q a x) :
    c 3-mult x 3≤h-a := by
  have l := mark_one o r.1 r.2.1
  have b := parts x
  have g : high x=mult x 2 + mult x 3 := tally_add
    (fun i => by have := r.1.slice.bound i;omega) (by intros;omega)
  have := r.1.fits 0 (by decide)
  have := r.1.fits 2 (by decide)
  have := r.2.2
  change n+h=c 0+2+(c 2+c 3) at eq
  omega

theorem row_term (o : One 3 c) (eq : n+h=c 0+2+budget 3 c) (ha : a≤h)
    (v : Vertex 3 c x) (m : Mark 3 c x p q) (j : Nat) (l : j<c 3) :
    Total (fun y => Row 3 c p q a y ∧ c 3-mult y 3=j) (weight 3 c)
      (choose (h-a) j * choose (c 2+c 3-(h-a)-3) (c 3-1-j)) := by
  by_cases le : j≤h-a
  · let u := mask p q (q.val+p.val-c 0+a)
    obtain ⟨f,b,z,g,h0⟩ := row_info o eq v m ha
    change high u=c 2+c 3-(h-a) at g
    obtain ⟨_,pair,_,one⟩ := shape f
    obtain ⟨i,k,r,s⟩ := positions f b
    have cnt : Size (fun y => Row 3 c p q a y ∧ c 3-mult y 3=j)
        (choose (high u-3) (c 3-1-j)) := by
      apply (fillings s _).congr
      intro y
      constructor
      · rintro ⟨sy,gy,y3⟩
        have y0 := (gray_low (k:=0) (by decide) gy).trans z
        have y1 := (gray_low (k:=1) (by decide) gy).trans one
        have count := high_eq sy gy
        change high u=_ at count
        have ym : Mark 3 c y p q := by
          obtain ⟨lt,pp,qq⟩ := pair
          rw [←gy] at pp qq
          unfold gray at pp qq
          exact ⟨m.1,lt,by omega,by omega⟩
        have vy : Vertex 3 c y := by
          refine ⟨v.nonempty,sy,?_⟩
          intro t ht
          match t with
          | 0 => omega
          | 1 => rw [o.two,y1];omega
          | 2 | 3 | _+4 => omega
        exact ⟨⟨vy,ym,by omega⟩,by omega⟩
      rintro ⟨⟨w,d,e⟩,b'⟩
      have := w.fits 3 (by decide)
      exact ⟨w.slice,row_gray o w d eq e,by omega⟩
    rw [g] at cnt
    rw [Nat.mul_comm]
    obtain ⟨u',e',c'⟩ := constant cnt (choose (h-a) j)
    refine ⟨u',e',?_⟩
    rw [←c']
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    obtain ⟨d,e⟩ := (e'.2 _).mp ht
    rw [high_weight o eq d,e]
  rw [choose_above (Nat.lt_of_not_ge le),Nat.zero_mul]
  refine ⟨[],⟨by simp,?_⟩,rfl⟩
  intro y
  simp only [List.not_mem_nil,false_iff]
  rintro ⟨f,e⟩
  have := t3_fit o eq f
  omega

theorem high_row (o : One 3 c) (eq : n+h=c 0+2+budget 3 c)
    (v : Vertex 3 c x) (m : Mark 3 c x p q) (ha : a≤h) :
    Total (Row 3 c p q a) (weight 3 c) (choose (c 2+c 3-3) (c 2-2)) := by
  have c3 := o.cap 3 (by decide)
  have c2 := o.rich rfl
  have e := (exceptional_iff o eq (p.val,suffix q)).mp ⟨_,_,_,v,m,rfl,rfl⟩
  change _ ∧ (2≤suffix q ∧ suffix q+h<c 2+c 3) at e
  let g := c 2+c 3-(h-a)-3
  have t : h-a+g=c 2+c 3-3 := by unfold g;omega
  have z : c 2+c 3-3-(c 3-1)=c 2-2 := by omega
  rw [←z,←choose_sym _ _ (by omega),←t,←vandermonde]
  apply (partition (Row 3 c p q a) (weight 3 c) (fun y => c 3-mult y 3)
    (fun j => choose (h-a) j * choose g (c 3-1-j)) (List.range (c 3-1+1))
    List.nodup_range (fun j l => row_term o eq ha v m j
      (by have := List.mem_range.mp l;omega))).congr
  intro y
  exact ⟨fun z => z.1,fun r => ⟨r,List.mem_range.mpr (by have := t3_bound r;omega)⟩⟩

def factor (M : Nat) (c : Nat → Nat) :=
  if M=2 then 1 else choose (budget M c-3) (c 2-2)

theorem one_weight (o : One M c) (eq : n+h=c 0+2+budget M c)
    (v : Vertex M c x) (m : Mark M c x p q) :
    Total (fun y => Vertex M c y ∧ Walk (Step M c) x y) (weight M c)
      ((h+1)*factor M c) := by
  let P := fun y => Vertex M c y ∧ Walk (Step M c) x y
  have row : ∀ a ∈ List.range (h+1),
      Total (fun y => P y ∧ c 0-mult y 0=a) (weight M c) (factor M c) := by
    intro a b
    have ha : a≤h := Nat.le_of_lt_succ (List.mem_range.mp b)
    have u : Total (Row M c p q a) (weight M c) (factor M c) := by
      have := o.low
      have := o.high
      rcases show M=2 ∨ M=3 by omega with rfl|rfl
      · exact low_row o eq v m ha
      exact high_row o eq v m ha
    apply u.congr
    intro y
    exact ⟨fun z => ⟨⟨z.1,marked_walk o v m z.1 z.2.1⟩,z.2.2⟩,
      fun z => ⟨z.1.1,preserve o z.1.2 m,z.2⟩⟩
  have sum : ((List.range (h+1)).map fun _ => factor M c).sum = (h+1)*factor M c := by
    suffices ∀ u : List Nat, (u.map (fun _ => factor M c)).sum=u.length*factor M c by
      simpa using this (List.range (h+1))
    intro u
    induction u with
    | nil => simp
    | cons a u ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  rw [←sum]
  apply (partition P (weight M c) (fun y => c 0-mult y 0) (fun _ => factor M c)
    _ List.nodup_range row).congr
  intro y
  exact ⟨fun u => u.1,fun u => ⟨u,List.mem_range.mpr
    (Nat.lt_succ_of_le (deficit o u.1 (preserve o u.2 m) eq))⟩⟩

end Rook.Local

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

-- Enumeration
namespace Rook.Runs
open Rook.Insert Finite
variable {A B H u v : Code} {n d s t m : Nat} {L : List Code}

def tree (s d : Nat) := ((List.range s).map (fun i => d^(i+1))).sum

theorem tree_succ (s d : Nat) : tree (s+1) d=d*(tree s d+1) := by
  induction s with
  | zero => simp [tree]
  | succ s ih =>
    have e (k : Nat) : tree (k+1) d=tree k d+d^(k+1) := by
      simp [tree,List.range_succ]
    rw [e (s+1),e s,Nat.add_right_comm (tree s d) _ 1,
      Nat.mul_add d (tree s d+1),←ih,e s,Nat.pow_succ d (s+1),Nat.mul_comm _ d]

theorem candidate_size (s d : Nat) : (Tiles.candidates s d).length=tree s d+1 := by
  induction s with
  | zero => simp [Tiles.candidates,tree]
  | succ s ih =>
    simp [Tiles.candidates,List.length_flatMap,ih,tree_succ,List.map_const']

theorem exact_bound (a : A≠[]) (p : Size (Part A) m) : m≤tree A.sum A.length := by
  obtain ⟨l,⟨h,g⟩,rfl⟩ := p
  have d : ([]::l).Nodup := List.nodup_cons.mpr ⟨fun b => by
    have := ((g _).mp b).nonempty a;simp at this,h⟩
  have sub : []::l ⊆ Tiles.candidates A.sum A.length := by
    intro x b
    rcases List.mem_cons.mp b with rfl|r
    · exact Tiles.candidates_mem (by simp) (by simp)
    have q := (g _).mp r
    exact Tiles.candidates_mem q.bound (restricted q.1)
  have := d.length_le_of_subset sub
  rw [candidate_size,List.length_cons] at this
  omega

def attempts (d n : Nat) := n*n+n*d

theorem moves_bound (a : Thick A) (p : Part A u) :
    attempts A.length u.length ≤ 2*(A.sum^2) := by
  have l := p.bound
  have g := a.sum
  rw [attempts,Nat.pow_two,Nat.two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul l l) (Nat.mul_le_mul l (by omega))

theorem tree_mono (l : s≤t) (g : d≤m) : tree s d≤tree t m := by
  induction t generalizing s with
  | zero => simp [show s=0 by omega,tree]
  | succ t ih =>
    cases s with
    | zero => simp [tree]
    | succ s =>
      rw [tree_succ,tree_succ]
      exact Nat.mul_le_mul g (Nat.succ_le_succ (ih (by omega)))

/-- A full list search per attempted edit is sufficient. Include the
empty word for the trivial factors and charge a scan for each comparison. -/
def job (s d : Nat) :=
  (tree s d+1) * ((1+2*(s^2)) * ((tree s d+1)*(s+1)))

theorem job_mono (l : s≤t) (g : d≤m) : job s d≤job t m := by
  have h := Nat.succ_le_succ (tree_mono l g)
  exact Nat.mul_le_mul h (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left l _)) _) (Nat.mul_le_mul h (Nat.succ_le_succ l)))

def jobs (L : List Code) := (L.map (fun A => job A.sum A.length)).sum

theorem job_bound (p : Plan B L H) (f : Global B u) (l : ∀ A∈L, A.sum≤s) :
    jobs L≤u.length*job s s := by
  rw [content_length f.1]
  clear f
  induction p with
  | high => simp [jobs]
  | @cut B H L A a p ih =>
    have h := l A (.head _)
    have := a.sum
    have g := job_mono h (show A.length≤s by omega)
    have r := ih (fun _ i => l _ (.tail _ i))
    have e := Nat.mul_le_mul_right (job s s)
      (show 1+B.sum≤(A++1::B).sum by simp)
    rw [Nat.add_mul,Nat.one_mul] at e
    exact Nat.le_trans (Nat.add_le_add g r) e

end Rook.Runs

-- Family
namespace Rook.Runs
open Rook.Insert Finite

theorem single_two (u : Code) : Part [2] u ↔ u=[0] ∨ u=[0,0] := by
  constructor
  · intro p
    have l := p.bound
    have h := p.nonempty (by simp)
    have f := List.eq_replicate_of_mem (l:=u) (a:=0)
      (fun i e => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (restricted p.1 i e)))
    simp at l
    rcases (by omega : u.length=1 ∨ u.length=2) with b|b <;> rw [b] at f <;> simp [f]
  rintro (rfl|rfl)
  · refine ⟨by simp [Track],?_⟩
    intro i;cases i <;> simp [freq]
  refine ⟨by simp [Track],?_⟩
  intro i;cases i <;> simp [freq]

theorem two_loc : Size (Loc [2]) 2 := by
  have g (u : Code) (p : Part [2] u) (v : Code) :
      v=u ↔ Walk (D [2]) u v := by
    constructor
    · rintro rfl;exact .refl
    intro w
    obtain ⟨q,l⟩ := D.endpoints p w
    rcases (single_two u).mp p with rfl|rfl <;>
      rcases (single_two v).mp q with rfl|rfl <;> first | rfl | contradiction
  let c : Block := fun u => u=[0]
  let k : Block := fun u => u=[0,0]
  have ne : c≠k := by
    intro h
    have t : c [0] := rfl
    rw [h] at t
    simp [k] at t
  refine ⟨[c,k],⟨by simp [ne],?_⟩,rfl⟩
  intro C
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl)
    · have h := (single_two [0]).mpr (.inl rfl)
      exact ⟨_,h,g _ h⟩
    have h := (single_two [0,0]).mpr (.inr rfl)
    exact ⟨_,h,g _ h⟩
  rintro ⟨x,h,s⟩
  have r : C=(fun y => y=x) := funext fun y => propext ((s y).trans (g x h y).symm)
  rcases (single_two x).mp h with rfl|rfl
  · exact .inl r
  exact .inr r

def family (r : Nat) := assemble (List.replicate r [2]) [1]

theorem exponential (r : Nat) : (family r).sum=3*r+1 ∧ Size (Comps (family r)) (2^r) := by
  have p : Plan (family r) (List.replicate r [2]) [1] ∧
      Counts (List.replicate r [2]) (List.replicate r 2) ∧
      (List.replicate r 2).prod=2^r ∧ (family r).sum=3*r+1 := by
    induction r with
    | zero =>
      exact ⟨.high (H:=[1]) ⟨by simp [Positive],by simp,by simp⟩,True.intro,rfl,rfl⟩
    | succ r ih =>
      rw [List.replicate_succ,List.replicate_succ]
      refine ⟨.cut _ (by simp [Thick]) ih.1,⟨two_loc,ih.2.1⟩,?_,?_⟩
      · rw [List.prod_cons,ih.2.2.1,Nat.pow_succ,Nat.mul_comm]
      have h := ih.2.2.2
      simp [family,List.replicate_succ,assemble] at h ⊢
      omega
  exact ⟨p.2.2.2,by rw [←p.2.2.1];exact component_count p.1 p.2.1⟩

end Rook.Runs

-- Arrangements
namespace Rook.Runs
open Rook.Insert Local Finite
variable {A B u v : Code} {n m k : Nat}

def Scatter (v : Code) (k : Nat) (u : Code) := trim u=v ∧ u.count 0=k

theorem scatter_count (v : Code) (k : Nat) :
    Size (Scatter v k) (choose (v.length+k) k) := by
  induction k generalizing v with
  | zero =>
    rw [choose_zero]
    apply (singleton (v.map Nat.succ)).congr
    intro u
    induction u generalizing v with
    | nil => simp [Scatter,trim,eq_comm]
    | cons a u ih =>
      cases a with
      | zero => cases v <;> simp [Scatter]
      | succ a =>
        cases v with
        | nil => simp [Scatter,trim]
        | cons b v =>
          have g := ih v
          simp only [Scatter] at g
          simp [Scatter,trim,g,and_assoc]
  | succ k ih =>
    induction v with
    | nil =>
      have e := (ih []).image (List.cons 0) (by simp)
      simp [choose_self] at e ⊢
      apply e.congr
      rintro (_|⟨(_|a),u⟩) <;> simp [Scatter,trim] <;> grind
    | cons a v tail =>
      have z := (ih (a::v)).image (List.cons 0) (by simp)
      have w := tail.image (List.cons (a+1)) (by simp)
      rw [show (a::v).length+(k+1)=v.length+(k+1)+1 by simp;omega,choose]
      rw [show (a::v).length+k=v.length+(k+1) by simp;omega] at z
      apply (union z w (by simp)).congr
      rintro (_|⟨(_|b),u⟩) <;> simp [Scatter,trim] <;> grind

def layouts : Code → Nat
  | [] => 1
  | a::A => layouts A*choose (A.sum+a) a

theorem arrangements (A : Code) : Size (Content A) (layouts A) := by
  induction A with
  | nil => exact (singleton []).congr (fun _ => content_nil.symm)
  | cons a A ih =>
    obtain ⟨l,⟨nd,mem⟩,h⟩ := ih
    have g := by_key (Content (a::A)) trim (fun _ => choose (A.sum+a) a) l nd (by
      intro v b
      have f := (mem v).mp b
      have p := scatter_count v a
      rw [content_length f] at p
      apply p.congr
      intro u
      rw [content_cons]
      unfold Scatter
      exact ⟨fun r => ⟨⟨r.2,r.1.symm ▸ f⟩,r.1⟩,fun r => ⟨r.2,r.1.1⟩⟩)
    simp only [List.map_const',List.sum_replicate_nat,h] at g
    apply g.congr
    exact fun x => ⟨And.left,fun r => ⟨r,(mem _).mpr (content_cons.mp r).2⟩⟩

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n*(n+1)

theorem fact_pos (n : Nat) : 0<fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (by omega)

theorem choose_fact (a b : Nat) : choose (a+b) a * (fact a*fact b)=fact (a+b) := by
  induction a generalizing b with
  | zero => simp [choose_zero,fact]
  | succ a ih =>
    induction b with
    | zero => simp [choose_self,fact]
    | succ b tail =>
      rw [show a+1+(b+1)=a+b+1+1 by omega,choose,Nat.add_mul]
      have q := ih (b+1)
      have r := tail
      rw [show a+1+b=a+b+1 by omega] at r
      rw [show a+(b+1)=a+b+1 by omega] at q
      rw [show fact (a+b+1+1)=fact (a+b+1)*(a+b+1+1) by rfl,
        show a+b+1+1=a+1+(b+1) by omega,Nat.mul_add]
      congr 1
      · rw [←q,show fact (a+1)=fact a*(a+1) by rfl];ac_rfl
      rw [←r,show fact (b+1)=fact b*(b+1) by rfl];ac_rfl

theorem multinomial (A : Code) : layouts A*(A.map fact).prod=fact A.sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [layouts,List.map_cons,List.prod_cons,List.sum_cons,show A.sum+a=a+A.sum by omega,
      ←choose_fact,←ih]
    ac_rfl

end Rook.Runs

-- Complexity
namespace Rook.Runs
open Rook.Insert Finite
variable {A : Code} {r m n : Nat}

theorem prod_pos (A : Code) : 0<(A.map fact).prod := by
  induction A with
  | nil => exact Nat.zero_lt_one
  | cons a A ih => exact Nat.mul_pos (fact_pos a) ih

theorem contains_fact (h : m∈A) : fact m≤(A.map fact).prod := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp h with rfl|e
    · exact Nat.le_mul_of_pos_right _ (prod_pos A)
    exact Nat.le_trans (ih e) (Nat.le_mul_of_pos_left _ (fact_pos a))

theorem ratio (m r n : Nat) (l : m+r≤n) : fact (m+r)≤n^r*fact m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,fact,Nat.pow_succ,Nat.mul_right_comm _ n (fact m)]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

theorem dominant (h : m∈A) (e : m+r=A.sum) : layouts A≤A.sum^r := by
  apply Nat.le_of_mul_le_mul_right _ (fact_pos m)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (contains_fact h))
  rw [multinomial]
  have q := ratio m r A.sum (Nat.le_of_eq e)
  rwa [e] at q

theorem balanced (r : Nat) : 2^r≤layouts [r,r] := by
  have f (r : Nat) : 2^r*(fact r*fact r)≤fact (r+r) := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih =>
      rw [show r+1+(r+1)=r+r+1+1 by omega,show fact (r+r+1+1)=fact (r+r+1)*(r+r+1+1) by rfl,show fact (r+r+1)=fact (r+r)*(r+r+1) by rfl,
        Nat.pow_succ,show fact (r+1)=fact r*(r+1) by rfl]
      have g : 2*((r+1)*(r+1))≤(r+r+1)*(r+r+1+1) := by
        rw [Nat.mul_left_comm,show 2*(r+1)=r+r+1+1 by omega]
        exact Nat.mul_le_mul_right _ (by omega)
      have e := Nat.mul_le_mul ih g
      refine Nat.le_trans (m:=2^r*(fact r*fact r)*(2*((r+1)*(r+1)))) ?_ ?_
      · exact Nat.le_of_eq (by ac_rfl)
      exact Nat.le_trans e (Nat.le_of_eq (by ac_rfl))
  apply Nat.le_of_mul_le_mul_right _ (prod_pos [r,r])
  rw [multinomial]
  simpa using f r

theorem pair_arrangements (x : Word n) (b : Code)
    (p : ∀ k, freq b k=mult x (2*k)+mult x (2*k+1)) :
    Size (fun u : Code => ∀ k, u.count k=mult x (2*k)+mult x (2*k+1)) (layouts b) ∧
    layouts b*(b.map fact).prod=fact n := by
  have h : Content b (List.ofFn (layout x)) := fun i =>
    (counts _ i).trans ((Pairs.total (z:=x) rfl i).trans (p i).symm)
  have e := content_length h
  rw [List.length_ofFn] at e
  refine ⟨(arrangements b).congr (fun u => by simp only [Content,p]),?_⟩
  rw [multinomial,e]

def probes (n : Nat) := (List.finRange n).flatMap (fun i =>
  (List.finRange n).map (Prod.mk i))

theorem probe_count (n : Nat) : (probes n).length=n^2 := by
  simp [probes,List.length_flatMap,List.map_const',Nat.pow_two]

def trieVisits : Code → Nat
  | [] => 0
  | _::u => trieVisits u+1

theorem trie_steps (u : Code) : trieVisits u=u.length := by
  induction u <;> simp_all [trieVisits]

/-- Unit-cost model. Per candidate, scan the layout to form its transpose,
traverse the dictionary path, visit both sets of adjacent pairs, compare
demands at positions, then check the capacity counters. -/
def trial (u : Code) := u.length+trieVisits u+2*(u.length-1)+u.length+u.length

theorem quotient_work (S : Nat) (u : Code) :
    S*(probes u.length).length=S*u.length^2 ∧
    S*(probes u.length).length*trial u≤S*u.length^2*(6*u.length) := by
  rw [probe_count]
  exact ⟨rfl,Nat.mul_le_mul_left _ (by rw [trial,trie_steps];omega)⟩

end Rook.Runs

-- Conflict
namespace Rook.Runs
open Rook.Insert Finite

def firstFour : Word 4 := [0,0,1,2].get
def otherFour : Word 4 := [0,1,2,0].get

theorem four_words (x : Word 4) :
    (Legal x ∧ mult x=mult firstFour) ↔ (x=firstFour ∨ x=otherFour) := by
  constructor
  · rintro ⟨l,e⟩
    have g : List.ofFn x ∈ Census.enumerate 4 0 (fun i => [0,0,1,2].count i) := by
      rw [Census.enumeration]
      refine ⟨List.length_ofFn,Census.to_bounds x l,?_⟩
      intro i
      rw [counts,e,←counts]
      exact Nat.le_refl _
    have b : Census.enumerate 4 0 (fun i => [0,0,1,2].count i)=
        [List.ofFn firstFour,List.ofFn otherFour] := by decide
    rw [b] at g
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    exact g.imp list_inj list_inj
  rintro (rfl|rfl)
  · exact ⟨by decide,rfl⟩
  refine ⟨by decide,funext fun i => ?_⟩
  rw [←counts,←counts]
  change [0,1,2,0].count i=[0,0,1,2].count i
  simp only [List.count_cons];omega

theorem isolated_four (x : Word 4) :
    (Walk Edge firstFour x ↔ x=firstFour) ∧ (Walk Edge otherFour x ↔ x=otherFour) := by
  have f := Examples.component (v:=firstFour) (u:=[]) (by decide) (by decide)
  have g := Examples.component (v:=otherFour) (u:=[]) (by decide) (by decide)
  simpa using And.intro (f.2 x) (g.2 x)

theorem conflict :
    swap (layout firstFour) 2 3=layout otherFour ∧
    ¬capacity (joint (layout firstFour) 2 3) (mult firstFour) := by
  refine ⟨funext ?_,?_⟩
  · show ∀ i : Fin 4, swap (layout firstFour) 2 3 i=layout otherFour i
    decide
  intro h
  have two : Size (fun i : Fin 4 => i=1 ∨ i=2) 2 :=
    union (singleton 1) (singleton 2) (by decide)
  have sub (i : Fin 4) (g : i=1 ∨ i=2) : demands (joint (layout firstFour) 2 3) i 1 := by
    intro a e
    rcases g with rfl|rfl
    · have b : a/2=0 := e.1.1
      have d : 2*1≤a+1 := e.2.2.2.2 2 (by decide)
      omega
    have b : a/2=0 := e.1.1
    have d : 2*1≤a+1 := e.1.2.2.2 3 (by decide)
    omega
  have g := Nat.le_trans (tally_mono sub) (h.2 1)
  rw [(tally_size _).unique two,←counts] at g
  exact absurd g (by decide)

end Rook.Runs

-- Roots
namespace Rook.Stats
open Rook.Insert Finite Runs

def rootCount : Nat → Nat → Nat
  | 0,_ => 1
  | n+1,q => ((List.range (q+1)).map fun i => rootCount n (i+1)).sum

theorem root_size (n q : Nat) :
    Size (fun u : Code => u.length=n ∧ Census.Bounds q u) (rootCount n q) := by
  induction n generalizing q with
  | zero =>
    apply (singleton []).congr
    intro u
    cases u <;> simp [Census.Bounds]
  | succ n ih =>
    let P := fun u : Code => u.length=n+1 ∧ Census.Bounds q u
    let hd := fun u : Code => u.headD 0
    have g := by_key P hd (fun i => rootCount n (i+1)) (List.range (q+1))
      List.nodup_range (by
        intro i a
        have h := Nat.le_of_lt_succ (List.mem_range.mp a)
        apply ((ih (i+1)).image (List.cons i) (by simp)).congr
        intro u
        cases u with
        | nil => simp [P]
        | cons j u =>
          by_cases b : i=j
          · subst j;simp [P,Census.Bounds,hd,h]
          simp [P,hd,b,Ne.symm b])
    apply g.congr
    intro u
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    cases u with
    | nil => simp at h
    | cons a u => exact List.mem_range.mpr (Nat.lt_succ_of_le h.2.1)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem root_rows : (List.range 13).map (fun i => rootCount (i+1) 0)=
    [1,2,5,14,42,132,429,1430,4862,16796,58786,208012,742900] := by decide +kernel

end Rook.Stats

-- Motzkin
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

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem layout_rows : (List.range 13).map (fun i => motifs i 0 [])=
    [1,2,4,10,27,76,221,656,1979,6048,18680,58206,182705] := by decide +kernel

end Rook.Stats

-- Views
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

theorem inc_freq (a i : Nat) (f : Code) :
    freq (inc a f) i=freq f i+(if i=a then 1 else 0) := by
  induction a generalizing f i with
  | zero => cases f <;> cases i <;> simp [inc,freq]
  | succ a ih =>
    cases f <;> cases i <;> simp [inc,freq]
    · simpa [freq] using ih _ []
    simpa [freq] using ih _ _

theorem mass_even (a i : Nat) (u : Code) :
    mass (2*a::u) i=mass u i + if i=a then 1 else 0 := by
  simp only [mass,List.count_cons,beq_iff_eq];split <;> split <;> omega

theorem mass_odd (a i : Nat) (u : Code) :
    mass ((2*a+1)::u) i=mass u i := by
  simp [mass,show 2*a+1≠2*i by omega]

theorem single (b : Nat → Nat) : FitsEven (inc a f) u b ↔
    FitsEven f (2*a::u) b ∨ FitsEven f ((2*a+1)::u) b := by
  simp only [FitsEven,mass_even,mass_odd,inc_freq]
  constructor
  · intro h
    by_cases g : mass u a<b a
    · left;intro i
      have := h i
      by_cases e : i=a <;> simp [e] at * <;> omega
    right;intro i
    have := h i
    by_cases e : i=a <;> simp [e] at * <;> omega
  rintro (h|h) i <;> have := h i <;> omega

theorem double (b : Nat → Nat) : FitsEven f ((2*a+1)::2*(a+1)::u) b ↔
    ∃ t, FitsEven f u t ∧ bump (a+1) t=b := by
  simp only [FitsEven,mass_odd,mass_even]
  constructor
  · intro h
    refine ⟨fun i => b i-(if i=a+1 then 1 else 0),?_,funext fun i => ?_⟩
    · intro i
      have := h i
      simp only;omega
    have := h i
    simp only [bump];omega
  rintro ⟨t,g,rfl⟩ i
  unfold bump
  have := g i;omega

theorem view_zero (q : Nat) (f : Code) : Size (View 0 q f) (freeWays f) := by
  have size (i : Nat) : Size (fun b => b≤freq f i) (freq f i+1) := by
    refine ⟨List.range (freq f i+1),⟨List.nodup_range,?_⟩,List.length_range⟩
    intro j;simp;omega
  have g := product_rows (fun i b => b≤freq f i) 0 (fun i => freq f i+1) size
    (List.range f.length) List.nodup_range
  have e : (List.range f.length).map (freq f)=f := by
    cases f with
    | nil => rfl
    | cons a f => exact recover rfl
  have em := congrArg (List.map Nat.succ) e
  rw [List.map_map] at em
  have w : (List.range f.length).map (fun i => freq f i+1)=f.map Nat.succ := em
  rw [w] at g
  apply (g.image (fun b => (([] : Code),b)) (by simp)).congr
  rintro ⟨s,b⟩
  simp only [View,List.length_eq_zero_iff,exists_eq_left,Bounds,true_and,half,List.map_nil,
    FitsEven,mass,List.count_nil,Nat.zero_le,Nat.zero_add,Prod.mk.injEq]
  constructor
  · rintro ⟨t,⟨p,h⟩,rfl,rfl⟩
    refine ⟨rfl,fun i => ?_⟩
    by_cases g : i∈List.range f.length
    · exact p i g
    rw [h i g];omega
  rintro ⟨rfl,g⟩
  refine ⟨b,⟨fun i _ => g i,?_⟩,rfl,rfl⟩
  intro i h
  have := g i
  simp at h
  simp [freq,List.getElem?_eq_none h] at this
  exact this

end Rook.Stats

-- Parsing
namespace Rook.Stats
open Rook.Insert Runs Finite Census
variable {n q a i : Nat} {u f : Code} {z : Record}

def starts (z : Record) := z.1.headD 0
def freeBranch (n a : Nat) (f : Code) (z : Record) :=
  ∃ y, View n a (inc a f) y ∧ prepend a y=z
def upBranch (n a : Nat) (f : Code) (z : Record) :=
  n≠0 ∧ ∃ y, View (n-1) (a+1) f y ∧ rise a y=z

theorem head_bound (g : View n q f z) : starts z≤q := by
  obtain ⟨s,b⟩ := z
  obtain ⟨u,_,h,e,_⟩ := g
  change half u=s at e
  subst s
  cases u with
  | nil => exact Nat.zero_le _
  | cons a u =>
    have := h.1
    change a/2≤q;omega

theorem up_or_free (g : View (n+1) q f z) (e : starts z=a) :
    freeBranch n a f z ∨ upBranch n a f z := by
  obtain ⟨s,b⟩ := z
  obtain ⟨u,l,h,rfl,v⟩ := g
  cases u with
  | nil => contradiction
  | cons x u =>
    rw [List.length_cons,Nat.succ.injEq] at l
    change x/2=a at e
    have r := h.2
    by_cases m : Bounds (2*a+1) u
    · left
      refine ⟨(half u,b),⟨u,l,m,rfl,(single _).mpr ?_⟩,?_⟩
      · rcases (by omega : x=2*a ∨ x=2*a+1) with k|k
        · left;rwa [←k]
        right;rwa [←k]
      simp [prepend,half,e]
    right
    cases u with
    | nil => exact False.elim (m True.intro)
    | cons y u =>
      have hi := r.1
      have low : 2*a+1<y := Nat.lt_of_not_le (fun k => m ⟨k,r.2⟩)
      have ex : x=2*a+1 := by omega
      have ey : y=2*(a+1) := by omega
      subst x;subst y
      obtain ⟨t,h,w⟩ := (double _).mp v
      simp at l
      refine ⟨by omega,(half u,t),⟨u,by omega,r.2,rfl,h⟩,?_⟩
      simp only [rise,half,List.map_cons,w,e,show 2*(a+1)/2=a+1 by omega]

theorem join_branch (h : a≤q) :
    View (n+1) q f z ∧ starts z=a ↔ freeBranch n a f z ∨ upBranch n a f z := by
  refine ⟨fun g => up_or_free g.1 g.2,?_⟩
  rintro (⟨⟨s,b⟩,⟨u,l,r,g,t⟩,rfl⟩|⟨m,⟨s,b⟩,⟨u,l,r,g,t⟩,rfl⟩)
  · refine ⟨?_,rfl⟩
    change half u=s at g
    subst s
    rcases (single _).mp t with i|i
    · exact ⟨2*a::u,by simp [l],⟨by omega,r⟩,by simp [half,prepend],i⟩
    have r' : Bounds (2*a+1+1) u := by
      cases u with
      | nil => exact True.intro
      | cons y u => exact ⟨Nat.le.step r.1,r.2⟩
    exact ⟨(2*a+1)::u,by simp [l],⟨by omega,r'⟩,by simp [half,prepend];omega,i⟩
  refine ⟨?_,rfl⟩
  change half u=s at g
  subst s
  refine ⟨(2*a+1)::2*(a+1)::u,by simp;omega,⟨by omega,by omega,r⟩,?_,
    (double _).mpr ⟨b,t,rfl⟩⟩
  simp [half,rise];omega

theorem branch_disjoint (g : freeBranch n a f z) (h : upBranch n a f z) : False := by
  obtain ⟨y,v,rfl⟩ := g
  obtain ⟨_,s,_,e⟩ := h
  have := head_bound v
  have b := congrArg (fun w : Record => w.1.tail.headD 0) e
  change a+1=starts y at b
  omega

end Rook.Stats

-- ViewsCount
namespace Rook.Stats
open Rook.Insert Finite Runs Census
variable {q n a : Nat} {f : Code}

theorem free_count (g : Size (View n a (inc a f)) m) :
    Size (freeBranch n a f) m :=
  g.image (prepend a) (by rintro ⟨s,b⟩ _ ⟨t,c⟩ _ e;simp [prepend] at e;exact Prod.ext e.1 e.2)

theorem up_count (g : Size (View n (a+1) f) m) : Size (upBranch (n+1) a f) m := by
  apply (g.image (rise a) (by
    rintro ⟨s,b⟩ _ ⟨t,c⟩ _ e
    simp only [rise,Prod.mk.injEq,List.cons.injEq,true_and] at e
    exact Prod.ext e.1 (funext fun i => Nat.add_right_cancel (congrFun e.2 i)))).congr
  intro z
  simp [upBranch]

theorem slice_count (w : Nat → Nat)
    (h : ∀ a, Size (fun z => freeBranch n a f z ∨ upBranch n a f z) (w a)) :
    Size (View (n+1) q f) ((List.range (q+1)).map w).sum := by
  have g := by_key (View (n+1) q f) starts w (List.range (q+1))
    List.nodup_range (fun a e => (h a).congr (fun _ =>
      (join_branch (Nat.le_of_lt_succ (List.mem_range.mp e))).symm))
  exact g.congr (fun _ => ⟨And.left,fun t => ⟨t,List.mem_range.mpr
    (Nat.lt_succ_of_le (head_bound t))⟩⟩)

theorem view_count (n q : Nat) (f : Code) : Size (View n q f) (motifs n q f) := by
  induction n using Nat.strongRecOn generalizing q f with
  | ind n ih =>
    match n with
    | 0 => exact view_zero q f
    | 1 =>
      apply slice_count (fun i => freeWays (inc i f))
      intro a
      exact (free_count (view_zero a (inc a f))).congr (fun z => by simp [upBranch])
    | n+2 =>
      apply slice_count (fun a => motifs (n+1) a (inc a f)+motifs n (a+1) f)
      intro a
      exact union (free_count (ih (n+1) (by omega) a _))
        (up_count (ih n (by omega) (a+1) f)) (fun _ => branch_disjoint)

def ProfileLayout (n : Nat) (z : Record) :=
  ∃ x : Word n, Legal x ∧ List.ofFn (layout x)=z.1 ∧ (fun i => mult x (2*i))=z.2

theorem layout_size (n : Nat) : Size (ProfileLayout (n+1)) (motifs n 0 []) := by
  apply ((view_count n 0 []).image (fun z => ((0::z.1),bump 0 z.2)) (by
    rintro ⟨s,b⟩ _ ⟨t,c⟩ _ e
    exact Prod.ext (List.cons.inj (congrArg Prod.fst e)).2
      (funext fun i => Nat.add_right_cancel (congrFun (congrArg Prod.snd e) i)))).congr
  rintro ⟨s,b⟩
  constructor
  · rintro ⟨⟨t,c⟩,⟨u,l,r,e,h⟩,f⟩
    change half u=t at e
    subst t
    obtain ⟨x,d⟩ := list_word (n:=n+1) (u:=0::u) (by simp [l])
    refine ⟨x,(legal_iff _).mp (by rw [d];exact ⟨by decide,r⟩),?_,?_⟩
    · change List.ofFn ((fun i => i/2) ∘ x)=s
      rw [←List.map_ofFn,d]
      exact congrArg Prod.fst f
    change (fun i => mult x (2*i))=b
    rw [← show bump 0 c=b from congrArg Prod.snd f]
    funext i
    rw [←counts,d]
    have g : mass u i=c i := by
      have w := h i
      simp [freq] at w;omega
    exact (mass_even 0 i u).trans (by rw [g];rfl)
  rintro ⟨x,g,e,h⟩
  have k := (legal_iff x).mpr g
  have len : (List.ofFn x).length=n+1 := List.length_ofFn
  change List.ofFn ((fun i => i/2) ∘ x)=s at e
  rw [←List.map_ofFn] at e
  generalize l : List.ofFn x=u at e k len
  cases u with
  | nil => contradiction
  | cons a u =>
    have ha := Nat.eq_zero_of_le_zero k.1
    subst a
    refine ⟨(half u,mass u),⟨u,by simpa using len,k.2,rfl,fun i => ⟨Nat.le_refl _,Nat.le_add_right _ _⟩⟩,
      Prod.ext e ?_⟩
    change bump 0 (mass u)=b
    change (fun i => mult x (2*i))=b at h
    rw [←h]
    funext i
    simp only [←counts,l]
    exact (mass_even 0 i u).symm

theorem profile_layout_key {x y : Word n} :
    (layout x=layout y ∧ (fun i => mult x (2*i))=(fun i => mult y (2*i))) ↔
    (layout x=layout y ∧ mult x=mult y) := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,by rw [h.2]⟩⟩
  funext i
  let k := i/2
  have a : mult x (2*k)=mult y (2*k) := congrFun h.2 k
  have b := Pairs.total (z:=x) rfl k
  have c := Pairs.total (z:=y) rfl k
  rw [h.1,a] at b
  rcases (by unfold k;omega : i=2*k ∨ i=2*k+1) with e|e
  · exact (congrArg (mult x) e).trans (a.trans (congrArg (mult y) e.symm))
  rw [e];omega

end Rook.Stats

-- Tags
namespace Rook.Stats
open Rook.Insert Runs Local Finite
variable {A : Code} {n M h r : Nat} {c : Nat → Nat}

def cutClass (A : Code) (n : Nat) (C : Block) :=
  Loc A C ∧ ∃ u, C u ∧ u.length=n

theorem reverse_path {u v : Code} (w : Walk (D A) u v) : Walk (D A) v u := by
  induction w with
  | refl => exact .refl
  | next _ e ih =>
    refine (Walk.next .refl (E:=D A) ⟨e.2.1,e.1,?_⟩).join ih
    rcases e.2.2 with i|⟨a,b,f,g⟩
    · exact .inl i.rev
    exact .inr ⟨_,_,f.symm,g.rev⟩

theorem path_eq {u v : Code} : Walk (D A) u=Walk (D A) v ↔ Walk (D A) u v := by
  exact ⟨fun e => by rw [e];exact .refl,fun w => funext fun z => propext
    ⟨fun t => (reverse_path w).join t,fun t => w.join t⟩⟩

def Cardinal (n M : Nat) (c : Nat → Nat) (r : Nat) :=
  ∃ R : Word n → Option Index → Prop,
    (∀ x, Vertex M c x → ∃ z, R x z) ∧
    (∀ x y a b, Vertex M c x → Vertex M c y → R x a → R y b →
      (Walk (Step M c) x y ↔ a=b)) ∧
    Size (fun a => ∃ x, Vertex M c x ∧ R x a) r

theorem cut_size (l : A.length=M+1) (g : Cardinal n M (freq A) r) :
    Size (cutClass A n) r := by
  obtain ⟨R,f,s,d⟩ := g
  let P := fun a => ∃ x, Vertex M (freq A) x ∧ R x a
  have z (a) : ∃ x, P a → Vertex M (freq A) x ∧ R x a := by
    by_cases h : P a
    · obtain ⟨x,q⟩ := h;exact ⟨x,fun _ => q⟩
    exact ⟨fun _ => 0,fun b => False.elim (h b)⟩
  let w := fun a => Classical.choose (z a)
  have g (a) (p : P a) : Vertex M (freq A) (w a) ∧ R (w a) a := Classical.choose_spec (z a) p
  apply (d.image (fun a => Walk (D A) (List.ofFn (w a))) (by
    intro a ha b hb e
    exact (s _ _ _ _ (g a ha).1 (g b hb).1 (g a ha).2 (g b hb).2).mp
      ((local_path l _ _).mp (path_eq.mp e)))).congr
  intro C
  constructor
  · rintro ⟨a,p,rfl⟩
    exact ⟨⟨_,(part_iff l _).mpr (g a p).1,fun _ => .rfl⟩,⟨_,.refl,List.length_ofFn⟩⟩
  rintro ⟨⟨u,p,e⟩,v,h,b⟩
  have t := (e _).mp h
  obtain ⟨x,rfl⟩ := list_word ((D.endpoints p t).2.trans b)
  have r := (part_iff l x).mp p
  obtain ⟨a,j⟩ := f x r
  have k : P a := ⟨_,r,j⟩
  exact ⟨a,k,(path_eq.mpr ((local_path l _ _).mpr
    ((s _ _ _ _ (g a k).1 r (g a k).2 j).mpr rfl))).trans
      (funext fun y => propext (e y).symm)⟩

theorem single_card (o : One M c) (lo : M+1≤n) (eq : n+h=c 0+2+budget M c) :
    Cardinal n M c (1+(c 0-1-h)*(budget M c-(M-1)-h)) :=
  ⟨Gives M c,fun x _ => gives_exists _ _ x,
    fun _ _ _ _ v w a b => Local.label_iff o v w a b,label_count o lo eq⟩

theorem flip_card (g : Cardinal n M (mirror M c) r) : Cardinal n M c r := by
  obtain ⟨R,f,s,d⟩ := g
  refine ⟨fun x a => R (reflect M x) a,fun _ v => f _ (reversed v),?_,?_⟩
  · exact fun _ _ _ _ v w a b =>
      (reflection_iff v w).trans (s _ _ _ _ (reversed v) (reversed w) a b)
  apply d.congr
  intro a
  constructor
  · rintro ⟨x,v,e⟩
    have w := reversed v
    rw [mirror_twice] at w
    exact ⟨_,w,by simpa [twice v.slice] using e⟩
  rintro ⟨x,v,e⟩
  exact ⟨_,reversed v,e⟩

def TwoTag (c : Nat → Nat) (x : Word n) : Option Index → Prop
  | none => ∀ p j, ¬Joint c x p j
  | some z => ∃ p j, Joint c x p j ∧ p.val=z.1 ∧ suffix j=z.2

theorem joint_card (o : Both c) (lo : 4≤n) (eq : n+h=c 0+4+c 3) :
    Cardinal n 3 c (1+((c 0-h)*(c 3-h) - if h=0 then 1 else 0)) := by
  refine ⟨TwoTag c,?_,?_,?_⟩
  · intro x _
    by_cases e : ∃ p j, Joint c x p j
    · obtain ⟨p,j,b⟩ := e;exact ⟨some (p.val,suffix j),p,j,b,rfl,rfl⟩
    exact ⟨none,fun p j h => e ⟨p,j,h⟩⟩
  · intro x y a b v w f g
    rw [Local.joint_iff o v w]
    cases a <;> cases b
    · exact ⟨fun _ => rfl,fun _ p j => iff_of_false (f p j) (g p j)⟩
    · obtain ⟨p,j,u,_,_⟩ := g
      exact iff_of_false (fun l => f _ _ ((l _ _).mpr u)) (by simp)
    · obtain ⟨p,j,u,_,_⟩ := f
      exact iff_of_false (fun l => g _ _ ((l _ _).mp u)) (by simp)
    obtain ⟨p,i,r,a,b⟩ := f
    obtain ⟨q,j,t,d,e⟩ := g
    constructor
    · intro z
      obtain ⟨rfl,rfl⟩ := Local.pair_unique o w ((z p i).mp r) t
      exact congrArg some (Prod.ext (a.symm.trans d) (b.symm.trans e))
    rintro g
    cases g
    have : p=q := Fin.ext (a.trans d.symm)
    have : i=j := by unfold suffix at b e;omega
    subst q;subst j
    exact fun s t' => ⟨fun k => by obtain ⟨rfl,rfl⟩ := Local.pair_unique o v r k;exact t,
      fun k => by obtain ⟨rfl,rfl⟩ := Local.pair_unique o w t k;exact r⟩
  apply (joint_size o eq lo).congr
  intro a;cases a <;> rfl

end Rook.Stats

-- SliceCount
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

theorem pieces_card (a : ∀ i, i≤M → 2≤c i) (s : M≤3) (l : M+1≤n)
    (e : n+h=total c (M+1)) (m : Mode) (v : ValidMode M c m) :
    Cardinal n M c (pieces M c h m) := by
  cases m with
  | ordinary =>
    obtain ⟨x,f,_⟩ := sorted_exists (fun i b => Nat.le_trans (by decide : 1≤2) (a i b)) l (by omega)
    refine ⟨fun _ z => z=none,fun _ _ => ⟨_,rfl⟩,?_,?_⟩
    · rintro u t _ _ p q rfl rfl
      exact ⟨fun _ => rfl,fun _ => no_twos a s v p q⟩
    exact (singleton none).congr (fun _ => ⟨fun z => ⟨_,f,z⟩,by rintro ⟨_,_,z⟩;exact z⟩)
  | single =>
    change One M c at v
    apply single_card v l
    have := v.low
    have := v.two
    rcases (by omega : M=2 ∨ M=3) with rfl|rfl <;>
      simp [budget,total] at * <;> omega
  | reverse =>
    change One M (mirror M c) at v
    apply flip_card
    apply single_card v l
    have := v.low
    have := v.two
    rcases (by omega : M=2 ∨ M=3) with rfl|rfl <;>
      simp [budget,total,mirror] at * <;> omega
  | joint =>
    obtain ⟨rfl,v⟩ := v
    apply joint_card v l
    simp [total,v.one,v.two] at e;omega

def sliceNum (A : Code) (h : Nat) :=
  pieces (A.length-1) (freq A) h (mode (A.length-1) (freq A))

def shortNum (A : Code) :=
  ((List.range (A.sum-A.length+1)).map (sliceNum A)).sum

theorem supported (l : A.length=M+1) (p : Part A u) : A.length≤u.length := by
  generalize g : u.length=n
  obtain ⟨x,rfl⟩ := list_word g
  have z := actual ((part_iff l x).mp p)
  have := positive_length z.2.2.1
  rw [z.1,z.2.1] at this;omega

theorem content_total (l : A.length=M+1) : total (freq A) (M+1)=A.sum := by
  rw [←total_sum,recover l]

theorem cut_unique {C : Block} (h : Loc A C) {v : Code} (e : C u) (f : C v) : u.length=v.length := by
  obtain ⟨_,p,w⟩ := h
  exact (D.endpoints p ((w _).mp e)).2.symm.trans (D.endpoints p ((w _).mp f)).2

noncomputable def classLen (C : Block) : Nat :=
  open Classical in if h : ∃ u,C u then (Classical.choose h).length else 0

theorem classLen_eq {C : Block} (h : Loc A C) (e : C u) : classLen C=u.length := by
  have g : ∃ u,C u := ⟨_,e⟩
  rw [classLen,dite_eq_left g]
  exact cut_unique h (Classical.choose_spec g) e

theorem cut_gap (k : Nat) (l : k≤A.sum) (C : Block) :
    cutClass A (A.sum-k) C ↔ Loc A C ∧ A.sum-classLen C=k := by
  constructor
  · rintro ⟨h,u,b,e⟩
    exact ⟨h,by rw [classLen_eq h b,e];omega⟩
  rintro ⟨h,e⟩
  obtain ⟨u,p,w⟩ := h
  have a := (w u).mpr .refl
  rw [classLen_eq (A:=A) ⟨u,p,w⟩ a] at e
  have := p.bound
  exact ⟨⟨_,p,w⟩,u,a,by omega⟩

theorem short_count (a : Thick A) (s : A.length≤4) :
    Size (Loc A) (shortNum A) := by
  by_cases e : A=[]
  · subst A;exact empty_factors.1
  have := List.length_pos_iff.mpr e
  have l : A.length=A.length-1+1 := by omega
  have f := a.cap l
  have b := a.sum
  have w := by_key (Loc A) (fun C => A.sum-classLen C) (sliceNum A)
    (List.range (A.sum-A.length+1)) List.nodup_range (by
      intro k t
      have := List.mem_range.mp t
      have h := pieces_card (n:=A.sum-k) (h:=k) f (by omega) (by omega)
        (by rw [content_total l];omega) _ (dispatch f (by omega))
      exact (cut_size l h).congr (fun C => cut_gap k (by omega) C))
  apply w.congr
  intro C
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨u,p,g⟩ := h
  have := supported l p
  rw [classLen_eq (A:=A) ⟨_,p,g⟩ ((g u).mpr .refl),List.mem_range];omega

end Rook.Stats

-- BoxCount
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A B u : Code}

def heads (l : Code) (w : List Code) :=
  l.flatMap (fun a => w.map (List.cons a))

theorem heads_nd {l : Code} {w : List Code} (d : l.Nodup) (g : w.Nodup) :
    (heads l w).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) g
  apply List.Pairwise.imp _ d
  intro i j h x a y b e
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp b
  exact h (List.cons.inj e).1

def boxes : Code → List Code
  | [] => [[]]
  | a::A => heads (List.range' 1 a) (boxes A)

theorem boxes_nd (A : Code) : (boxes A).Nodup := by
  induction A with
  | nil => simp [boxes]
  | cons a A ih => exact heads_nd (List.nodup_range' 1) ih

theorem boxes_mem (A B : Code) :
    B∈boxes A ↔ B.length=A.length ∧ Positive B ∧ ∀ i, freq B i≤freq A i := by
  induction A generalizing B with
  | nil => cases B <;> simp [boxes,Positive]
  | cons a A ih =>
    cases B with
    | nil => simp [boxes,heads]
    | cons b B =>
      have h : (∀ i,freq (b::B) i≤freq (a::A) i) ↔ b≤a ∧ ∀ i, freq B i≤freq A i := by
        exact ⟨fun f => ⟨f 0,fun i => f (i+1)⟩,
          fun ⟨g,f⟩ i => by cases i with
          | zero => exact g
          | succ k => exact f k⟩
      have l : b∈List.range' 1 a ↔ 1≤b ∧ b≤a := by
        rw [List.mem_range']
        simp only [Nat.one_mul]
        exact ⟨by rintro ⟨i,r,s⟩;omega,fun g => ⟨b-1,by omega,by omega⟩⟩
      simp only [boxes,heads,List.mem_flatMap,List.mem_map,List.cons.injEq,
        exists_eq_right_right,l,h,List.length_cons,Nat.succ.injEq]
      have p : Positive (b::B) ↔ 1≤b ∧ Positive B := List.forall_mem_cons
      rw [p]
      have := ih B
      grind

def contentOf (d : Nat) (u : Code) := (List.range d).map (fun i => u.count i)

theorem content_eq (h : Under A.length u) : Content (contentOf A.length u) u := by
  intro i
  by_cases g : i<A.length
  · exact (freq_of (fun i => u.count i) g).symm
  have k : (contentOf A.length u).length≤i := by simp [contentOf];omega
  rw [count_low h (by omega),freq,List.getElem?_eq_none k];rfl

theorem profile_key (l : B.length=A.length) (e : Content B u) :
    contentOf A.length u=B := by
  rw [contentOf,←l]
  apply List.ext_getElem (by simp)
  intro i _ h
  have g := e i
  rw [freq,List.getElem?_eq_getElem h] at g
  simp [g]

def boxNum (A : Code) := ((boxes A).map coreCount).sum

theorem part_count (A : Code) : Size (Part A) (boxNum A) := by
  have g := by_key (Part A) (contentOf A.length) coreCount (boxes A) (boxes_nd A) (by
    intro B e
    obtain ⟨l,p,a⟩ := (boxes_mem A B).mp e
    apply (core_count B p).congr
    intro u
    constructor
    · rintro ⟨f,t⟩
      refine ⟨⟨?_,fun i => Nat.le_trans (Nat.le_of_eq (f i)) (a i)⟩,profile_key l f⟩
      rw [←l];exact t
    rintro ⟨h,rfl⟩
    exact ⟨content_eq (restricted h.1),by rw [l];exact h.1⟩)
  apply g.congr
  intro u
  refine ⟨And.left,fun p => ⟨p,(boxes_mem _ _).mpr ?_⟩⟩
  have h := content_eq (restricted p.1)
  refine ⟨by simp [contentOf],?_,fun i => by rw [←h];exact p.2 i⟩
  intro x e
  obtain ⟨i,l,rfl⟩ := List.mem_map.mp e
  exact cover p (List.mem_range.mp l)

end Rook.Stats

-- Partitions
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A u v : Code} {l : List Code}

def follows (d : Nat) : Nat → Code → Bool
  | q,[] => q==d
  | q,a::u => a≤q && a<d && follows d (a+1) u

theorem follows_iff (d q : Nat) (u : Code) :
    follows d q u=true ↔ Track false d q u := by
  induction u generalizing q with
  | nil => simp [follows,Track]
  | cons a u ih => simp [follows,Track,ih,and_assoc]

def valid (A u : Code) :=
  follows A.length 0 u && (List.range A.length).all (fun i => u.count i≤freq A i)

theorem valid_iff : valid A u=true ↔ Part A u := by
  simp only [valid,Bool.and_eq_true,follows_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨t,fun i => ?_⟩
    by_cases g : i<A.length
    · exact h i g
    rw [count_low (restricted t) (by omega)];omega
  exact fun h => ⟨h.1,fun i _ => h.2 i⟩

theorem reach_all (g : Census.chain l=true) (p : ∀ u∈l, Part A u) :
    l≠[] ∧ ∀ x∈l, ∀ y∈l, Walk (D A) x y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    refine ⟨by simp,?_⟩
    cases l with
    | nil =>
      intro x h y r
      simp at h r
      rw [h,r];exact .refl
    | cons b l =>
      simp only [Census.chain,Bool.and_eq_true,List.any_eq_true] at g
      obtain ⟨⟨z,h,e⟩,q⟩ := g
      have w := (ih q (fun u d => p _ (.tail _ d))).2
      have f (u) (r : u∈a::b::l) : Walk (D A) u z := by
        rcases List.mem_cons.mp r with rfl|r
        · exact .next .refl ⟨p _ (.head _),p _ (.tail _ h),raw_iff.mp (Census.linked_iff.mp e)⟩
        exact w u r z h
      exact fun x h' y g' => (f x h').join (reverse_path (f y g'))

theorem exhaustive {α : Type} {P : α → Prop} {r : List α} (s : Size P r.length)
    (nd : r.Nodup) (sub : ∀ x∈r, P x) : Lists P r := by
  obtain ⟨w,⟨_,g⟩,e⟩ := s
  refine ⟨nd,fun x => ⟨sub x,fun h => ?_⟩⟩
  by_cases b : x∈r
  · exact b
  have d := List.nodup_cons.mpr ⟨b,nd⟩
  have := d.length_le_of_subset (l₂:=w) (by
    intro y t
    apply (g _).mpr
    rcases List.mem_cons.mp t with rfl|f
    · exact h
    exact sub _ f)
  rw [List.length_cons] at this;omega

def unlinked (u v : Code) := u.length != v.length || !Census.linked u v

def closed (ls : List (List Code)) (l : List Code) :=
  Census.chain l && ls.all (fun k => k==l ||
    l.all (fun u => k.all (fun v => unlinked u v)))

def correct (A : Code) (ls : List (List Code)) :=
  ls.flatten.length==boxNum A && decide ls.flatten.Nodup &&
  ls.flatten.all (valid A) && ls.all (closed ls) && decide ls.Nodup

def region (l : List Code) : Block := fun x => x∈l

theorem sound {ls : List (List Code)} (h : correct A ls=true) : Size (Loc A) ls.length := by
  simp only [correct,closed,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,
    valid_iff,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨n,d⟩,p⟩,g⟩,nd⟩ := h
  have all := exhaustive (P:=Part A) (by rw [n];exact part_count A) d p
  have mem (l : List Code) (b : l∈ls) (u : Code) (c : u∈l) : Part A u :=
    p u (List.mem_flatten.mpr ⟨_,b,c⟩)
  have eq (l : List Code) (b : l∈ls) (u : Code) (c : u∈l) : Walk (D A) u=region l := by
    refine funext fun v => propext ⟨?_,(reach_all (g l b).1 (mem l b)).2 u c v⟩
    intro w
    induction w with
    | refl => exact c
    | @next x y _ e ih =>
      obtain ⟨k,f,t⟩ := List.mem_flatten.mp ((all.2 y).mpr e.2.1)
      rcases (g l b).2 k f with rfl|z
      · exact t
      have := z x ih y t
      simp [unlinked,e.equal,Census.linked_iff.mpr (raw_iff.mpr e.2.2)] at this
  refine ⟨ls.map region,⟨?_,?_⟩,List.length_map _⟩
  · apply List.pairwise_map.mpr
    have hnd := nd
    have distinct : ∀ l∈ls, ∀ k∈ls, region l=region k → l=k := by
      have prop : ∀ l∈ls, l≠[] := fun l b => (reach_all (g l b).1 (mem l b)).1
      clear g mem eq p all n nd hnd
      induction ls with
      | nil => simp
      | cons a ls ih =>
        rw [List.flatten_cons,List.nodup_append] at d
        have sub := ih d.2.1 (fun l b => prop l (.tail _ b))
        obtain ⟨x,s⟩ := List.exists_mem_of_ne_nil a (prop _ (.head _))
        have bad (k) (e : k∈ls) (j : region a=region k) : False :=
          d.2.2 x s x (List.mem_flatten.mpr ⟨k,e,by change region k x;rw [←j];exact s⟩) rfl
        intro l h k f j
        rcases List.mem_cons.mp h with rfl|hl <;> rcases List.mem_cons.mp f with rfl|fk
        · rfl
        · exact False.elim (bad k fk j)
        · exact False.elim (bad l hl j.symm)
        exact sub l hl k fk j
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt e
    exact (List.pairwise_iff_getElem.mp hnd i j hi hj lt)
      (distinct _ (List.getElem_mem hi) _ (List.getElem_mem hj) e)
  intro C
  constructor
  · intro k
    obtain ⟨l,b,rfl⟩ := List.mem_map.mp k
    obtain ⟨x,c⟩ := List.exists_mem_of_ne_nil l (reach_all (g l b).1 (mem l b)).1
    exact ⟨x,mem l b x c,by rw [eq l b x c];exact fun _ => .rfl⟩
  rintro ⟨x,p,w⟩
  obtain ⟨l,b,c⟩ := List.mem_flatten.mp ((all.2 _).mpr p)
  exact List.mem_map.mpr ⟨l,b,(eq l b x c).symm.trans (funext fun u => propext (w u).symm)⟩

end Rook.Stats

-- Five0
namespace Rook.Stats
open Runs Finite

def five0 : List (List (List Nat)) :=
  [[[0,0,1,1,2,2,3,3,4,4],[0,1,0,1,2,2,3,3,4,4],[0,0,1,1,2,2,3,4,3,4],[0,1,0,1,2,2,3,4,3,4],[0,0,1,1,2,3,2,3,4,4],[0,1,0,1,2,3,2,3,4,4],[0,0,1,2,1,2,3,3,4,4],[0,0,1,2,1,2,3,4,3,4],[0,1,2,0,1,2,3,3,4,4],[0,1,2,0,1,2,3,4,3,4],[0,0,0,1,2,2,3,3,4,4],[0,0,0,1,2,2,3,4,3,4],[0,0,0,1,2,3,2,3,4,4],[0,0,1,0,1,2,3,3,4,4],[0,0,1,0,1,2,3,4,3,4],[0,1,0,0,1,2,3,3,4,4],[0,1,0,0,1,2,3,4,3,4],[0,0,0,1,1,2,3,3,4,4],[0,0,0,1,1,2,3,4,3,4],[0,0,0,1,2,1,2,3,4,4],[0,0,1,0,1,2,2,3,4,4],[0,0,1,0,1,2,3,2,3,4],[0,1,0,0,1,2,2,3,4,4],[0,1,0,0,1,2,3,2,3,4],[0,0,0,1,1,2,2,3,4,4],[0,0,0,1,1,2,3,2,3,4],[0,0,0,1,2,1,2,3,3,4],[0,0,1,0,1,2,2,3,3,4],[0,1,0,0,1,2,2,3,3,4],[0,0,0,1,1,2,2,3,3,4]],
   [[0,0,0,1,2,1,2,3,4,3,4],[0,0,1,0,1,2,2,3,4,3,4],[0,0,1,0,1,2,3,2,3,4,4],[0,1,0,0,1,2,2,3,4,3,4],[0,1,0,0,1,2,3,2,3,4,4],[0,0,0,1,1,2,2,3,4,3,4],[0,0,0,1,1,2,3,2,3,4,4],[0,0,0,1,2,1,2,3,3,4,4],[0,0,1,0,1,2,2,3,3,4,4],[0,1,0,0,1,2,2,3,3,4,4],[0,0,0,1,1,2,2,3,3,4,4]],
   [[0,1,1,2,2,3,3,4,4],[0,1,2,1,2,3,3,4,4],[0,1,1,2,2,3,4,3,4],[0,0,1,2,2,3,3,4,4],[0,1,1,2,3,2,3,4,4],[0,0,1,1,2,3,3,4,4],[0,0,1,2,2,3,4,3,4],[0,1,0,1,2,3,3,4,4],[0,1,2,1,2,3,4,3,4],[0,0,1,2,3,2,3,4,4],[0,1,2,3,1,2,3,4,4],[0,0,1,1,2,2,3,4,4],[0,1,0,1,2,2,3,4,4],[0,0,0,1,2,3,3,4,4],[0,0,1,1,2,3,4,3,4],[0,1,0,1,2,3,4,3,4],[0,0,1,2,1,2,3,4,4],[0,1,2,0,1,2,3,4,4],[0,0,0,1,2,2,3,4,4],[0,0,1,1,2,2,3,3,4],[0,1,0,1,2,2,3,3,4],[0,0,0,1,2,3,4,3,4],[0,0,1,1,2,3,2,3,4],[0,1,0,1,2,3,2,3,4],[0,0,1,0,1,2,3,4,4],[0,0,1,2,1,2,3,3,4],[0,1,0,0,1,2,3,4,4],[0,1,2,0,1,2,3,3,4],[0,0,0,1,1,2,3,4,4],[0,0,0,1,2,2,3,3,4],[0,0,0,1,2,3,2,3,4],[0,0,1,0,1,2,3,3,4],[0,1,0,0,1,2,3,3,4],[0,0,0,1,1,2,3,3,4],[0,0,0,1,2,1,2,3,4],[0,0,1,0,1,2,2,3,4],[0,1,0,0,1,2,2,3,4],[0,0,0,1,1,2,2,3,4]],
   [[0,1,2,2,3,3,4,4],[0,1,2,3,2,3,4,4],[0,1,1,2,3,3,4,4],[0,1,2,2,3,4,3,4],[0,1,1,2,2,3,4,4],[0,1,2,1,2,3,4,4],[0,0,1,2,3,3,4,4],[0,0,1,2,2,3,4,4],[0,1,1,2,3,4,3,4],[0,1,1,2,2,3,3,4],[0,0,1,1,2,3,4,4],[0,1,0,1,2,3,4,4],[0,1,2,1,2,3,3,4],[0,0,1,2,3,4,3,4],[0,0,1,2,2,3,3,4],[0,1,1,2,3,2,3,4],[0,1,2,3,4,2,3,4],[0,0,0,1,2,3,4,4],[0,0,1,1,2,3,3,4],[0,1,0,1,2,3,3,4],[0,0,1,2,3,2,3,4],[0,1,2,3,1,2,3,4],[0,0,0,1,2,3,3,4],[0,0,1,1,2,2,3,4],[0,1,0,1,2,2,3,4],[0,0,1,2,1,2,3,4],[0,1,2,0,1,2,3,4],[0,0,0,1,2,2,3,4],[0,0,1,0,1,2,3,4],[0,1,0,0,1,2,3,4],[0,0,0,1,1,2,3,4]],
   [[0,0,1,0,1,2,3,4,2,3,4],[0,1,0,0,1,2,3,4,2,3,4],[0,0,0,1,1,2,3,4,2,3,4]],
   [[0,0,1,1,2,3,4,2,3,4],[0,1,0,1,2,3,4,2,3,4],[0,0,0,1,2,3,4,2,3,4],[0,0,0,1,2,3,1,2,3,4]],
   [[0,0,0,1,2,3,1,2,3,4,4]],
   [[0,1,2,3,3,4,4],[0,1,2,2,3,4,4],[0,1,1,2,3,4,4],[0,0,1,2,3,4,4],[0,1,2,3,4,3,4],[0,1,2,2,3,3,4],[0,1,1,2,3,3,4],[0,0,1,2,3,3,4],[0,1,2,3,2,3,4],[0,1,1,2,2,3,4],[0,0,1,2,2,3,4],[0,1,2,1,2,3,4],[0,0,1,1,2,3,4],[0,1,0,1,2,3,4],[0,0,0,1,2,3,4]],
   [[0,0,0,1,2,3,4,1,2,3,4]],
   [[0,0,1,2,3,1,2,3,4,4],[0,0,1,2,0,1,2,3,4,4],[0,0,1,2,0,1,2,3,3,4]],
   [[0,0,1,2,0,1,2,3,4,3,4],[0,0,1,2,0,1,2,3,3,4,4]],
   [[0,1,1,2,3,4,2,3,4],[0,0,1,2,3,4,2,3,4],[0,0,1,2,3,1,2,3,4],[0,0,1,2,0,1,2,3,4]],
   [[0,0,1,2,3,4,1,2,3,4],[0,0,1,2,3,0,1,2,3,4]],
   [[0,0,1,2,3,0,1,2,3,4,4]],
   [[0,1,2,3,4,4],[0,1,2,3,3,4],[0,1,2,2,3,4],[0,1,1,2,3,4],[0,0,1,2,3,4]],
   [[0,0,1,2,3,4,0,1,2,3,4]],
   [[0,1,2,3,0,1,2,3,4,4],[0,1,2,0,0,1,2,3,4,4],[0,1,2,0,0,1,2,3,3,4]],
   [[0,1,2,0,0,1,2,3,4,3,4],[0,1,2,0,0,1,2,3,3,4,4]],
   [[0,1,2,3,4,1,2,3,4],[0,1,2,3,0,1,2,3,4],[0,1,2,0,0,1,2,3,4]],
   [[0,1,2,3,4,0,1,2,3,4],[0,1,2,3,0,0,1,2,3,4]],
   [[0,1,2,3,0,0,1,2,3,4,4]],
   [[0,1,2,3,4]],
   [[0,1,2,3,4,0,0,1,2,3,4]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem partition0 : Size (Loc [3,2,2,2,2]) 23 := by
  have p : correct [3,2,2,2,2] five0=true := by decide +kernel
  exact sound p

end Rook.Stats

-- Five1
namespace Rook.Stats
open Runs Finite

def five1 : List (List (List Nat)) :=
  [[[0,1,2,3,0,1,2,3,4,4],[0,1,1,1,2,2,3,3,4,4],[0,1,1,1,2,2,3,4,3,4],[0,1,1,1,2,3,2,3,4,4],[0,1,1,2,3,1,2,3,4,4],[0,1,1,2,1,2,3,3,4,4],[0,1,2,0,1,2,3,3,4,4],[0,1,1,2,1,2,3,4,3,4],[0,1,2,0,1,2,3,4,3,4],[0,1,2,3,1,1,2,3,4,4],[0,1,0,1,2,2,3,3,4,4],[0,1,2,1,1,2,3,3,4,4],[0,1,0,1,2,2,3,4,3,4],[0,1,2,1,1,2,3,4,3,4],[0,1,0,1,2,3,2,3,4,4],[0,1,2,1,0,1,2,3,4,4],[0,0,1,1,2,2,3,3,4,4],[0,0,1,2,1,2,3,3,4,4],[0,0,1,1,2,2,3,4,3,4],[0,0,1,2,1,2,3,4,3,4],[0,0,1,1,2,3,2,3,4,4],[0,0,1,2,3,1,2,3,4,4],[0,1,1,2,0,1,2,3,4,4],[0,1,1,0,1,2,3,3,4,4],[0,1,1,0,1,2,3,4,3,4],[0,1,2,0,1,1,2,3,4,4],[0,1,0,1,1,2,3,3,4,4],[0,1,0,1,1,2,3,4,3,4],[0,1,0,1,2,1,2,3,4,4],[0,1,2,1,0,1,2,3,3,4],[0,0,1,1,1,2,3,3,4,4],[0,0,1,1,1,2,3,4,3,4],[0,0,1,1,2,1,2,3,4,4],[0,0,1,2,1,1,2,3,4,4],[0,1,1,2,0,1,2,3,3,4],[0,1,1,0,1,2,2,3,4,4],[0,1,1,0,1,2,3,2,3,4],[0,1,2,0,1,1,2,3,3,4],[0,1,0,1,1,2,2,3,4,4],[0,1,0,1,1,2,3,2,3,4],[0,1,0,1,2,1,2,3,3,4],[0,0,1,1,1,2,2,3,4,4],[0,0,1,1,1,2,3,2,3,4],[0,0,1,1,2,1,2,3,3,4],[0,0,1,2,1,1,2,3,3,4],[0,1,1,0,1,2,2,3,3,4],[0,1,0,1,1,2,2,3,3,4],[0,0,1,1,1,2,2,3,3,4]],
   [[0,1,2,1,0,1,2,3,4,3,4],[0,1,1,2,0,1,2,3,4,3,4],[0,1,2,0,1,1,2,3,4,3,4],[0,1,0,1,2,1,2,3,4,3,4],[0,1,2,1,0,1,2,3,3,4,4],[0,0,1,1,2,1,2,3,4,3,4],[0,0,1,2,1,1,2,3,4,3,4],[0,1,1,2,0,1,2,3,3,4,4],[0,1,1,0,1,2,2,3,4,3,4],[0,1,1,0,1,2,3,2,3,4,4],[0,1,2,0,1,1,2,3,3,4,4],[0,1,0,1,1,2,2,3,4,3,4],[0,1,0,1,1,2,3,2,3,4,4],[0,1,0,1,2,1,2,3,3,4,4],[0,0,1,1,1,2,2,3,4,3,4],[0,0,1,1,1,2,3,2,3,4,4],[0,0,1,1,2,1,2,3,3,4,4],[0,0,1,2,1,1,2,3,3,4,4],[0,1,1,0,1,2,2,3,3,4,4],[0,1,0,1,1,2,2,3,3,4,4],[0,0,1,1,1,2,2,3,3,4,4]],
   [[0,1,1,2,2,3,3,4,4],[0,1,2,1,2,3,3,4,4],[0,0,1,2,2,3,3,4,4],[0,1,1,1,2,3,3,4,4],[0,1,1,2,2,3,4,3,4],[0,1,1,2,3,2,3,4,4],[0,1,2,3,1,2,3,4,4],[0,1,0,1,2,3,3,4,4],[0,1,2,1,2,3,4,3,4],[0,1,1,1,2,2,3,4,4],[0,0,1,2,3,2,3,4,4],[0,0,1,1,2,3,3,4,4],[0,0,1,2,2,3,4,3,4],[0,1,1,1,2,3,4,3,4],[0,1,1,2,3,4,2,3,4],[0,1,1,2,1,2,3,4,4],[0,1,2,0,1,2,3,4,4],[0,1,2,3,4,1,2,3,4],[0,1,0,1,2,2,3,4,4],[0,1,2,1,1,2,3,4,4],[0,1,0,1,2,3,4,3,4],[0,1,2,3,0,1,2,3,4],[0,0,1,1,2,2,3,4,4],[0,1,1,1,2,2,3,3,4],[0,0,1,2,1,2,3,4,4],[0,0,1,1,2,3,4,3,4],[0,1,1,1,2,3,2,3,4],[0,0,1,2,3,4,2,3,4],[0,1,1,2,3,1,2,3,4],[0,1,1,0,1,2,3,4,4],[0,1,1,2,1,2,3,3,4],[0,1,2,0,1,2,3,3,4],[0,1,2,3,1,1,2,3,4],[0,1,0,1,1,2,3,4,4],[0,1,0,1,2,2,3,3,4],[0,1,2,1,1,2,3,3,4],[0,1,0,1,2,3,2,3,4],[0,1,2,1,0,1,2,3,4],[0,0,1,1,1,2,3,4,4],[0,0,1,1,2,2,3,3,4],[0,0,1,2,1,2,3,3,4],[0,0,1,1,2,3,2,3,4],[0,0,1,2,3,1,2,3,4],[0,1,1,2,0,1,2,3,4],[0,1,1,0,1,2,3,3,4],[0,1,2,0,1,1,2,3,4],[0,1,0,1,1,2,3,3,4],[0,1,0,1,2,1,2,3,4],[0,0,1,1,1,2,3,3,4],[0,0,1,1,2,1,2,3,4],[0,0,1,2,1,1,2,3,4],[0,1,1,0,1,2,2,3,4],[0,1,0,1,1,2,2,3,4],[0,0,1,1,1,2,2,3,4]],
   [[0,1,2,2,3,3,4,4],[0,1,2,3,2,3,4,4],[0,1,1,2,3,3,4,4],[0,1,2,2,3,4,3,4],[0,1,1,2,2,3,4,4],[0,1,2,1,2,3,4,4],[0,1,1,1,2,3,4,4],[0,0,1,2,3,3,4,4],[0,0,1,2,2,3,4,4],[0,1,1,2,3,4,3,4],[0,1,1,2,2,3,3,4],[0,1,0,1,2,3,4,4],[0,1,2,1,2,3,3,4],[0,1,2,3,4,2,3,4],[0,0,1,1,2,3,4,4],[0,1,1,1,2,3,3,4],[0,0,1,2,3,4,3,4],[0,0,1,2,2,3,3,4],[0,1,1,2,3,2,3,4],[0,1,0,1,2,3,3,4],[0,1,2,3,1,2,3,4],[0,0,1,1,2,3,3,4],[0,1,1,1,2,2,3,4],[0,0,1,2,3,2,3,4],[0,1,1,2,1,2,3,4],[0,1,2,0,1,2,3,4],[0,1,0,1,2,2,3,4],[0,1,2,1,1,2,3,4],[0,0,1,1,2,2,3,4],[0,0,1,2,1,2,3,4],[0,1,1,0,1,2,3,4],[0,1,0,1,1,2,3,4],[0,0,1,1,1,2,3,4]],
   [[0,1,1,0,1,2,3,4,2,3,4],[0,1,0,1,1,2,3,4,2,3,4],[0,0,1,1,1,2,3,4,2,3,4]],
   [[0,1,1,1,2,3,4,2,3,4],[0,1,0,1,2,3,4,2,3,4],[0,0,1,1,2,3,4,2,3,4],[0,1,0,1,2,3,1,2,3,4],[0,0,1,1,2,3,1,2,3,4]],
   [[0,1,0,1,2,3,1,2,3,4,4],[0,0,1,1,2,3,1,2,3,4,4]],
   [[0,1,2,3,3,4,4],[0,1,2,2,3,4,4],[0,1,1,2,3,4,4],[0,1,2,3,4,3,4],[0,1,2,2,3,3,4],[0,0,1,2,3,4,4],[0,1,1,2,3,3,4],[0,1,2,3,2,3,4],[0,0,1,2,3,3,4],[0,1,1,2,2,3,4],[0,1,2,1,2,3,4],[0,0,1,2,2,3,4],[0,1,0,1,2,3,4],[0,1,1,1,2,3,4],[0,0,1,1,2,3,4]],
   [[0,1,0,1,2,3,4,1,2,3,4],[0,0,1,1,2,3,4,1,2,3,4]],
   [[0,1,1,2,3,4,1,2,3,4],[0,0,1,2,3,4,1,2,3,4],[0,1,1,2,3,0,1,2,3,4],[0,0,1,2,3,1,1,2,3,4]],
   [[0,1,1,2,3,0,1,2,3,4,4],[0,0,1,2,3,1,1,2,3,4,4]],
   [[0,1,2,3,4,4],[0,1,2,3,3,4],[0,1,2,2,3,4],[0,1,1,2,3,4],[0,0,1,2,3,4]],
   [[0,1,1,2,3,4,0,1,2,3,4],[0,0,1,2,3,4,1,1,2,3,4]],
   [[0,1,2,3,4,0,1,2,3,4],[0,1,2,3,1,0,1,2,3,4],[0,1,2,3,4,1,1,2,3,4],[0,1,2,3,0,1,1,2,3,4]],
   [[0,1,2,3,1,0,1,2,3,4,4],[0,1,2,3,0,1,1,2,3,4,4]],
   [[0,1,2,3,4]],
   [[0,1,2,3,4,1,0,1,2,3,4],[0,1,2,3,4,0,1,1,2,3,4]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem partition1 : Size (Loc [2,3,2,2,2]) 17 := by
  have p : correct [2,3,2,2,2] five1=true := by decide +kernel
  exact sound p

end Rook.Stats

-- Five2
namespace Rook.Stats
open Runs Finite

def five2 : List (List (List Nat)) :=
  [[[0,1,2,3,4,2,1,2,3,4],[0,1,2,3,4,1,2,2,3,4],[0,1,2,3,4,0,1,2,3,4],[0,1,2,3,0,1,2,2,3,4],[0,1,2,0,1,2,2,3,3,4],[0,1,2,3,2,0,1,2,3,4],[0,1,2,2,0,1,2,3,3,4],[0,1,2,0,1,2,2,3,4,4],[0,1,2,0,1,2,3,2,3,4],[0,1,2,2,3,0,1,2,3,4],[0,1,2,2,0,1,2,3,4,4],[0,1,2,0,1,2,3,3,4,4],[0,1,2,3,1,2,2,3,4,4],[0,1,2,3,0,1,2,3,4,4],[0,1,2,0,1,2,3,4,3,4],[0,1,2,2,3,4,1,2,3,4],[0,1,2,2,3,1,2,3,4,4],[0,1,2,2,1,2,3,3,4,4],[0,1,2,3,2,1,2,3,4,4],[0,1,2,2,1,2,3,4,3,4],[0,1,1,2,2,2,3,3,4,4],[0,1,1,2,2,2,3,4,3,4],[0,1,1,2,2,3,4,2,3,4],[0,1,1,2,2,3,2,3,4,4],[0,1,1,2,3,4,2,2,3,4],[0,1,1,2,3,2,2,3,4,4],[0,0,1,2,3,4,1,2,3,4],[0,1,2,1,2,2,3,3,4,4],[0,1,2,1,2,3,2,3,4,4],[0,1,2,1,2,2,3,4,3,4],[0,1,2,1,2,3,4,2,3,4],[0,0,1,2,2,2,3,3,4,4],[0,0,1,2,2,2,3,4,3,4],[0,0,1,2,2,3,4,2,3,4],[0,0,1,2,2,3,2,3,4,4],[0,0,1,2,3,1,2,3,4,4],[0,0,1,2,3,4,2,2,3,4],[0,0,1,2,1,2,3,3,4,4],[0,0,1,2,3,2,2,3,4,4],[0,0,1,2,1,2,3,4,3,4],[0,0,1,2,3,2,1,2,3,4],[0,1,0,1,2,2,3,3,4,4],[0,1,0,1,2,3,2,3,4,4],[0,1,0,1,2,2,3,4,3,4],[0,1,0,1,2,3,4,2,3,4],[0,0,1,1,2,2,3,3,4,4],[0,0,1,1,2,3,2,3,4,4],[0,0,1,1,2,2,3,4,3,4],[0,0,1,1,2,3,4,2,3,4],[0,0,1,2,2,3,1,2,3,4],[0,0,1,2,2,1,2,3,4,4],[0,0,1,2,3,1,2,2,3,4],[0,0,1,2,1,2,2,3,4,4],[0,0,1,2,1,2,3,2,3,4],[0,1,0,1,2,2,2,3,4,4],[0,1,0,1,2,2,3,2,3,4],[0,1,0,1,2,3,2,2,3,4],[0,0,1,1,2,2,2,3,4,4],[0,0,1,1,2,2,3,2,3,4],[0,0,1,1,2,3,2,2,3,4],[0,0,1,2,2,1,2,3,3,4],[0,0,1,2,1,2,2,3,3,4],[0,1,0,1,2,2,2,3,3,4],[0,0,1,1,2,2,2,3,3,4]],
   [[0,0,1,2,3,2,1,2,3,4,4],[0,0,1,2,2,3,1,2,3,4,4],[0,0,1,2,2,1,2,3,4,3,4],[0,0,1,2,3,1,2,2,3,4,4],[0,0,1,2,1,2,2,3,4,3,4],[0,0,1,2,1,2,3,2,3,4,4],[0,1,0,1,2,2,2,3,4,3,4],[0,1,0,1,2,2,3,2,3,4,4],[0,1,0,1,2,3,2,2,3,4,4],[0,0,1,1,2,2,2,3,4,3,4],[0,0,1,1,2,2,3,2,3,4,4],[0,0,1,1,2,3,2,2,3,4,4],[0,0,1,2,2,1,2,3,3,4,4],[0,0,1,2,1,2,2,3,3,4,4],[0,1,0,1,2,2,2,3,3,4,4],[0,0,1,1,2,2,2,3,3,4,4]],
   [[0,1,2,2,3,2,3,4,4],[0,1,2,3,1,2,3,4,4],[0,1,2,0,1,2,3,4,4],[0,1,2,2,2,3,3,4,4],[0,1,2,0,1,2,2,3,4],[0,1,2,3,4,2,2,3,4],[0,1,1,2,2,3,3,4,4],[0,1,1,2,3,2,3,4,4],[0,1,2,2,3,4,2,3,4],[0,1,2,2,0,1,2,3,4],[0,1,2,3,2,2,3,4,4],[0,1,2,2,1,2,3,4,4],[0,1,2,0,1,2,3,3,4],[0,1,2,1,2,3,3,4,4],[0,1,2,2,2,3,4,3,4],[0,1,2,3,1,2,2,3,4],[0,1,2,3,4,1,2,3,4],[0,1,2,3,0,1,2,3,4],[0,1,1,2,2,2,3,4,4],[0,0,1,2,2,3,3,4,4],[0,1,1,2,2,3,4,3,4],[0,0,1,2,3,2,3,4,4],[0,1,1,2,3,4,2,3,4],[0,1,2,2,3,1,2,3,4],[0,1,2,1,2,2,3,4,4],[0,1,2,2,1,2,3,3,4],[0,1,0,1,2,3,3,4,4],[0,1,2,1,2,3,4,3,4],[0,1,2,3,2,1,2,3,4],[0,0,1,2,2,2,3,4,4],[0,1,1,2,2,2,3,3,4],[0,0,1,1,2,3,3,4,4],[0,0,1,2,2,3,4,3,4],[0,1,1,2,2,3,2,3,4],[0,0,1,2,1,2,3,4,4],[0,0,1,2,3,4,2,3,4],[0,1,1,2,3,2,2,3,4],[0,1,0,1,2,2,3,4,4],[0,1,2,1,2,2,3,3,4],[0,1,0,1,2,3,4,3,4],[0,1,2,1,2,3,2,3,4],[0,0,1,1,2,2,3,4,4],[0,0,1,2,2,2,3,3,4],[0,0,1,1,2,3,4,3,4],[0,0,1,2,2,3,2,3,4],[0,0,1,2,3,1,2,3,4],[0,0,1,2,1,2,3,3,4],[0,0,1,2,3,2,2,3,4],[0,1,0,1,2,2,3,3,4],[0,1,0,1,2,3,2,3,4],[0,0,1,1,2,2,3,3,4],[0,0,1,1,2,3,2,3,4],[0,0,1,2,2,1,2,3,4],[0,0,1,2,1,2,2,3,4],[0,1,0,1,2,2,2,3,4],[0,0,1,1,2,2,2,3,4]],
   [[0,1,2,2,3,3,4,4],[0,1,1,2,3,3,4,4],[0,1,2,3,2,3,4,4],[0,1,2,2,2,3,4,4],[0,1,2,2,3,4,3,4],[0,0,1,2,3,3,4,4],[0,1,1,2,2,3,4,4],[0,1,1,2,3,4,3,4],[0,1,2,1,2,3,4,4],[0,1,2,0,1,2,3,4],[0,1,2,3,4,2,3,4],[0,1,2,3,1,2,3,4],[0,1,2,2,2,3,3,4],[0,1,2,2,3,2,3,4],[0,0,1,2,2,3,4,4],[0,0,1,2,3,4,3,4],[0,1,1,2,2,3,3,4],[0,1,1,2,3,2,3,4],[0,1,0,1,2,3,4,4],[0,1,2,1,2,3,3,4],[0,1,2,2,1,2,3,4],[0,1,2,3,2,2,3,4],[0,0,1,1,2,3,4,4],[0,0,1,2,2,3,3,4],[0,0,1,2,3,2,3,4],[0,1,1,2,2,2,3,4],[0,1,0,1,2,3,3,4],[0,1,2,1,2,2,3,4],[0,0,1,1,2,3,3,4],[0,0,1,2,1,2,3,4],[0,0,1,2,2,2,3,4],[0,1,0,1,2,2,3,4],[0,0,1,1,2,2,3,4]],
   [[0,0,1,2,1,2,3,4,2,3,4],[0,1,0,1,2,2,3,4,2,3,4],[0,0,1,1,2,2,3,4,2,3,4]],
   [[0,1,2,3,3,4,4],[0,1,2,2,3,4,4],[0,1,1,2,3,4,4],[0,1,2,3,4,3,4],[0,1,2,2,3,3,4],[0,0,1,2,3,4,4],[0,1,1,2,3,3,4],[0,1,2,3,2,3,4],[0,1,2,2,2,3,4],[0,0,1,2,3,3,4],[0,1,1,2,2,3,4],[0,1,2,1,2,3,4],[0,0,1,2,2,3,4],[0,1,0,1,2,3,4],[0,0,1,1,2,3,4]],
   [[0,0,1,2,2,3,4,1,2,3,4],[0,1,0,1,2,3,4,2,2,3,4],[0,0,1,1,2,3,4,2,2,3,4]],
   [[0,1,2,3,4,4],[0,1,2,3,3,4],[0,1,2,2,3,4],[0,1,1,2,3,4],[0,0,1,2,3,4]],
   [[0,0,1,2,3,4,2,1,2,3,4],[0,0,1,2,3,4,1,2,2,3,4]],
   [[0,1,2,0,1,2,2,3,4,3,4],[0,1,2,0,1,2,3,2,3,4,4],[0,1,2,0,1,2,2,3,3,4,4]],
   [[0,1,2,0,1,2,3,4,2,3,4]],
   [[0,1,2,2,0,1,2,3,4,3,4],[0,1,2,3,0,1,2,2,3,4,4],[0,1,2,2,0,1,2,3,3,4,4]],
   [[0,1,2,3,2,0,1,2,3,4,4],[0,1,2,2,3,0,1,2,3,4,4]],
   [[0,1,2,2,3,4,0,1,2,3,4]],
   [[0,1,2,3,4]],
   [[0,1,2,3,4,0,1,2,2,3,4]],
   [[0,1,2,3,4,2,0,1,2,3,4]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem partition2 : Size (Loc [2,2,3,2,2]) 17 := by
  have p : correct [2,2,3,2,2] five2=true := by decide +kernel
  exact sound p

end Rook.Stats

-- Five3
namespace Rook.Stats
open Runs Finite

def five3 : List (List (List Nat)) :=
  [[[0,0,1,2,3,1,2,3,3,4],[0,1,1,2,3,4,2,3,3,4],[0,0,1,2,3,3,1,2,3,4],[0,1,1,2,3,3,4,2,3,4],[0,0,1,2,3,1,2,3,4,4],[0,1,1,2,3,3,2,3,4,4],[0,0,1,2,3,4,2,3,3,4],[0,0,1,2,3,4,1,2,3,4],[0,1,1,2,3,4,3,2,3,4],[0,1,1,2,2,3,3,3,4,4],[0,1,1,2,2,3,3,4,3,4],[0,0,1,2,3,3,4,2,3,4],[0,1,1,2,2,3,4,3,3,4],[0,0,1,2,3,3,2,3,4,4],[0,1,1,2,3,2,3,3,4,4],[0,0,1,2,3,4,3,2,3,4],[0,1,1,2,3,2,3,4,3,4],[0,1,2,1,2,3,3,3,4,4],[0,1,2,1,2,3,3,4,3,4],[0,1,2,1,2,3,4,3,3,4],[0,0,1,2,2,3,3,3,4,4],[0,0,1,2,2,3,3,4,3,4],[0,0,1,2,2,3,4,3,3,4],[0,0,1,2,3,2,3,3,4,4],[0,0,1,2,3,2,3,4,3,4],[0,1,0,1,2,3,3,3,4,4],[0,1,0,1,2,3,3,4,3,4],[0,1,0,1,2,3,4,2,3,4],[0,1,0,1,2,3,2,3,4,4],[0,1,0,1,2,3,4,3,3,4],[0,0,1,1,2,3,3,3,4,4],[0,0,1,1,2,3,3,4,3,4],[0,0,1,1,2,3,4,2,3,4],[0,0,1,1,2,3,2,3,4,4],[0,0,1,1,2,3,4,3,3,4],[0,0,1,2,1,2,3,3,4,4],[0,0,1,2,1,2,3,4,3,4],[0,1,0,1,2,2,3,3,4,4],[0,1,0,1,2,2,3,4,3,4],[0,1,0,1,2,3,3,2,3,4],[0,1,0,1,2,3,2,3,3,4],[0,0,1,1,2,2,3,3,4,4],[0,0,1,1,2,2,3,4,3,4],[0,0,1,1,2,3,3,2,3,4],[0,0,1,1,2,3,2,3,3,4],[0,0,1,2,1,2,3,3,3,4],[0,1,0,1,2,2,3,3,3,4],[0,0,1,1,2,2,3,3,3,4]],
   [[0,1,0,1,2,3,4,3,2,3,4],[0,0,1,1,2,3,4,3,2,3,4],[0,1,0,1,2,3,3,4,2,3,4],[0,1,0,1,2,3,4,2,3,3,4],[0,1,0,1,2,3,2,3,4,3,4],[0,0,1,1,2,3,3,4,2,3,4],[0,0,1,1,2,3,4,2,3,3,4],[0,0,1,1,2,3,2,3,4,3,4],[0,0,1,2,1,2,3,3,4,3,4],[0,0,1,2,1,2,3,4,3,3,4],[0,1,0,1,2,2,3,3,4,3,4],[0,1,0,1,2,2,3,4,3,3,4],[0,1,0,1,2,3,3,2,3,4,4],[0,1,0,1,2,3,2,3,3,4,4],[0,0,1,1,2,2,3,3,4,3,4],[0,0,1,1,2,2,3,4,3,3,4],[0,0,1,1,2,3,3,2,3,4,4],[0,0,1,1,2,3,2,3,3,4,4],[0,0,1,2,1,2,3,3,3,4,4],[0,1,0,1,2,2,3,3,3,4,4],[0,0,1,1,2,2,3,3,3,4,4]],
   [[0,1,2,0,1,2,3,3,4],[0,1,2,0,1,2,3,4,4],[0,1,2,3,1,2,3,3,4],[0,1,2,3,0,1,2,3,4],[0,1,2,3,3,1,2,3,4],[0,1,2,3,1,2,3,4,4],[0,1,2,3,4,2,3,3,4],[0,1,2,3,4,1,2,3,4],[0,1,2,3,3,4,2,3,4],[0,1,2,3,3,2,3,4,4],[0,1,2,2,3,3,3,4,4],[0,1,2,3,4,3,2,3,4],[0,1,2,2,3,3,4,3,4],[0,1,1,2,3,4,2,3,4],[0,1,1,2,3,3,3,4,4],[0,1,1,2,3,3,4,3,4],[0,1,2,2,3,4,3,3,4],[0,1,2,3,2,3,3,4,4],[0,1,2,3,2,3,4,3,4],[0,1,1,2,2,3,3,4,4],[0,1,1,2,2,3,4,3,4],[0,0,1,2,3,1,2,3,4],[0,0,1,2,3,4,2,3,4],[0,0,1,2,3,3,3,4,4],[0,0,1,2,3,3,4,3,4],[0,1,1,2,3,2,3,4,4],[0,1,1,2,3,3,2,3,4],[0,1,1,2,3,4,3,3,4],[0,1,2,1,2,3,3,4,4],[0,1,2,1,2,3,4,3,4],[0,0,1,2,2,3,3,4,4],[0,0,1,2,2,3,4,3,4],[0,1,1,2,2,3,3,3,4],[0,0,1,2,3,2,3,4,4],[0,0,1,2,3,3,2,3,4],[0,0,1,2,3,4,3,3,4],[0,1,1,2,3,2,3,3,4],[0,1,0,1,2,3,3,4,4],[0,1,0,1,2,3,4,3,4],[0,1,2,1,2,3,3,3,4],[0,0,1,1,2,3,3,4,4],[0,0,1,1,2,3,4,3,4],[0,0,1,2,2,3,3,3,4],[0,0,1,2,1,2,3,4,4],[0,0,1,2,3,2,3,3,4],[0,1,0,1,2,2,3,4,4],[0,1,0,1,2,3,2,3,4],[0,1,0,1,2,3,3,3,4],[0,0,1,1,2,2,3,4,4],[0,0,1,1,2,3,2,3,4],[0,0,1,1,2,3,3,3,4],[0,0,1,2,1,2,3,3,4],[0,1,0,1,2,2,3,3,4],[0,0,1,1,2,2,3,3,4]],
   [[0,1,2,0,1,2,3,4],[0,1,2,3,1,2,3,4],[0,1,2,3,4,2,3,4],[0,1,2,3,3,3,4,4],[0,1,2,3,3,4,3,4],[0,1,2,2,3,3,4,4],[0,1,2,2,3,4,3,4],[0,1,1,2,3,3,4,4],[0,1,2,3,2,3,4,4],[0,1,2,3,3,2,3,4],[0,1,2,3,4,3,3,4],[0,1,2,2,3,3,3,4],[0,1,1,2,2,3,4,4],[0,0,1,2,3,3,4,4],[0,1,1,2,3,4,3,4],[0,1,1,2,3,3,3,4],[0,1,2,1,2,3,4,4],[0,1,2,3,2,3,3,4],[0,0,1,2,2,3,4,4],[0,1,1,2,2,3,3,4],[0,0,1,2,3,4,3,4],[0,0,1,2,3,3,3,4],[0,1,1,2,3,2,3,4],[0,1,0,1,2,3,4,4],[0,1,2,1,2,3,3,4],[0,0,1,1,2,3,4,4],[0,0,1,2,2,3,3,4],[0,0,1,2,3,2,3,4],[0,1,0,1,2,3,3,4],[0,0,1,1,2,3,3,4],[0,0,1,2,1,2,3,4],[0,1,0,1,2,2,3,4],[0,0,1,1,2,2,3,4]],
   [[0,1,2,3,3,4,4],[0,1,2,2,3,4,4],[0,1,1,2,3,4,4],[0,1,2,3,4,3,4],[0,1,2,3,3,3,4],[0,1,2,2,3,3,4],[0,0,1,2,3,4,4],[0,1,1,2,3,3,4],[0,1,2,3,2,3,4],[0,0,1,2,3,3,4],[0,1,1,2,2,3,4],[0,1,2,1,2,3,4],[0,0,1,2,2,3,4],[0,1,0,1,2,3,4],[0,0,1,1,2,3,4]],
   [[0,0,1,2,3,1,2,3,4,3,4],[0,0,1,2,3,1,2,3,3,4,4]],
   [[0,0,1,2,3,4,1,2,3,3,4],[0,0,1,2,3,3,1,2,3,4,4]],
   [[0,0,1,2,3,4,3,1,2,3,4],[0,0,1,2,3,3,4,1,2,3,4]],
   [[0,1,2,3,4,4],[0,1,2,3,3,4],[0,1,2,2,3,4],[0,1,1,2,3,4],[0,0,1,2,3,4]],
   [[0,1,2,3,1,2,3,3,4,4],[0,1,2,3,1,2,3,4,3,4],[0,1,2,0,1,2,3,3,4,4],[0,1,2,0,1,2,3,4,3,4],[0,1,2,0,1,2,3,3,3,4]],
   [[0,1,2,0,1,2,3,3,4,3,4],[0,1,2,0,1,2,3,4,3,3,4],[0,1,2,0,1,2,3,3,3,4,4]],
   [[0,1,2,3,3,1,2,3,4,4],[0,1,2,3,0,1,2,3,4,4],[0,1,2,3,4,1,2,3,3,4],[0,1,2,3,0,1,2,3,3,4]],
   [[0,1,2,3,0,1,2,3,4,3,4],[0,1,2,3,0,1,2,3,3,4,4]],
   [[0,1,2,3,4,3,1,2,3,4],[0,1,2,3,3,4,1,2,3,4],[0,1,2,3,4,0,1,2,3,4],[0,1,2,3,3,0,1,2,3,4]],
   [[0,1,2,3,4,0,1,2,3,3,4],[0,1,2,3,3,0,1,2,3,4,4]],
   [[0,1,2,3,4,3,0,1,2,3,4],[0,1,2,3,3,4,0,1,2,3,4]],
   [[0,1,2,3,4]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem partition3 : Size (Loc [2,2,2,3,2]) 17 := by
  have p : correct [2,2,2,3,2] five3=true := by decide +kernel
  exact sound p

end Rook.Stats

-- Five4
namespace Rook.Stats
open Runs Finite

def five4 : List (List (List Nat)) :=
  [[[0,0,1,2,3,1,2,3,4],[0,1,1,2,3,4,2,3,4],[0,1,2,2,3,4,4,3,4],[0,1,2,2,3,3,4,4,4],[0,0,1,2,3,4,2,3,4],[0,1,1,2,3,4,4,3,4],[0,1,1,2,3,3,4,4,4],[0,1,2,2,3,4,3,4,4],[0,1,2,3,2,3,4,4,4],[0,1,1,2,2,3,4,4,4],[0,0,1,2,3,4,4,3,4],[0,0,1,2,3,3,4,4,4],[0,1,1,2,3,4,3,4,4],[0,1,2,1,2,3,4,4,4],[0,1,1,2,2,3,3,4,4],[0,0,1,2,2,3,4,4,4],[0,1,1,2,2,3,4,3,4],[0,0,1,2,3,4,3,4,4],[0,1,1,2,3,2,3,4,4],[0,1,2,1,2,3,3,4,4],[0,1,0,1,2,3,4,4,4],[0,1,2,1,2,3,4,3,4],[0,0,1,2,2,3,3,4,4],[0,0,1,1,2,3,4,4,4],[0,0,1,2,2,3,4,3,4],[0,0,1,2,3,2,3,4,4],[0,1,0,1,2,3,3,4,4],[0,1,0,1,2,3,4,3,4],[0,0,1,1,2,3,3,4,4],[0,0,1,1,2,3,4,3,4],[0,0,1,2,1,2,3,4,4],[0,1,0,1,2,2,3,4,4],[0,1,0,1,2,3,2,3,4],[0,0,1,1,2,2,3,4,4],[0,0,1,1,2,3,2,3,4],[0,0,1,2,1,2,3,3,4],[0,1,0,1,2,2,3,3,4],[0,0,1,1,2,2,3,3,4]],
   [[0,1,1,2,2,3,4,4,3,4],[0,1,0,1,2,3,4,2,3,4],[0,1,2,1,2,3,4,4,3,4],[0,1,1,2,2,3,3,4,4,4],[0,0,1,1,2,3,4,2,3,4],[0,0,1,2,2,3,4,4,3,4],[0,1,1,2,2,3,4,3,4,4],[0,1,1,2,3,2,3,4,4,4],[0,1,2,1,2,3,3,4,4,4],[0,1,0,1,2,3,4,4,3,4],[0,1,2,1,2,3,4,3,4,4],[0,0,1,2,2,3,3,4,4,4],[0,0,1,1,2,3,4,4,3,4],[0,0,1,2,2,3,4,3,4,4],[0,0,1,2,3,2,3,4,4,4],[0,1,0,1,2,3,3,4,4,4],[0,1,0,1,2,3,4,3,4,4],[0,0,1,1,2,3,3,4,4,4],[0,0,1,1,2,3,4,3,4,4],[0,0,1,2,1,2,3,4,3,4],[0,0,1,2,1,2,3,4,4,4],[0,1,0,1,2,2,3,4,3,4],[0,1,0,1,2,2,3,4,4,4],[0,1,0,1,2,3,2,3,4,4],[0,0,1,1,2,2,3,4,3,4],[0,0,1,1,2,2,3,4,4,4],[0,0,1,1,2,3,2,3,4,4],[0,0,1,2,1,2,3,3,4,4],[0,1,0,1,2,2,3,3,4,4],[0,0,1,1,2,2,3,3,4,4]],
   [[0,0,1,2,1,2,3,4,4,3,4],[0,0,1,2,1,2,3,4,3,4,4],[0,1,0,1,2,2,3,4,4,3,4],[0,1,0,1,2,2,3,4,3,4,4],[0,1,0,1,2,3,2,3,4,4,4],[0,0,1,1,2,2,3,4,4,3,4],[0,0,1,1,2,2,3,4,3,4,4],[0,0,1,1,2,3,2,3,4,4,4],[0,0,1,2,1,2,3,3,4,4,4],[0,1,0,1,2,2,3,3,4,4,4],[0,0,1,1,2,2,3,3,4,4,4]],
   [[0,1,2,0,1,2,3,4],[0,1,2,3,1,2,3,4],[0,1,2,3,4,2,3,4],[0,1,2,3,4,4,3,4],[0,1,2,3,3,4,4,4],[0,1,2,2,3,4,4,4],[0,1,2,3,4,3,4,4],[0,1,2,2,3,3,4,4],[0,1,1,2,3,4,4,4],[0,1,1,2,3,3,4,4],[0,1,2,2,3,4,3,4],[0,1,2,3,2,3,4,4],[0,1,1,2,2,3,4,4],[0,0,1,2,3,4,4,4],[0,0,1,2,3,3,4,4],[0,1,1,2,3,4,3,4],[0,1,2,1,2,3,4,4],[0,0,1,2,2,3,4,4],[0,1,1,2,2,3,3,4],[0,0,1,2,3,4,3,4],[0,1,1,2,3,2,3,4],[0,1,0,1,2,3,4,4],[0,1,2,1,2,3,3,4],[0,0,1,1,2,3,4,4],[0,0,1,2,2,3,3,4],[0,0,1,2,3,2,3,4],[0,1,0,1,2,3,3,4],[0,0,1,1,2,3,3,4],[0,0,1,2,1,2,3,4],[0,1,0,1,2,2,3,4],[0,0,1,1,2,2,3,4]],
   [[0,1,2,3,4,4,4],[0,1,2,3,3,4,4],[0,1,2,2,3,4,4],[0,1,1,2,3,4,4],[0,1,2,3,4,3,4],[0,1,2,2,3,3,4],[0,0,1,2,3,4,4],[0,1,1,2,3,3,4],[0,1,2,3,2,3,4],[0,0,1,2,3,3,4],[0,1,1,2,2,3,4],[0,1,2,1,2,3,4],[0,0,1,2,2,3,4],[0,1,0,1,2,3,4],[0,0,1,1,2,3,4]],
   [[0,1,0,1,2,3,4,2,3,4,4],[0,0,1,1,2,3,4,2,3,4,4]],
   [[0,1,0,1,2,3,4,4,2,3,4],[0,0,1,1,2,3,4,4,2,3,4]],
   [[0,1,1,2,3,4,2,3,4,4],[0,0,1,2,3,4,2,3,4,4],[0,0,1,2,3,1,2,3,4,4]],
   [[0,0,1,2,3,1,2,3,4,4,4]],
   [[0,1,2,3,4,4],[0,1,2,3,3,4],[0,1,2,2,3,4],[0,1,1,2,3,4],[0,0,1,2,3,4]],
   [[0,1,1,2,3,4,4,2,3,4],[0,0,1,2,3,4,4,2,3,4],[0,0,1,2,3,4,1,2,3,4]],
   [[0,0,1,2,3,4,1,2,3,4,4]],
   [[0,0,1,2,3,4,4,1,2,3,4]],
   [[0,1,2,3,4,2,3,4,4],[0,1,2,3,1,2,3,4,4],[0,1,2,0,1,2,3,4,4],[0,1,2,0,1,2,3,3,4]],
   [[0,1,2,3,1,2,3,4,4,4],[0,1,2,0,1,2,3,4,3,4],[0,1,2,0,1,2,3,4,4,4],[0,1,2,0,1,2,3,3,4,4]],
   [[0,1,2,0,1,2,3,4,4,3,4],[0,1,2,0,1,2,3,4,3,4,4],[0,1,2,0,1,2,3,3,4,4,4]],
   [[0,1,2,3,4,4,2,3,4],[0,1,2,3,4,1,2,3,4],[0,1,2,3,0,1,2,3,4]],
   [[0,1,2,3,4,1,2,3,4,4],[0,1,2,3,0,1,2,3,4,4]],
   [[0,1,2,3,0,1,2,3,4,4,4]],
   [[0,1,2,3,4]],
   [[0,1,2,3,4,4,1,2,3,4],[0,1,2,3,4,0,1,2,3,4]],
   [[0,1,2,3,4,0,1,2,3,4,4]],
   [[0,1,2,3,4,4,0,1,2,3,4]]]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem partition4 : Size (Loc [2,2,2,2,3]) 23 := by
  have p : correct [2,2,2,2,3] five4=true := by decide +kernel
  exact sound p

end Rook.Stats

-- Catalog
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A : Code} {d b s : Nat}

def tuples (b : Nat) : Nat → List Code
  | 0 => [[]]
  | d+1 => heads (List.range' 2 (b-1)) (tuples b d)

def domain (b s d : Nat) := (tuples b d).filter (fun A => A.sum≤s)

theorem domain_lists (b s d : Nat) :
    Lists (fun A => A.length=d ∧ (∀ i∈A, 2≤i ∧ i≤b) ∧ A.sum≤s) (domain b s d) := by
  have g : (tuples b d).Nodup ∧ ∀ A, A∈tuples b d ↔
      A.length=d ∧ (∀ i∈A,2≤i ∧ i≤b) := by
    induction d with
    | zero =>
      refine ⟨by simp [tuples],?_⟩
      intro A;cases A <;> simp [tuples]
    | succ d ih =>
      refine ⟨heads_nd (List.nodup_range' 1) ih.1,?_⟩
      intro A
      cases A with
      | nil => simp [tuples,heads]
      | cons i A =>
        have l : i∈List.range' 2 (b-1) ↔ 2≤i ∧ i≤b := by
          rw [List.mem_range'];simp only [Nat.one_mul]
          exact ⟨by rintro ⟨j,h,e⟩;omega,fun g => ⟨i-2,by omega,by omega⟩⟩
        simp only [tuples,heads,List.mem_flatMap,List.mem_map,List.cons.injEq,
          exists_eq_right_right,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
        have := ih.2 A
        grind
  exact ⟨List.Pairwise.filter _ g.1,by simp [domain,g.2,and_assoc]⟩

def cuts (A : Code) := (List.range A.length).flatMap (fun i =>
  ([1,2] : Code).filterMap (fun k =>
    if 0<i ∧ i+k<A.length ∧ (A.drop i).take k=List.replicate k 2 then some (i,k) else none))

theorem cuts_list (A : Code) :
    Lists (fun z : Index => 0<z.1 ∧ z.1+z.2<A.length ∧ (z.2=1 ∨ z.2=2) ∧
      (A.drop z.1).take z.2=List.replicate z.2 2) (cuts A) := by
  constructor
  · unfold cuts
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      simp only [List.filterMap_cons,List.filterMap_nil]
      repeat' split
      all_goals simp <;> grind
    apply List.Pairwise.imp _ List.nodup_range
    intro i j h x t y s eq
    obtain ⟨_,_,b⟩ := List.mem_filterMap.mp t
    obtain ⟨_,_,c⟩ := List.mem_filterMap.mp s
    split at b <;> split at c <;> grind
  rintro ⟨i,k⟩
  simp only [cuts,List.mem_flatMap,List.mem_filterMap,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_range]
  constructor
  · rintro ⟨a,_,r,f,g⟩
    split at g <;> grind
  intro h
  exact ⟨i,by omega,k,h.2.2.1,by rw [ite_eq_left ⟨h.1,h.2.1,h.2.2.2⟩]⟩

def testSet (d : Nat) := (domain 3 13 d).filter (fun A => !(cuts A).isEmpty)

def shortRow (d : Nat) :=
  let l := domain 6 15 d
  (l.length,(l.map boxNum).sum,(l.map shortNum).sum)

def wideRow (d : Nat) :=
  let l := testSet d
  (l.length,(l.map (fun A => (cuts A).length)).sum,(l.map boxNum).sum)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem short_rows : [1,2,3,4].map shortRow=
    [(5,20,20),(25,3341,175),(115,371165,1476),(270,1152708,6442)] := by decide +kernel

theorem wide_rows : [5,6].map wideRow=[(25,61,14975),(7,39,3275)] := by decide +kernel

end Rook.Stats

-- AllRuns
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {A B H : Code} {L : List Code}

theorem double_count (a : Doubled A) : Size (Loc A) (Tiles.number A.length) := by
  let P := fun s => ∃ u, Tiles.Double 0 A.length u ∧ Tiles.scan 0 u=s
  have z (s : Code) : ∃ u, P s → Part A u ∧ Tiles.scan 0 u=s := by
    by_cases t : P s
    · obtain ⟨u,p,r⟩ := t
      exact ⟨u,fun _ => ⟨(doubled_iff a _).mpr p,r⟩⟩
    exact ⟨[],fun p => False.elim (t p)⟩
  let w := fun s => Classical.choose (z s)
  have g (s) (p : P s) : Part A (w s) ∧ Tiles.scan 0 (w s)=s := Classical.choose_spec (z s) p
  apply ((Tiles.counted A.length).image (fun s => Walk (D A) (w s)) (by
    intro s p t q e
    have h := (doubled_test a (g s p).1 (g t q).1).mp (path_eq.mp e)
    rwa [(g s p).2,(g t q).2] at h)).congr
  intro C
  constructor
  · rintro ⟨s,p,rfl⟩
    exact ⟨_,(g s p).1,fun _ => .rfl⟩
  rintro ⟨u,p,r⟩
  have h : P (Tiles.scan 0 u) := ⟨_,(doubled_iff a _).mp p,rfl⟩
  have f := g _ h
  exact ⟨_,h,(path_eq.mpr ((doubled_test a f.1 p).mpr f.2)).trans
    (funext fun x => propext (r x).symm)⟩

theorem five_double : Size (Loc [2,2,2,2,2]) 16 := by
  have h := double_count (A:=[2,2,2,2,2]) (by simp [Doubled])
  obtain ⟨a,b,c,f⟩ := Tiles.coefficients
  have f0 : Tiles.number 3 + Tiles.number 1=2*Tiles.number 2+Tiles.number 0 := f 0
  have f1 : Tiles.number 4 + Tiles.number 2=2*Tiles.number 3+Tiles.number 1 := f 1
  have f2 : Tiles.number 5 + Tiles.number 3=2*Tiles.number 4+Tiles.number 2 := f 2
  have e : Tiles.number 5=16 := by omega
  change Size _ (Tiles.number 5) at h
  rwa [e] at h

def localNum (A : Code) :=
  if A.length≤4 then shortNum A else
  if A.sum=10 then 16 else
  if freq A 0=3 ∨ freq A 4=3 then 23 else 17

theorem runs_small (a : Thick A) (l : A.sum≤11) : Size (Loc A) (localNum A) := by
  by_cases h : A.length≤4
  · rw [localNum,ite_eq_left h];exact short_count a h
  have := a.sum
  have d : A.length=5 := by omega
  match A with
  | [i,j,k,m,t] =>
    obtain ⟨p,q,r,s,u⟩ : 2≤i ∧ 2≤j ∧ 2≤k ∧ 2≤m ∧ 2≤t := by simpa [Thick] using a
    simp only [List.sum_cons,List.sum_nil] at l
    have e : (i=2 ∧ j=2 ∧ k=2 ∧ m=2 ∧ t=2) ∨
        (i=3 ∧ j=2 ∧ k=2 ∧ m=2 ∧ t=2) ∨
        (i=2 ∧ j=3 ∧ k=2 ∧ m=2 ∧ t=2) ∨
        (i=2 ∧ j=2 ∧ k=3 ∧ m=2 ∧ t=2) ∨
        (i=2 ∧ j=2 ∧ k=2 ∧ m=3 ∧ t=2) ∨
        (i=2 ∧ j=2 ∧ k=2 ∧ m=2 ∧ t=3) := by omega
    rcases e with t|t|t|t|t|t <;> rcases t with ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact five_double
    · exact partition0
    · exact partition1
    · exact partition2
    · exact partition3
    · exact partition4
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at d

theorem sum_positive (p : Positive A) (h : A≠[]) : 0<A.sum :=
  Nat.lt_of_lt_of_le (List.length_pos_iff.mpr h) (positive_length p)

theorem list_counts (p : Plan B L H) (s : B.sum≤13) : Counts L (L.map localNum) := by
  induction p with
  | high => exact True.intro
  | cut A a p ih =>
    have := sum_positive p.valid.1 p.valid.2
    rw [List.sum_append,List.sum_cons] at s
    exact ⟨runs_small a (by omega),ih (by omega)⟩

def componentNum (A : Code) := ((parse A).1.map localNum).prod

theorem profile_count (p : Positive A) (e : A≠[]) (s : A.sum≤13) :
    Size (Comps A) (componentNum A) := by
  obtain ⟨L,H,h⟩ := exists_plan p e
  rw [componentNum,parse_eq h]
  exact component_count h (list_counts h s)

end Rook.Stats

-- Profiles
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {n : Nat} {A u : Code}

def more : Code → Code
  | [] => []
  | a::A => (a+1)::A

def profiles : Nat → List Code
  | 0 => [[1]]
  | n+1 => (profiles n).map (List.cons 1) ++ (profiles n).map more

theorem profile_nd (n : Nat) : (profiles n).Nodup ∧
    (∀ A∈profiles n, Positive A ∧ A.sum=n+1) := by
  induction n with
  | zero => simp [profiles,Positive]
  | succ n ih =>
    rw [profiles]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨List.pairwise_map.mpr (List.Pairwise.imp
        (fun h e => h (List.cons.inj e).2) ih.1),?_,?_⟩
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ ih.1
        intro A B e h
        cases A <;> cases B <;> simp_all only [more,List.cons.injEq,Nat.succ.injEq] <;> grind
      intro x h y g e
      obtain ⟨A,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨B,b,rfl⟩ := List.mem_map.mp g
      cases B with
      | nil => contradiction
      | cons a B =>
        have := (ih.2 _ b).1 a (.head _)
        simp [more] at e;omega
    intro A h
    rcases List.mem_append.mp h with f|f
    · obtain ⟨B,b,rfl⟩ := List.mem_map.mp f
      obtain ⟨p,g⟩ := ih.2 B b
      exact ⟨List.forall_mem_cons.mpr ⟨Nat.le_refl _,p⟩,by simp [g];omega⟩
    obtain ⟨B,b,rfl⟩ := List.mem_map.mp f
    obtain ⟨p,g⟩ := ih.2 B b
    cases B with
    | nil => simp at g
    | cons a B =>
      simp at g
      exact ⟨List.forall_mem_cons.mpr ⟨by omega,fun _ m => p _ (.tail _ m)⟩,by simp [more];omega⟩

theorem profile_lists (n : Nat) : Lists (fun A => Positive A ∧ A.sum=n+1) (profiles n) := by
  refine ⟨(profile_nd n).1,fun A => ⟨(profile_nd n).2 A,?_⟩⟩
  rintro ⟨p,e⟩
  induction n generalizing A with
  | zero =>
    cases A with
    | nil => contradiction
    | cons a A =>
      have h := p a (.head _)
      have := positive_length (B:=A) (fun _ i => p _ (.tail _ i))
      rw [List.sum_cons] at e
      have z : A=[] := List.length_eq_zero_iff.mp (by omega)
      simp [profiles,z,show a=1 by omega]
  | succ n ih =>
    rw [profiles,List.mem_append]
    cases A with
    | nil => simp at e
    | cons a A =>
      have h := p a (.head _)
      have r : Positive A := fun _ i => p _ (.tail _ i)
      rw [List.sum_cons] at e
      by_cases b : a=1
      · subst a;exact .inl (List.mem_map.mpr ⟨A,ih A r (by omega),rfl⟩)
      exact .inr (List.mem_map.mpr ⟨(a-1)::A,ih ((a-1)::A)
        (List.forall_mem_cons.mpr ⟨by omega,r⟩) (by simp;omega),by simp [more];omega⟩)

theorem profiled (l : u.length=n+1) (b : Census.Bounds 0 u) :
    ∃ A∈profiles n, Global A u := by
  let m := u.max (by intro z;simp [z] at l)
  have h : Under (m+1) u := fun _ e => Nat.lt_succ_of_le (List.le_max_of_mem e)
  let A := contentOf (m+1) u
  have f : Content A u := by
    intro i
    by_cases g : i<m+1
    · exact (freq_of (fun i => u.count i) g).symm
    have k : A.length≤i := by simp [A,contentOf];omega
    rw [count_low h (by omega),freq,List.getElem?_eq_none k];rfl
  refine ⟨A,((profile_lists n).2 _).mpr ⟨?_,(content_length f).symm.trans l⟩,root.mpr ⟨f,b⟩⟩
  intro a e
  obtain ⟨i,g,rfl⟩ := List.mem_map.mp e
  have t := List.mem_range.mp g
  apply List.count_pos_iff.mpr
  by_cases w : i∈u
  · exact w
  have d : m<i := confined (Nat.zero_le _) w b _ (List.max_mem _)
  omega

theorem profile_uniq {B : Code} (p : Positive A) (q : Positive B) (v : Global A u)
    (w : Global B u) : A=B := by
  have l {C D : Code} (a : Positive C) (h : Content C u) (g : Content D u) :
      C.length≤D.length := by
    by_cases b : C.length≤D.length
    · exact b
    have e : D.length<C.length := by omega
    have r := h D.length
    rw [g,freq,freq,List.getElem?_eq_getElem e] at r
    have := a _ (List.getElem_mem e)
    simp at r;omega
  have eq := Nat.le_antisymm (l p v.1 w.1) (l q w.1 v.1)
  exact (profile_key (A:=A) rfl v.1).symm.trans (profile_key eq.symm w.1)

end Rook.Stats

-- Results
namespace Rook.Stats
open Rook.Insert Runs Finite
variable {n : Nat} {A u : Code}

def supportedCase (A : Code) :=
  (parse A).1.all (fun B => decide (B.length≤4) || B.all (fun i => i==2))

theorem supported_iff (A : Code) :
    supportedCase A=true ↔ ∀ B∈(parse A).1, Direct B := by
  simp [supportedCase,Direct,Doubled]

theorem direct_agreement (p : Positive A) (e : A≠[]) (s : supportedCase A=true)
    {v : Code} (f : Global A u) (g : Global A v) :
    Walk (G A) u v ↔ classify A u=classify A v := by
  obtain ⟨L,H,h⟩ := exists_plan p e
  apply classify_iff h _ f g
  rw [supported_iff,parse_eq h] at s
  exact s

def censusRow (n : Nat) :=
  let ps := profiles n
  let cc := ps.map componentNum
  [rootCount (n+1) 0,ps.length,motifs n 0 [],cc.sum,cc.countP (fun a => a>1),
    cc.max?.getD 0,((ps.filter supportedCase).map highCount).sum]

theorem census_exact (n : Nat) (b : n+1≤13) : ∀ A∈profiles n,
    Size (Global A) (highCount A) ∧ Size (Comps A) (componentNum A) := by
  intro B h
  obtain ⟨p,l⟩ := (profile_nd n).2 _ h
  exact ⟨high_count B p,profile_count p (by intro e;simp [e] at l) (by omega)⟩

set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

theorem complete_rows : (List.range 13).map censusRow=[
    [1,1,1,1,0,1,1],
    [2,2,2,2,0,1,2],
    [5,4,4,4,0,1,5],
    [14,8,10,9,1,2,14],
    [42,16,27,21,4,3,42],
    [132,32,76,50,12,4,132],
    [429,64,221,120,31,5,429],
    [1430,128,656,290,74,6,1430],
    [4862,256,1979,704,168,9,4862],
    [16796,512,6048,1716,369,12,16796],
    [58786,1024,18680,4195,792,16,58786],
    [208012,2048,58206,10279,1672,22,208012],
    [742900,4096,182705,25230,3487,29,740956]] := by decide +kernel

end Rook.Stats

-- SummaryRows
namespace Rook.Stats
open Rook.Insert Runs Finite

def totalRows (l : List (Nat × Nat × Nat)) :=
  ((l.map Prod.fst).sum,(l.map fun a => a.2.1).sum,(l.map fun a => a.2.2).sum)

theorem short_totals :
    totalRows ([1,2,3,4].map shortRow)=(415,1527234,8113) := by
  rw [short_rows];decide +kernel

theorem wide_totals : totalRows ([5,6].map wideRow)=(32,100,18250) := by
  rw [wide_rows];decide +kernel

theorem short_exact {d : Nat} (s : d≤4) (A : Code) (h : A∈domain 6 15 d) :
    Size (Part A) (boxNum A) ∧ Size (Loc A) (shortNum A) := by
  obtain ⟨l,q,_⟩ := ((domain_lists _ _ _).2 A).mp h
  exact ⟨part_count A,short_count (fun i e => (q i e).1) (by omega)⟩

theorem wide_exact (d : Nat) (A : Code) :
    A∈testSet d ↔ A.length=d ∧ (∀ i∈A, 2≤i ∧ i≤3) ∧ A.sum≤13 ∧
      ∃ z : Index, 0<z.1 ∧ z.1+z.2<A.length ∧ (z.2=1 ∨ z.2=2) ∧
      (A.drop z.1).take z.2=List.replicate z.2 2 := by
  rw [testSet,List.mem_filter,(domain_lists 3 13 d).2]
  simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨l,b,e⟩,g⟩
    obtain ⟨z,t⟩ := List.exists_mem_of_ne_nil _ g
    exact ⟨l,b,e,z,((cuts_list _).2 z).mp t⟩
  rintro ⟨l,b,e,z,t⟩
  exact ⟨⟨l,b,e⟩,fun g => by have := ((cuts_list _).2 z).mpr t;simp [g] at this⟩

theorem table_meaning (n : Nat) (s : n+1≤13) :
    Size (fun u : Code => u.length=n+1 ∧ Census.Bounds 0 u) (rootCount (n+1) 0) ∧
    Lists (fun A => Positive A ∧ A.sum=n+1) (profiles n) ∧
    Size (ProfileLayout (n+1)) (motifs n 0 []) ∧
    (∀ A∈profiles n, Size (Global A) (highCount A) ∧ Size (Comps A) (componentNum A)) ∧
    (∀ A∈profiles n, supportedCase A=true → ∀ u v, Global A u → Global A v →
      (Walk (G A) u v ↔ classify A u=classify A v)) := by
  refine ⟨root_size _ _,profile_lists _,layout_size _,census_exact _ s,?_⟩
  intro A m g u v f h
  obtain ⟨a,b⟩ := (profile_nd n).2 A m
  exact direct_agreement a (by intro e;simp [e] at b) g f h

end Rook.Stats

-- Boards
namespace Rook.Model
variable {n : Nat} {x y h : Word n}

def Board (h : Word n) := ∀ i j, j.val=i.val+1 → h i≤h j
def Bounded (h : Word n) := ∀ i, h i≤i.val
def complement (h : Word n) : Word n := fun i => i.val-h i
def signed (h : Word n) : Fin n → Int := fun i => (i.val : Int)-h i
def pad (p : Nat) (h : Word n) : Word (p+n) := Fin.addCases (fun _ => 0) h

theorem padding (p : Nat) (h : Word n) :
    (∀ i : Fin p, signed (pad p h) (i.castAdd n)=i.val) ∧
    (∀ i : Fin n, signed (pad p h) (i.natAdd p)=signed h i+p) := by
  constructor <;> intro i <;> simp [signed,pad] <;> omega

theorem pad_ok (p : Nat) (b : Board h) (l : ∀ i, h i≤p) :
    Board (pad p h) ∧ Bounded (pad p h) := by
  constructor
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [pad]
    all_goals intro e;first | omega | exact b _ _ (by omega)
  intro i
  cases i using Fin.addCases <;> simp [pad]
  rename_i i
  have := l i;omega

theorem pad_exists (b : Board h) : ∃ p, Board (pad p h) ∧ Bounded (pad p h) := by
  by_cases g : List.ofFn h=[]
  · have e : n=0 := by simpa using congrArg List.length g
    exact ⟨0,pad_ok 0 b (fun i => by have := i.isLt;omega)⟩
  exact ⟨(List.ofFn h).max g,pad_ok _ b (fun i =>
    List.le_max_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩

theorem board_word (b : Board h) (l : Bounded h) :
    Legal (complement h) ∧ complement (complement h)=h := by
  refine ⟨⟨fun i e => by simp [complement,e],?_⟩,funext fun i => Nat.sub_sub_self (l i)⟩
  intro i j e
  have := b i j e
  unfold complement;omega

theorem word_board (f : Legal x) :
    Board (complement x) ∧ Bounded (complement x) ∧ complement (complement x)=x := by
  refine ⟨?_,fun _ => Nat.sub_le _ _,funext fun i => Nat.sub_sub_self (root_bound f i)⟩
  intro i j e
  have := f.2 i j e
  unfold complement;omega

def Transfer (h k : Word n) :=
  ∃ i j, h i≠k i ∧ h j≠k j ∧ i≠j ∧ h i+h j=k i+k j ∧
    ∀ a, a≠i → a≠j → h a=k a

theorem transfer (l : Legal x) (r : Legal y) (e : mult x=mult y) :
    Edge x y ↔ Transfer (complement x) (complement y) := by
  constructor
  · rintro ⟨_,_,i,j,g,rfl⟩
    have d : i≠j := by intro t;exact g (by rw [t])
    have := root_bound l i
    have := root_bound l j
    have b := root_bound r i
    have c := root_bound r j
    simp only [swap,flip_left,flip_right] at b c
    refine ⟨i,j,?_,?_,d,?_,fun a p q => by simp [complement,swap,flipAt,p,q]⟩ <;>
      simp only [complement,swap,flip_left,flip_right] <;> omega
  rintro ⟨i,j,a,b,d,_,t⟩
  have f : x i≠y i := fun g => a (by simp [complement,g])
  have k (s : Fin n) (p : s≠i) (q : s≠j) : x s=y s := by
    have := t s p q
    have := root_bound l s
    have := root_bound r s
    unfold complement at *;omega
  have m (a b : Fin n) (p : x a≠y a) (u : ∀ s, s≠a → s≠b → x s=y s) : y b=x a := by
    obtain ⟨s,g,z⟩ := donor (p:=fun s => x s=x a) (q:=fun s => y s=x a)
      (show mult x (x a)≤mult y (x a) by rw [e];exact Nat.le_refl _) a rfl p.symm
    by_cases w : s=b
    · rwa [←w]
    exact False.elim (z ((u _ (by rintro rfl;exact p g.symm) w).trans g))
  have v := m i j f k
  have w := m j i (fun g => b (by simp [complement,g])) (fun _ p q => k _ q p)
  refine ⟨l,r,i,j,fun g => f (g.trans w.symm),?_⟩
  funext s
  by_cases a : s=i
  · simp [a,swap,w]
  by_cases b : s=j
  · simp [b,swap,v]
  simp [swap,flipAt,a,b,k s a b]

end Rook.Model

-- LeastRepair
namespace Rook
variable {n : Nat}

def First (P : Fin n → Prop) (i : Fin n) := P i ∧ ∀ k, P k → i.val≤k.val

theorem first_pos (P : Fin n → Prop) (f : ∃ i, P i) : ∃ i, First P i := by
  obtain ⟨i,hi⟩ := f
  obtain ⟨v,⟨a,ha,rfl⟩,u⟩ := Short.least_nat (fun v => ∃ i, P i ∧ i.val=v) i.val ⟨i,hi,rfl⟩
  exact ⟨a,ha,fun k hk => u _ ⟨k,hk,rfl⟩⟩

theorem first_eq {P : Fin n → Prop} {i j : Fin n} (h : First P i) (k : First P j) : i=j :=
  Fin.ext (Nat.le_antisymm (h.2 j k.1) (k.2 i h.1))

def FixStep (P : Fin n → Nat → Prop) (x y : Word n) := Edge x y ∧
  ∃ i a j, First (fun k => ¬P k (x k)) i ∧ P i a ∧
    First (fun k => x k=a ∧ ¬demands P k a) j ∧ y=swap x i j

theorem unique_fix {s x y z : Word n} {P : Fin n → Nat → Prop}
    (sub : ∀ i a, P i a → permits s i a) (hx : layout x=s)
    (l : FixStep P x y) (r : FixStep P x z) : y=z := by
  obtain ⟨e,i,a,j,g,h,t,rfl⟩ := l
  obtain ⟨_,u,b,v,q,w,k,rfl⟩ := r
  have := first_eq g q
  subst u
  have f := ((box s x).mp ⟨hx,e.1⟩ i).1
  have p := (sub i a h).1
  have y := (sub i b w).1
  have d : x i≠a := by intro eq;exact g.1 (eq ▸ h)
  have c : x i≠b := by intro eq;exact g.1 (eq ▸ w)
  have : a=b := by omega
  subst b
  rw [first_eq t k]

theorem least_repair (s : Word n) (P : Fin n → Nat → Prop)
    (sub : ∀ i a, P i a → permits s i a)
    (x : Word n) (hx : layout x = s) (lx : Legal x)
    (cap : capacity P (mult x)) :
    ∃ y, Walk (FixStep P) x y ∧ mult y = mult x ∧ ∀ k, P k (y k) := by
  classical
  generalize hm : tally (fun i => ¬ P i (x i)) = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases ok : ∀ i, P i (x i)
    · exact ⟨x,.refl,rfl,ok⟩
    obtain ⟨i,gi⟩ := first_pos (fun k => ¬ P k (x k)) (Classical.not_forall.mp ok)
    have hi : ¬P i (x i) := gi.1
    obtain ⟨a,ha⟩ := cap.1 i
    have bx := (box s x).mp ⟨hx,lx⟩
    have d : x i ≠ a := by intro h; exact hi (h ▸ ha)
    have ba := (sub i a ha).1
    have bi := (bx i).1
    have force : demands P i a := by
      intro b hb
      have bb := (sub i b hb).1
      have ne : x i ≠ b := fun e => hi (e ▸ hb)
      omega
    obtain ⟨j,gj⟩ := first_pos (fun k => x k=a ∧ ¬ demands P k a) (donor (cap.2 a) i force d)
    obtain ⟨hj,nj⟩ := gj.1
    obtain ⟨b,hb⟩ := Classical.not_forall.mp nj
    have pb : P j b := by
      apply Classical.byContradiction
      exact fun hn => hb (fun h => False.elim (hn h))
    have e : b ≠ a := fun he => hb (fun _ => he)
    have bj := (bx j).1
    have bb := (sub j b pb).1
    have bxi : b = x i := by omega
    let z := swap x i j
    have zi : P i (z i) := by simpa [z,swap,hj] using ha
    have zj : P j (z j) := by simpa [z,swap,bxi] using pb
    have old (k : Fin n) (u : k ≠ i) (v : k ≠ j) : z k = x k := by
      simp [z,swap,flipAt,u,v]
    have good : layout z = s ∧ Legal z := by
      apply (box s z).mpr
      intro k
      by_cases u : k = i
      · subst k; exact sub _ _ zi
      by_cases v : k = j
      · subst k; exact sub _ _ zj
      rw [old k u v]
      exact bx k
    have lt : tally (fun k => ¬ P k (z k)) < m := by
      rw [←hm]
      apply tally_lt _ i hi (fun h => h zi)
      intro k hk
      by_cases u : k = i
      · subst k; contradiction
      by_cases v : k = j
      · subst k; contradiction
      rwa [old k u v] at hk
    have eq : mult z = mult x := mult_swap x i j
    obtain ⟨y,wy,my,py⟩ := ih _ lt z good.1 good.2 (by rwa [eq]) rfl
    have step : Edge x z := ⟨lx,good.2,i,j,by rwa [hj],rfl⟩
    exact ⟨y,Walk.join (Walk.next .refl ⟨step,i,a,j,gi,ha,gj,rfl⟩) wy,my.trans eq,py⟩

end Rook

namespace Rook.Trace
variable {n : Nat} {s t x y z : Word n} {l r : List (Word n)}

/-- The list contains all vertices after the source, including the target. -/
def Route (E : Word n → Word n → Prop) (x : Word n) : List (Word n) → Word n → Prop
  | [], y => x = y
  | v::l, y => E x v ∧ Route E v l y

open Classical in
noncomputable def changes (x : Word n) : List (Word n) → List (Word n)
  | [] => []
  | v::l => if layout v = layout x then changes v l else layout v :: changes v l

theorem append (a : Route Edge x l y) (b : Route Edge y r z) :
    Route Edge x (l++r) z ∧ changes x (l++r)=changes x l++changes y r := by
  induction l generalizing x with
  | nil =>
    simp [Route] at a
    subst x
    simp [b,changes]
  | cons u l ih =>
    rw [Route] at a
    obtain ⟨f,g⟩ := ih a.2
    refine ⟨by simp [Route,a.1,f],?_⟩
    simp only [List.cons_append,changes,g]
    split <;> rfl

theorem silent {P : Fin n → Nat → Prop} (sub : ∀ i a, P i a → permits s i a)
    (hx : layout x=s) (w : Walk (FixStep P) x y) :
    layout y=s ∧ ∃ l, Route Edge x l y ∧ changes x l=[] := by
  induction w with
  | refl => exact ⟨hx,[],by simp [Route],by simp [changes]⟩
  | @next u v _ e ih =>
    obtain ⟨hu,l,q,c⟩ := ih
    obtain ⟨step,i,a,j,_,ha,hj,rfl⟩ := e
    have d : layout u j=layout u i := by
      have g := (sub i a ha).1
      change u j / 2=_
      rw [hj.1.1,g,hu]
    have eq : layout (swap u i j)=layout u := by
      change swap (layout u) i j=_
      funext k
      unfold swap flipAt
      split
      · subst k;exact d
      split
      · subst k;exact d.symm
      rfl
    have m : Route Edge u [swap u i j] (swap u i j) := by simp [Route,step]
    obtain ⟨f,g⟩ := append q m
    exact ⟨eq.trans hu,_,f,by simp [g,c,changes,eq]⟩

theorem project_list (p : Route Edge x l y) :
    Route (Link (mult x)) (layout x) (changes x l) (layout y) := by
  induction l generalizing x with
  | nil =>
    rw [Route] at p
    subst y;simp [changes,Route]
  | cons v l ih =>
    rw [Route] at p
    obtain ⟨⟨a,b,i,j,_,rfl⟩,q⟩ := p
    have tail := ih q
    rw [mult_swap] at tail
    rw [changes]
    split
    · rename_i h
      rw [h] at tail
      exact tail
    rename_i h
    have d : layout x i ≠ layout x j := by
      intro eq
      apply h
      change swap (layout x) i j=_
      funext k
      unfold swap flipAt
      split
      · subst k;exact eq.symm
      split
      · subst k;exact eq
      rfl
    rw [Route]
    exact ⟨⟨i,j,d,rfl,capacity_of ((joint_iff _ _ _ _).mpr ⟨rfl,a,b⟩)⟩,tail⟩

theorem lift_list (lx : Legal x) (ly : Legal y) (m : mult x=mult y)
    (p : Route (Link (mult x)) (layout x) l (layout y)) :
    ∃ r, Route Edge x r y ∧ changes x r=l := by
  induction l generalizing x with
  | nil =>
    rw [Route] at p
    let P := fun (i : Fin n) (a : Nat) => a = y i
    have sub : ∀ i a, P i a → permits (layout y) i a := by
      intro i a ha
      change a = y i at ha
      rw [ha]
      exact (box _ y).mp ⟨rfl,ly⟩ i
    have c : capacity P (mult y) := capacity_of (fun _ => rfl)
    obtain ⟨z,w,_,g⟩ := least_repair _ P sub x p lx (by rwa [m])
    have e : z=y := funext g
    subst z
    exact (silent sub p w).2
  | cons t l ih =>
    rw [Route] at p
    obtain ⟨⟨i,j,d,rfl,cap⟩,q⟩ := p
    let P := joint (layout x) i j
    have sub : ∀ k a, P k a → permits (layout x) k a := fun _ _ h => h.1
    obtain ⟨v,w,mv,pv⟩ := least_repair _ P sub x rfl lx cap
    obtain ⟨hv,lv,lz⟩ := (joint_iff _ _ _ _).mp pv
    obtain ⟨_,r,f,g⟩ := silent sub rfl w
    have hz : layout (swap v i j)=swap (layout x) i j := by rw [←hv];rfl
    have mz := (mult_swap v i j).trans mv
    have diff : layout (swap v i j) ≠ layout v := by
      rw [hv,hz]
      intro h
      have := congrFun h i
      exact d (by simpa [swap] using this.symm)
    have ne : v i ≠ v j := by
      intro h;apply d;rw [←hv];simp [layout,h]
    obtain ⟨t,a,b⟩ := ih lz (mz.trans m) (by rwa [hz,mz])
    have u : Route Edge v (swap v i j::t) y := by
      rw [Route]
      exact ⟨⟨lv,lz,i,j,ne,rfl⟩,a⟩
    obtain ⟨o,h⟩ := append f u
    exact ⟨_,o,by rw [h,g,List.nil_append,changes,ite_eq_right diff,b,hz]⟩

theorem exact_route (lx : Legal x) (ly : Legal y) (m : mult x=mult y) :
    Route (Link (mult x)) (layout x) l (layout y) ↔
      ∃ r, Route Edge x r y ∧ changes x r=l := by
  refine ⟨lift_list lx ly m,?_⟩
  rintro ⟨r,p,rfl⟩
  exact project_list p

end Rook.Trace

namespace Rook.Tiles
open Finite

private theorem at_five {s : Code} {k : Nat} (a : Allowed s) (d : s.sum=5)
    (words : List Code) (nd : words.Nodup) (w : words.length=k)
    (mem : ∀ t ∈ candidates s.length 6, (0 ∉ t ∧ sig t=s) → t ∈ words)
    (covers : ∀ t ∈ words, 0 ∉ t ∧ sig t=s) :
    Total (fun u => Double 0 5 u ∧ scan 0 u=s) (localWeight 5) k := by
  obtain ⟨p,h⟩ := refinements s
  have size := orders (d:=5) ⟨a,by omega⟩ h
  have g := regroup s 0 h
  have ok : Lists (Merge s) words := by
    refine ⟨nd,?_⟩
    intro t
    refine ⟨covers t,fun m => mem _ ?_ m⟩
    apply candidates_mem (merge_len m)
    intro x hx
    have e : width t=5 := by rw [mass,m.2,d,holes,List.count_eq_zero_of_not_mem m.1,Nat.add_zero]
    have b : x≤width t := by
      clear e m
      induction t with
      | nil => contradiction
      | cons r t ih =>
        rw [width]
        rcases List.mem_cons.mp hx with rfl|hx
        · omega
        have := ih hx
        omega
    omega
  have one (j : Nat) : coeff j 0=1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [coeff,List.range_succ,gap,ih]
  have q : formula s 0 p=k := by
    apply g.unique
    exact ⟨words,ok,by simpa [one,List.map_const'] using (show words.length=k from w)⟩
  rwa [d,Nat.sub_self,q] at size

theorem unequal_five :
    Total (fun u => Double 0 5 u ∧ scan 0 u=[3,1,1]) (localWeight 5) 2 ∧
    Total (fun u => Double 0 5 u ∧ scan 0 u=[1,3,1]) (localWeight 5) 1 ∧
    scan 0 [0,0,1,1,2,2,3,3,4,4]=[1,1,1,1,1] := by
  refine ⟨at_five (by simp [Allowed]) rfl [[3,1,1],[3,2]] ?_ rfl ?_ ?_,
    at_five (by simp [Allowed]) rfl [[1,3,1]] ?_ rfl ?_ ?_,?_⟩ <;>
    decide +kernel

end Rook.Tiles

namespace Rook.Runs
open Rook.Insert Finite

theorem component_bits {B H ms : Code} {L : List Code} {T : List Block}
    (p : Plan B L H) (h : Tuple L T) (w : Weights L T ms) :
    ms.prod * highCount H ≤ fact B.sum ∧
    ms.prod * highCount H < 2 ^ (B.sum * B.sum + 1) := by
  have sub : ms.prod * highCount H ≤ layouts B := by
    obtain ⟨l,⟨nd,mem⟩,eq⟩ := component_order p h w
    obtain ⟨r,⟨_,allr⟩,er⟩ := arrangements B
    have d : l ⊆ r := by
      intro z hz
      exact (allr z).mpr ((realize_valid p h).member ((mem z).mp hz)).1
    rw [←eq,←er]
    exact nd.length_le_of_subset d
  have u := Nat.le_trans sub (Nat.le_mul_of_pos_right (layouts B) (prod_pos B))
  rw [multinomial] at u
  refine ⟨u,Nat.lt_of_le_of_lt u ?_⟩
  have v : fact B.sum ≤ B.sum ^ B.sum := by
    simpa [fact] using ratio 0 B.sum B.sum (by omega)
  have b (n : Nat) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  apply Nat.lt_of_le_of_lt (Nat.le_trans v (Nat.pow_le_pow_left (Nat.le_of_lt (b B.sum)) B.sum))
  rw [←Nat.pow_mul,Nat.pow_succ]
  have := b (B.sum * B.sum)
  omega

end Rook.Runs
