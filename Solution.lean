module

public import Std

@[expose] public section

-- Rook
/-! Nonnegative root vectors. All positions in this file are zero-based.
    A layout keeps the integer quotients by two. -/
namespace Rook

abbrev Word (n : Nat) := Fin n → Nat
variable {n : Nat}

def Legal (x : Word n) : Prop :=
  (∀ i, i.val = 0 → x i = 0) ∧
  ∀ i j, j.val = i.val + 1 → x j ≤ x i + 1

def layout (x : Word n) : Word n := fun i => x i / 2

def flipAt (i j k : Fin n) := if k = i then j else if k = j then i else k

def swap (x : Word n) (i j : Fin n) : Word n := fun k => x (flipAt i j k)

@[simp] theorem flip_left (i j : Fin n) : flipAt i j i = j := by simp [flipAt]
@[simp] theorem flip_right (i j : Fin n) : flipAt i j j = i := by
  by_cases h : j = i <;> simp [flipAt, h]

@[simp] theorem flip_flip (i j k : Fin n) : flipAt i j (flipAt i j k) = k := by
  by_cases h : k = i
  · simp [h]
  by_cases g : k = j
  · simp [g]
  simp [flipAt, h, g]

@[simp] theorem swap_swap (x : Word n) (i j : Fin n) : swap (swap x i j) i j = x := by
  funext k
  simp [swap]

noncomputable def tally (p : Fin n → Prop) : Nat := by
  classical
  exact (List.finRange n).countP (fun i => decide (p i))

noncomputable def mult (x : Word n) (a : Nat) := tally (fun i => x i = a)

private theorem strictCount {α : Type} (l : List α) (p q : α → Bool)
    (incl : ∀ k, p k → q k) :
    l.countP p ≤ l.countP q ∧
    ((∃ k ∈ l, q k ∧ ¬ p k) → l.countP p < l.countP q) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := incl a
    rw [List.countP_cons, List.countP_cons]
    constructor
    · split <;> split <;> first | omega | exact absurd (ha (by assumption)) (by assumption)
    · rintro ⟨k,hk,hq,hp⟩
      rcases List.mem_cons.mp hk with rfl | ht
      · simp [hq,hp]; omega
      · have lt := ih.2 ⟨k,ht,hq,hp⟩
        split <;> split <;> first | omega | exact absurd (ha (by assumption)) (by assumption)

theorem tally_lt {p q : Fin n → Prop} (incl : ∀ k, p k → q k)
    (i : Fin n) (qi : q i) (pi : ¬ p i) : tally p < tally q := by
  classical
  unfold tally
  apply (strictCount _ _ _ (by simpa using incl)).2
  exact ⟨i,List.mem_finRange i,by simpa,by simpa⟩

theorem donor {p q : Fin n → Prop} (le : tally p ≤ tally q)
    (i : Fin n) (pi : p i) (qi : ¬ q i) : ∃ j, q j ∧ ¬ p j := by
  classical
  apply Classical.byContradiction
  intro h
  exact (Nat.not_lt_of_ge le) (tally_lt (fun k hk => Classical.byContradiction
    (fun nk => h ⟨k,hk,nk⟩)) i pi qi)

theorem mult_swap (x : Word n) (i j : Fin n) : mult (swap x i j) = mult x := by
  let r := List.finRange n
  have hp : (r.map (flipAt i j)).Perm r := by
    have nd : (r.map (flipAt i j)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      apply (List.nodup_finRange n).imp
      intro a b h e
      apply h
      simpa using congrArg (flipAt i j) e
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro a
    exact ⟨fun _ => List.mem_finRange _, fun _ =>
      List.mem_map.mpr ⟨flipAt i j a, List.mem_finRange _,flip_flip _ _ _⟩⟩
  classical
  funext a
  have hh := hp.countP_eq (fun k => @decide (x k = a) (Classical.propDecidable _))
  rw [List.countP_map] at hh
  exact hh

def Edge (x y : Word n) := Legal x ∧ Legal y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j

inductive Walk {α : Type} (E : α → α → Prop) (x : α) : α → Prop where
  | refl : Walk E x x
  | next {y z} : Walk E x y → E y z → Walk E x z

theorem Walk.join {α : Type} {E : α → α → Prop} {x y z : α}
    (p : Walk E x y) (q : Walk E y z) : Walk E x z := by
  induction q with
  | refl => exact p
  | next _ e ih => exact ih.next e

def permits (s : Word n) (i : Fin n) (a : Nat) :=
  a / 2 = s i ∧ (i.val = 0 → a = 0) ∧
  (∀ j : Fin n, i.val = j.val + 1 → a ≤ 2 * s j + 2) ∧
  (∀ j : Fin n, j.val = i.val + 1 → 2 * s j ≤ a + 1)

theorem box (s x : Word n) :
    (layout x = s ∧ Legal x) ↔ ∀ i, permits s i (x i) := by
  constructor
  · rintro ⟨rfl,h⟩ i
    refine ⟨rfl,h.1 i,?_,?_⟩
    · intro j e
      have := h.2 j i e
      unfold layout
      omega
    · intro j e
      have := h.2 i j e
      unfold layout
      omega
  · intro h
    refine ⟨funext fun i => (h i).1,fun i => (h i).2.1,?_⟩
    intro i j e
    have a := (h i).1
    have b := (h j).1
    have c := (h i).2.2.2 j e
    have d := (h j).2.2.1 i e
    omega

def demands (P : Fin n → Nat → Prop) (i : Fin n) (a : Nat) :=
  ∀ b, P i b → b = a

def capacity (P : Fin n → Nat → Prop) (c : Nat → Nat) :=
  (∀ i, ∃ a, P i a) ∧ ∀ a, tally (fun i => demands P i a) ≤ c a

theorem capacity_of {P : Fin n → Nat → Prop} {x : Word n}
    (h : ∀ i, P i (x i)) : capacity P (mult x) := by
  refine ⟨fun i => ⟨_,h i⟩,?_⟩
  intro a
  classical
  unfold mult tally
  apply (strictCount _ _ _ ?_).1
  intro i
  simp only [decide_eq_true_eq]
  exact fun hi => hi _ (h i)

/-- Satisfy additional restrictions inside the current layout by legal transpositions. -/
theorem repair (s : Word n) (P : Fin n → Nat → Prop)
    (sub : ∀ i a, P i a → permits s i a)
    (x : Word n) (hx : layout x = s) (lx : Legal x)
    (cap : capacity P (mult x)) :
    ∃ y, Walk Edge x y ∧ mult y = mult x ∧ ∀ k, P k (y k) := by
  classical
  generalize hm : tally (fun i => ¬ P i (x i)) = m
  induction m using Nat.strongRecOn generalizing x with
  | ind m ih =>
    by_cases ok : ∀ i, P i (x i)
    · exact ⟨x,.refl,rfl,ok⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp ok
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
    obtain ⟨j,hj,nj⟩ := donor (cap.2 a) i force d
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
    exact ⟨y,Walk.join (Walk.next .refl step) wy,my.trans eq,py⟩

theorem fibre {x y : Word n} (lx : Legal x) (ly : Legal y)
    (same : mult x = mult y) (key : layout x = layout y) : Walk Edge x y := by
  let P := fun (i : Fin n) (a : Nat) => a = y i
  have sub : ∀ i a, P i a → permits (layout y) i a := by
    intro i a ha
    change a = y i at ha
    rw [ha]
    exact (box _ y).mp ⟨rfl,ly⟩ i
  have c : capacity P (mult y) := capacity_of (fun _ => rfl)
  obtain ⟨z,w,_,h⟩ := repair _ P sub x key lx (by rwa [same])
  have : z = y := funext h
  rwa [←this]

def joint (s : Word n) (i j k : Fin n) (a : Nat) :=
  permits s k a ∧ permits (swap s i j) (flipAt i j k) a

def Link (c : Nat → Nat) (s t : Word n) :=
  ∃ i j, s i ≠ s j ∧ t = swap s i j ∧ capacity (joint s i j) c

theorem joint_iff (s x : Word n) (i j : Fin n) :
    (∀ k, joint s i j k (x k)) ↔
      layout x = s ∧ Legal x ∧ Legal (swap x i j) := by
  constructor
  · intro h
    obtain ⟨e,l⟩ := (box s x).mpr (fun k => (h k).1)
    refine ⟨e,l,((box (swap s i j) (swap x i j)).mpr ?_).2⟩
    intro k
    simpa [swap] using (h (flipAt i j k)).2
  · rintro ⟨rfl,l,m⟩ k
    have h := (box (layout (swap x i j)) _).mp ⟨rfl,m⟩ (flipAt i j k)
    have e : layout (swap x i j) = swap (layout x) i j := rfl
    rw [e] at h
    exact ⟨(box _ _).mp ⟨rfl,l⟩ k,by simpa [swap] using h⟩

theorem project {x y : Word n} (h : Walk Edge x y) :
    mult y = mult x ∧ Walk (Link (mult x)) (layout x) (layout y) := by
  induction h with
  | refl => exact ⟨rfl,.refl⟩
  | @next u v _ step ih =>
    obtain ⟨lu,lv,i,j,_,rfl⟩ := step
    refine ⟨(mult_swap u i j).trans ih.1,?_⟩
    by_cases eq : layout u i = layout u j
    · have same : layout (swap u i j) = layout u := by
        change swap (layout u) i j = _
        funext k
        unfold swap flipAt
        split
        · subst k; exact eq.symm
        split
        · subst k; exact eq
        rfl
      rw [same]
      exact ih.2
    · refine ih.2.next ⟨i,j,eq,rfl,?_⟩
      rw [←ih.1]
      exact capacity_of ((joint_iff (layout u) u i j).mpr ⟨rfl,lu,lv⟩)

theorem lift {x : Word n} {t : Word n} (lx : Legal x)
    (h : Walk (Link (mult x)) (layout x) t) :
    ∃ y, Walk Edge x y ∧ Legal y ∧ mult y = mult x ∧ layout y = t := by
  induction h with
  | refl => exact ⟨x,.refl,lx,rfl,rfl⟩
  | @next s t _ step ih =>
    obtain ⟨u,w,lu,mu,ku⟩ := ih
    obtain ⟨i,j,d,rfl,cap⟩ := step
    rw [←mu] at cap
    obtain ⟨v,r,mv,pv⟩ := repair s (joint s i j) (fun _ _ h => h.1) u ku lu cap
    obtain ⟨kv,lv,lz⟩ := (joint_iff _ _ _ _).mp pv
    have ne : v i ≠ v j := by
      intro e
      apply d
      rw [←kv]
      simp [layout,e]
    refine ⟨swap v i j,(w.join r).next ⟨lv,lz,i,j,ne,rfl⟩,lz,
      (mult_swap v i j).trans (mv.trans mu),?_⟩
    rw [←kv]; rfl

/-- Classification for every pair of legal words. -/
theorem components {x y : Word n} (lx : Legal x) (ly : Legal y) :
    Walk Edge x y ↔
    mult x = mult y ∧ Walk (Link (mult x)) (layout x) (layout y) := by
  constructor
  · intro w
    exact ⟨(project w).1.symm,(project w).2⟩
  · rintro ⟨e,h⟩
    obtain ⟨z,w,lz,mz,kz⟩ := lift lx h
    exact w.join (fibre lz ly (mz.trans e) kz)

end Rook

-- Cut
namespace Rook
variable {n : Nat} {x y : Word n} {k : Nat}

def UniqueAt (x : Word n) (k : Nat) (p : Fin n) :=
  x p = k ∧ ∀ i, x i = k → i = p

theorem first_above (l : Legal x) (i : Fin n) (gt : k < x i) :
    ∃ p q : Fin n, q.val = p.val + 1 ∧ x p = k ∧ x q = k + 1 ∧
      (∀ r : Fin n, r.val < q.val → x r ≤ k) := by
  generalize h : i.val = m
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    by_cases b : ∃ r : Fin n, r.val < i.val ∧ x r > k
    · obtain ⟨r,lt,g⟩ := b
      exact ih r.val (by omega) r g rfl
    have all : ∀ r : Fin n, r.val < i.val → x r ≤ k := by
      intro r a
      exact Nat.le_of_not_lt (fun t => b ⟨r,a,t⟩)
    have nz : i.val ≠ 0 := fun z => by have := l.1 i z; omega
    let p : Fin n := ⟨i.val-1,by omega⟩
    have e : i.val = p.val + 1 := by simp [p]; omega
    have a := all p (by omega)
    have r := l.2 p i e
    exact ⟨p,i,e,by omega,by omega,all⟩

structure Boundary (x : Word n) (k : Nat) (p : Fin n) : Prop where
  uniq : UniqueAt x k p
  before : ∀ r : Fin n, r.val < p.val → x r < k
  after : ∃ q : Fin n, q.val = p.val + 1 ∧ x q = k + 1

theorem boundary {p : Fin n} (l : Legal x) (h : UniqueAt x k p)
    (gt : ∃ i, x i > k) : Boundary x k p := by
  obtain ⟨i,g⟩ := gt
  obtain ⟨r,q,e,a,b,c⟩ := first_above l i g
  have := h.2 r a
  subst r
  refine ⟨h,?_,q,e,b⟩
  intro s lt
  have up := c s (by omega)
  have ne : x s ≠ k := by intro eq; have := h.2 s eq; omega
  omega

theorem Edge.rev (e : Edge x y) : Edge y x := by
  obtain ⟨l,m,i,j,d,rfl⟩ := e
  exact ⟨m,l,i,j,by simpa [swap] using Ne.symm d, (swap_swap _ _ _).symm⟩

theorem Edge.one_decrease (e : Edge x y) (p q : Fin n)
    (a : y p < x p) (b : y q < x q) : p = q := by
  obtain ⟨_,_,i,j,_,rfl⟩ := e
  unfold swap flipAt at a b
  repeat' first | split at a | split at b
  all_goals subst_vars <;> omega

theorem Boundary.fixed {p q : Fin n} (a : Boundary x k p) (b : Boundary y k q)
    (e : Edge x y) : p.val ≥ q.val := by
  apply Nat.le_of_not_lt
  intro lt
  obtain ⟨r,u,v⟩ := a.after
  have h := b.before p lt
  have i := a.uniq.1
  have j := b.uniq.1
  have t : y r ≤ k := by
    by_cases z : r = q
    · simp [z,j]
    exact Nat.le_of_lt (b.before r (by omega))
  have := e.one_decrease p r (by omega) (by omega)
  omega

theorem fixed_step {p : Fin n} (a : Boundary x k p) (e : Edge x y) :
    Boundary y k p := by
  obtain ⟨r,u,v⟩ := a.after
  have ee := e
  obtain ⟨_,l,i,j,_,rfl⟩ := ee
  have h : UniqueAt (swap x i j) k (flipAt i j p) := by
    refine ⟨by simp [swap,a.uniq.1],?_⟩
    intro t ht
    have h := a.uniq.2 _ ht
    simpa using congrArg (flipAt i j) h
  have b := boundary l h ⟨flipAt i j r, by simp [swap,v]⟩
  have s := a.fixed b e
  have t := b.fixed a e.rev
  have eq : flipAt i j p = p := Fin.ext (Nat.le_antisymm s t)
  rwa [eq] at b

theorem frozen {p : Fin n} (u : UniqueAt x k p) (l : Legal x)
    (gt : ∃ i, x i > k) (h : Walk Edge x y) : Boundary y k p := by
  induction h with
  | refl => exact boundary l u gt
  | next _ e ih => exact fixed_step ih e


theorem no_return {p a b : Fin n} (l : Legal x) (h : UniqueAt x k p)
    (pa : p.val < a.val) (ab : a.val ≤ b.val) (lo : x a < k) : x b < k := by
  generalize e : b.val = m
  induction m using Nat.strongRecOn generalizing b with
  | ind m ih =>
    by_cases eq : a = b
    · rwa [←eq]
    let z : Fin n := ⟨b.val-1,by omega⟩
    have bz : b.val = z.val + 1 := by simp [z]; omega
    have smaller := ih z.val (by omega) (b := z) (by omega) rfl
    have cap := l.2 z b bz
    have ne : x b ≠ k := by intro bad; have := h.2 b bad; omega
    omega

theorem Walk.rev {x y : Word n} (h : Walk Edge x y) : Walk Edge y x := by
  induction h with
  | refl => exact .refl
  | next _ e ih => exact (Walk.next .refl e.rev).join ih

/-- A component is identified by its entire set of paired layouts.
    Membership uses only the local capacity tests. -/
def address (x : Word n) (s : Word n) : Prop := Walk (Link (mult x)) (layout x) s

theorem address_iff (lx : Legal x) (ly : Legal y) :
    Walk Edge x y ↔ mult x = mult y ∧ address x = address y := by
  constructor
  · intro h
    obtain ⟨m,f⟩ := project h
    have b := (project h.rev).2
    refine ⟨m.symm,?_⟩
    funext s
    apply propext
    unfold address
    rw [m] at b ⊢
    exact ⟨fun w => b.join w,fun w => f.join w⟩
  · rintro ⟨m,e⟩
    apply (components lx ly).mpr
    refine ⟨m,?_⟩
    change address x (layout y)
    rw [e]
    exact .refl

end Rook

-- Tiles
namespace Rook.Tiles

/- A zero is one hole. A positive letter r is a doubled interval of length r. -/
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

@[simp] theorem sig_zero (u : Code) : sig (0 :: u) = sig u := rfl
@[simp] theorem sig_two (u : Code) : sig (2 :: u) = 1 :: 1 :: sig u := rfl
@[simp] theorem sig_one (u : Code) : sig (1 :: u) = 1 :: sig u := rfl

theorem keep_sig (r : Nat) {u v : Code} (e : sig u = sig v) :
    sig (r :: u) = sig (r :: v) := by
  cases r with
  | zero => exact e
  | succ r =>
    cases r with
    | zero => simp [e]
    | succ r =>
      cases r <;> simp [sig,e]

theorem invariant {u v : Code} (e : Move u v) : sig u = sig v ∧ holes u = holes v := by
  induction e with
  | slide r u =>
    refine ⟨(keep_sig r (sig_zero u)).symm,?_⟩
    simp [holes,List.count_cons]; omega
  | split u => simp [holes]
  | rev _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | keep r _ ih =>
    refine ⟨keep_sig r ih.1,?_⟩
    have h := ih.2
    unfold holes at *
    simp [List.count_cons,h]

theorem keep_walk (r : Nat) {u v : Code} (h : Walk Move u v) :
    Walk Move (r :: u) (r :: v) := by
  induction h with
  | refl => exact .refl
  | next _ e ih => exact ih.next (.keep r e)

theorem reverse {u v : Code} (h : Walk Move u v) : Walk Move v u := by
  induction h with
  | refl => exact .refl
  | next _ e ih => exact (Walk.next .refl (.rev e)).join ih

theorem push (u v : Code) : Walk Move (0 :: (u ++ v)) (u ++ (0 :: v)) := by
  induction u with
  | nil => exact .refl
  | cons r t ih =>
    exact (Walk.next .refl (Move.slide r (t ++ v))).join (keep_walk r ih)

theorem norm (u : Code) : Walk Move u (sig u ++ List.replicate (holes u) 0) := by
  induction u with
  | nil => exact .refl
  | cons r t ih =>
    match r with
    | 0 =>
      have h : holes (0 :: t) = holes t + 1 := by simp [holes]
      rw [h,List.replicate_succ,sig_zero]
      exact (keep_walk 0 ih).join (push _ _)
    | 1 => simpa [holes] using keep_walk 1 ih
    | 2 =>
      have h : holes (2 :: t) = holes t := by simp [holes]
      rw [h,sig_two]
      exact (Walk.next .refl (.split t)).join (keep_walk 1 (keep_walk 1 ih))
    | r+3 =>
      have h : holes ((r+3) :: t) = holes t := by simp [holes]
      rw [h]
      exact keep_walk (r+3) ih

theorem tiles_iff {u v : Code} :
    Walk Move u v ↔ sig u = sig v ∧ holes u = holes v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl,rfl⟩
    | next _ e ih =>
      have h := invariant e
      exact ⟨ih.1.trans h.1,ih.2.trans h.2⟩
  · rintro ⟨s,h⟩
    have a := norm u
    rw [s,h] at a
    exact a.join (reverse (norm v))

def width : Code → Nat
  | [] => 0
  | r :: u => max r 1 + width u

theorem mass (u : Code) : width u = (sig u).sum + holes u := by
  induction u with
  | nil => rfl
  | cons r u ih =>
    match r with
    | 0 | 1 | 2 | _+3 =>
      simp [width,sig,ih,holes]
      <;> omega

theorem fixed_width {u v : Code} (h : width u = width v) :
    Walk Move u v ↔ sig u = sig v := by
  refine tiles_iff.trans ⟨fun e => e.1,fun e => ⟨e,?_⟩⟩
  rw [mass,mass,e] at h
  omega

end Rook.Tiles

-- Tail
namespace Rook.Tail

variable {n : Nat}

def down (t : Word n) := ∀ i j : Fin n, i.val < j.val → t j ≤ t i

def put (t : Word n) (i : Fin n) (a : Nat) : Word n := fun j => if j = i then a else t j

/-- A single actual exchange, keeping the free tail sorted. -/
def Trade (lo hi : Nat) (p q : Nat × Word n) : Prop :=
  down p.2 ∧ down q.2 ∧ lo ≤ p.1 ∧ p.1 ≤ hi ∧ lo ≤ q.1 ∧ q.1 ≤ hi ∧
  ∃ i, p.1 ≠ p.2 i ∧ q.1 = p.2 i ∧ q.2 = put p.2 i p.1

theorem extreme (P : Fin n → Prop) (f : Fin n → Nat)
    (i : Fin n) (h : P i) : ∃ j, P j ∧ ∀ k, P k → f j ≤ f k := by
  generalize e : f i = m
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    by_cases b : ∃ j, P j ∧ f j < f i
    · obtain ⟨j,hj,g⟩ := b
      exact ih (f j) (by omega) j hj rfl
    exact ⟨i,h,fun j hj => Nat.le_of_not_lt (fun lt => b ⟨j,hj,lt⟩)⟩

theorem sorted_put {t : Word n} (s : down t) (i : Fin n) (a : Nat)
    (left : ∀ j : Fin n, j.val < i.val → a ≤ t j)
    (right : ∀ j : Fin n, i.val < j.val → t j ≤ a) : down (put t i a) := by
  intro j k h
  unfold put
  split <;> split <;> subst_vars <;> first | omega | apply left; omega | apply right; omega | exact s _ _ h

theorem choice_step {t : Word n} (s : down t) (a w : Nat) (ne : a ≠ w)
    (k : Fin n) (hk : t k = w) :
    ∃ i, down (put t i a) ∧
       ((a < t i ∧ t i ≤ w) ∨ (w ≤ t i ∧ t i < a)) := by
  by_cases b : a < w
  · obtain ⟨i,hi,e⟩ := extreme (fun j => a < t j) (fun j => n-j.val) k (by omega)
    have ki := e k (by omega)
    have le : t i ≤ w := by
      by_cases eq : k = i
      · subst k; omega
      have := s k i (by omega)
      omega
    refine ⟨i,sorted_put s i a ?_ ?_,Or.inl ⟨hi,le⟩⟩
    · intro j g; have := s j i g; omega
    · intro j g
      exact Nat.le_of_not_lt (fun lt => by have := e j lt; omega)
  · obtain ⟨i,hi,e⟩ := extreme (fun j => t j < a) Fin.val k (by omega)
    have ik := e k (by omega)
    have le : w ≤ t i := by
      by_cases eq : k = i
      · subst k; omega
      have := s i k (by omega)
      omega
    refine ⟨i,sorted_put s i a ?_ ?_,Or.inr ⟨le,hi⟩⟩
    · intro j g
      exact Nat.le_of_not_lt (fun lt => by have := e j lt; omega)
    · intro j g; have := s i j g; omega

theorem trade_to {t : Word n} (s : down t) {lo hi a w : Nat}
    (al : lo ≤ a) (au : a ≤ hi) (wl : lo ≤ w) (wu : w ≤ hi)
    (h : ∃ k, t k = w) :
    ∃ u, down u ∧ Walk (Trade lo hi) (a,t) (w,u) := by
  generalize e : (a-w)+(w-a) = m
  induction m using Nat.strongRecOn generalizing a t with
  | ind m ih =>
    by_cases eq : a = w
    · subst a; exact ⟨t,s,.refl⟩
    obtain ⟨k,hk⟩ := h
    obtain ⟨i,si,ci⟩ := choice_step s a w eq k hk
    have step : Trade lo hi (a,t) (t i,put t i a) :=
      ⟨s,si,al,au,by dsimp; omega,by dsimp; omega,i,by dsimp; omega,rfl,rfl⟩
    by_cases hit : t i = w
    · rw [hit] at step
      exact ⟨_,si,Walk.next .refl step⟩
    have ki : k ≠ i := by intro bad; subst k; contradiction
    obtain ⟨u,su,p⟩ := ih ((t i-w)+(w-t i)) (by omega) si (a := t i)
      (by omega) (by omega) ⟨k,by simp [put,ki,hk]⟩ rfl
    exact ⟨u,su,(Walk.next .refl step).join p⟩

end Rook.Tail

-- Examples
namespace Rook.Examples

variable {n : Nat}

instance (x : Word n) : Decidable (Legal x) := by unfold Legal; infer_instance

def agrees (x y : Word n) := ∀ k, x k = y k
instance (x y : Word n) : Decidable (agrees x y) := by unfold agrees; infer_instance

def inside (x : Word n) (u : List (Word n)) := ∃ y ∈ u, agrees x y
instance (x : Word n) (u : List (Word n)) : Decidable (inside x u) := by
  unfold inside; infer_instance

theorem inside_iff (x : Word n) (u : List (Word n)) : inside x u ↔ x ∈ u := by
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [funext e]
  · exact fun h => ⟨_,h,fun _ => rfl⟩

def cert (v : Word n) (u : List (Word n)) : Prop :=
  ∀ x ∈ (v :: u), Legal x ∧
    ∀ i j, i.val < j.val → Legal (swap x i j) → inside (swap x i j) (v :: u)

instance (v : Word n) (u : List (Word n)) : Decidable (cert v u) := by
  unfold cert; infer_instance

def tree (v : Word n) : List (Word n) → Bool
| [] => true
| x :: t => (decide (¬inside x (v :: t)) &&
    decide (∃ i j, x i ≠ x j ∧ inside (swap x i j) (v :: t))) && tree v t

theorem span {v : Word n} {u : List (Word n)} (ok : tree v u = true)
    (l : ∀ x ∈ v :: u, Legal x) :
    (v :: u).Nodup ∧ ∀ x ∈ v :: u, Walk Edge v x := by
  induction u with
  | nil =>
    refine ⟨by simp,?_⟩
    intro x h
    simp at h
    rw [h]
    exact .refl
  | cons x t ih =>
    simp only [tree,Bool.and_eq_true,decide_eq_true_eq,inside_iff] at ok
    obtain ⟨⟨ne,i,j,d,e⟩,tail⟩ := ok
    have small : ∀ y ∈ v :: t, Legal y :=
      fun y h => l y (by simp at h ⊢; exact h.imp_right Or.inr)
    obtain ⟨nd,reach⟩ := ih tail small
    have lx := l x (by simp)
    have step : Edge x (swap x i j) := ⟨lx,small _ e,i,j,d,rfl⟩
    have wx := (reach _ e).next step.rev
    constructor
    · simp only [List.nodup_cons,List.mem_cons] at nd ne ⊢
      exact ⟨fun h => h.elim (fun he => ne (.inl he.symm)) nd.1,
        fun h => ne (.inr h),nd.2⟩
    · intro y h
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | mem
      · exact .refl
      · exact wx
      · exact reach _ (by simp [mem])

theorem component {v : Word n} {u : List (Word n)} (ok : tree v u = true)
    (c : cert v u) : (v :: u).Nodup ∧ ∀ x, Walk Edge v x ↔ x ∈ v :: u := by
  obtain ⟨nd,r⟩ := span ok (fun x h => (c x h).1)
  refine ⟨nd,fun x => ⟨?_, r x⟩⟩
  intro h
  induction h with
  | refl => simp
  | @next y z _ e ih =>
    obtain ⟨_,l,i,j,d,rfl⟩ := e
    by_cases le : i.val < j.val
    · exact (inside_iff _ _).mp ((c y ih).2 _ _ le l)
    have ne : i ≠ j := fun he => d (by rw [he])
    have eq : swap y i j = swap y j i := by
      funext k
      by_cases g : k = i
      · simp [g,swap]
      by_cases h : k = j
      · simp [h,swap]
      simp [flipAt,g,h,swap]
    rw [eq] at l ⊢
    exact (inside_iff _ _).mp ((c y ih).2 _ _ (by omega) l)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def v00112234 : Word 8 := [0,0,1,1,2,2,3,4].get
def v01012234 : Word 8 := [0,1,0,1,2,2,3,4].get
def v00121234 : Word 8 := [0,0,1,2,1,2,3,4].get
def rest0 : List (Word 8) := [v00121234, v01012234]

theorem exact0 : (v00112234 :: rest0).Nodup ∧
    ∀ x, Walk Edge v00112234 x ↔ x ∈ v00112234 :: rest0 :=
  component (by decide +kernel) (by decide +kernel)

def v00112342 : Word 8 := [0,0,1,1,2,3,4,2].get
def v01012342 : Word 8 := [0,1,0,1,2,3,4,2].get
def v00122341 : Word 8 := [0,0,1,2,2,3,4,1].get
def v01212340 : Word 8 := [0,1,2,1,2,3,4,0].get
def v01122340 : Word 8 := [0,1,1,2,2,3,4,0].get
def rest1 : List (Word 8) := [v01122340, v01212340, v00122341, v01012342]

theorem exact1 : (v00112342 :: rest1).Nodup ∧
    ∀ x, Walk Edge v00112342 x ↔ x ∈ v00112342 :: rest1 :=
  component (by decide +kernel) (by decide +kernel)

def v00123412 : Word 8 := [0,0,1,2,3,4,1,2].get
def v00123421 : Word 8 := [0,0,1,2,3,4,2,1].get
def v01123420 : Word 8 := [0,1,1,2,3,4,2,0].get
def v01223410 : Word 8 := [0,1,2,2,3,4,1,0].get
def v01223401 : Word 8 := [0,1,2,2,3,4,0,1].get
def rest2 : List (Word 8) := [v01223401, v01223410, v01123420, v00123421]

theorem exact2 : (v00123412 :: rest2).Nodup ∧
    ∀ x, Walk Edge v00123412 x ↔ x ∈ v00123412 :: rest2 :=
  component (by decide +kernel) (by decide +kernel)

def v01201234 : Word 8 := [0,1,2,0,1,2,3,4].get
def rest3 : List (Word 8) := []

theorem exact3 : (v01201234 :: rest3).Nodup ∧
    ∀ x, Walk Edge v01201234 x ↔ x ∈ v01201234 :: rest3 :=
  component (by decide +kernel) (by decide +kernel)

def v01234012 : Word 8 := [0,1,2,3,4,0,1,2].get
def v01234210 : Word 8 := [0,1,2,3,4,2,1,0].get
def v01234120 : Word 8 := [0,1,2,3,4,1,2,0].get
def v01234201 : Word 8 := [0,1,2,3,4,2,0,1].get
def rest4 : List (Word 8) := [v01234201, v01234120, v01234210]

theorem exact4 : (v01234012 :: rest4).Nodup ∧
    ∀ x, Walk Edge v01234012 x ↔ x ∈ v01234012 :: rest4 :=
  component (by decide +kernel) (by decide +kernel)

def v012201234 : Word 9 := [0,1,2,2,0,1,2,3,4].get
def rest5 : List (Word 9) := []

theorem exact5 : (v012201234 :: rest5).Nodup ∧
    ∀ x, Walk Edge v012201234 x ↔ x ∈ v012201234 :: rest5 :=
  component (by decide +kernel) (by decide +kernel)

def v012012234 : Word 9 := [0,1,2,0,1,2,2,3,4].get
def rest6 : List (Word 9) := []

theorem exact6 : (v012012234 :: rest6).Nodup ∧
    ∀ x, Walk Edge v012012234 x ↔ x ∈ v012012234 :: rest6 :=
  component (by decide +kernel) (by decide +kernel)

/-- A width-five obstruction to sorting by inversion-reducing exchanges. -/
def trap : Word 13 := [0,1,2,3,3,4,1,2,0,1,2,3,4].get

def admissiblePair (i j : Fin 13) : Prop :=
  i.val < j.val ∧ trap i ≠ trap j ∧ Legal (swap trap i j) ∧ swap trap i j 12 = 4

instance (i j : Fin 13) : Decidable (admissiblePair i j) := by
  unfold admissiblePair; infer_instance

theorem trap_moves :
    Legal trap ∧ trap 12 = 4 ∧ trap 5 > trap 6 ∧
    (∀ k : Fin 3, (List.finRange 13).countP (fun i => trap i == k.val+1) = 3) ∧
    ∀ i j, admissiblePair i j ↔ (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 7) := by
  decide +kernel

end Rook.Examples

-- Barrier
/-! Two occurrences of a level in a bounded local word. A move can raise
and lower at most one coordinate each. This includes replacements. -/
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
    ∃ t, a.val < t.val ∧ t.val < b.val ∧ x t = k := by
  generalize e : b.val = m
  induction m using Nat.strongRecOn generalizing b with
  | ind m ih =>
    let c : Fin n := ⟨b.val-1, by omega⟩
    have bc : b.val = c.val + 1 := by simp [c]; omega
    have u := r c b bc
    have ac : a.val < c.val := by
      apply Classical.byContradiction
      intro h
      have eq : a = c := Fin.ext (by omega)
      rw [eq] at lo
      omega
    by_cases equal : x c = k
    · exact ⟨c, ac, by omega, equal⟩
    obtain ⟨t,s,v,w⟩ := ih c.val (by omega) (b := c) ac (by omega) rfl
    exact ⟨t,s,by omega,w⟩

theorem pin (e : Move k p q x y) {a b t : Fin n} (lo : x a < k)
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
    · obtain ⟨i,c,d,f⟩ := cross e.src.rise au lo h
      have := unique i c (by omega) f
      omega
  have high : k < x v := by
    by_cases z : v = b
    · rwa [z]
    have vb : v.val < b.val := by omega
    rcases Nat.lt_trichotomy (x v) k with h | h | h
    · obtain ⟨i,c,d,f⟩ := cross e.src.rise vb h hi
      have := unique i (by omega) d f
      omega
    · have := unique v (by omega) vb h
      omega
    · exact h
  have su := e.dst.rise u t ut
  have sv := e.dst.rise t v tv
  rcases Nat.lt_trichotomy (y t) k with h | h | h
  · have := e.down t v (by omega) (by omega)
    omega
  · exact h
  · have := e.up u t (by omega) (by omega)
    omega

theorem witness {P Q : Fin n → Prop} (lt : tally P < tally Q) : ∃ i, Q i ∧ ¬ P i := by
  apply Classical.byContradiction
  intro bad
  have inc : ∀ i, Q i → P i := fun i qi =>
    Classical.byContradiction fun h => bad ⟨i,qi,h⟩
  by_cases back : ∀ i, P i → Q i
  · have eq : P = Q := funext (fun i => propext ⟨back i, inc i⟩)
    rw [eq] at lt
    omega
  · apply back
    intro i pi
    exact Classical.byContradiction fun h => (Nat.not_lt_of_ge (Nat.le_of_lt lt))
      (tally_lt inc i pi h)

theorem step (e : Move k p q x y) (lt : p.val < q.val)
    (hp : x p = k) (hq : x q = k) : y p = k ∧ y q = k := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have lo := e.src.left a rfl
  have hi := e.src.right b (by simp [b]; omega)
  have un := fun i => e.src.two p q i (by omega) hp hq
  obtain ⟨v,hv,vq⟩ := witness e.src.highs
  obtain ⟨u,hu,pu⟩ := witness e.src.lows
  have av : a.val < v.val := by
    have ne : a ≠ v := fun z => by rw [z] at lo; omega
    have av : a.val = 0 := rfl
    omega
  have ub : u.val < b.val := by
    have ne : u ≠ b := fun z => by rw [z] at hu; omega
    have bv : b.val = n-1 := rfl
    omega
  obtain ⟨i,ai,iv,vi⟩ := cross e.src.rise av lo hv
  obtain ⟨j,uj,jb,vj⟩ := cross e.src.rise ub hu hi
  have ip := un i vi
  have jq := un j vj
  constructor
  · apply pin e lo hv hp (by omega) (by omega)
    intro t _ z w
    have := un t w
    omega
  · apply pin e hu hi hq (by omega) (by omega)
    intro t z _ w
    have := un t w
    omega

theorem frozen (lt : p.val < q.val) (hp : x p = k) (hq : x q = k)
    (walk : Walk (Move k p q) x y) : y p = k ∧ y q = k := by
  induction walk with
  | refl => exact ⟨hp, hq⟩
  | next _ e ih => exact step e lt ih.1 ih.2

end Rook.Barrier

-- Short
/-! Inversion-reducing exchanges in a slice of width at most four. -/
namespace Rook.Short
open Barrier
variable {n : Nat} {x y : Word n} {a b i j : Fin n}

def Stuck (x : Word n) : Prop :=
  ∀ i j, i.val < j.val → x j < x i → Rise (swap x i j) → False

theorem trade (rx : Rise x) (lt : i.val < j.val) (gt : x j < x i)
    (leave : ∀ t : Fin n, t.val = i.val+1 → t ≠ j → x t ≤ x j+1)
    (enter : ∀ t : Fin n, j.val = t.val+1 → t ≠ i → x i ≤ x t+1)
    (adj : j.val = i.val+1 → x i ≤ x j+1) : Rise (swap x i j) := by
  intro p q e
  have h := rx p q e
  by_cases pi : p = i
  · by_cases qj : q = j
    · subst p q
      simpa [swap] using adj e
    · have t := leave q (by omega) qj
      have qi : q ≠ i := by omega
      subst p
      simpa [swap, flipAt, qi, qj] using t
  by_cases qj : q = j
  · have t := enter p (by omega) pi
    have pj : p ≠ j := by omega
    subst q
    simpa [swap, flipAt, pi, pj, show j ≠ i from by omega] using t
  have w : swap x i j q ≤ x q := by
    by_cases u : q = i
    · subst q
      simpa [swap] using Nat.le_of_lt gt
    simp [swap,flipAt,u,qj]
  have z : x p ≤ swap x i j p := by
    by_cases u : p = j
    · subst p
      simpa [swap] using Nat.le_of_lt gt
    simp [swap,flipAt,pi,u]
  omega

structure Sink (x : Word n) : Prop where
  bound : ∀ i, x i ≤ 3
  gap : ∀ i j, j.val = i.val+1 → x i ≠ x j+1
  pair : ∀ i u v j : Fin n, u.val = i.val+1 → j.val = v.val+1 → i.val < v.val →
    x j < x i → x u ≤ x j+1 → x i ≤ x v+1 → False

theorem sink (bound : ∀ i, x i ≤ 3) (rx : Rise x) (s : Stuck x) : Sink x := by
  refine ⟨bound,?_,?_⟩
  · intro i j ij g
    apply s i j (by omega) (by omega)
    exact trade rx (by omega) (by omega) (by intros; omega)
      (by intros; omega) (by intros; omega)
  · intro i u v j e f l d r t
    apply s i j (by omega) d
    apply trade rx (by omega) d
    · intro w h _
      rwa [show w = u from by omega]
    · intro w h _
      rwa [show w = v from by omega]
    · intro
      omega

def Flat (x : Word n) (k : Nat) :=
  ∃ u v : Fin n, v.val = u.val+1 ∧ x u = k ∧ x v = k

theorem obstruction (s : Sink x) (ab : b.val = a.val+1) (drop : x b < x a) :
    ∃ k, x b < k ∧ k < x a ∧ ¬ Flat x k := by
  have ga := s.gap a b ab
  have max := s.bound a
  by_cases h : Flat x 1
  · obtain ⟨i,j,e,r,t⟩ := h
    have left : a.val < i.val ∨ x b = 1 := by
      by_cases m : i = a
      · subst i; omega
      by_cases l : i.val < a.val
      · have bad := s.pair i j a b e ab l
        by_cases b1 : x b = 1
        · exact .inr b1
        exact False.elim (bad (by omega) (by omega) (by omega))
      omega
    have high : x a = 3 := by
      by_cases m : i = a
      · subst i; omega
      by_cases l : a.val < i.val
      · have bad := s.pair a b i j ab e l
        by_cases a3 : x a = 3
        · exact a3
        exact False.elim (bad (by omega) (by omega) (by omega))
      omega
    refine ⟨2,by omega,by omega,?_⟩
    rintro ⟨u,v,f,c,d⟩
    have ua : u.val < a.val := by
      by_cases m : u = a
      · subst u; omega
      by_cases l : a.val < u.val
      · have bad := s.pair a b u v ab f l
        exact False.elim (bad (by omega) (by omega) (by omega))
      omega
    have : x b = 0 := by
      by_cases b0 : x b = 0
      · exact b0
      exact False.elim (s.pair u v a b f ab ua (by omega) (by omega) (by omega))
    exact s.pair u v i j f e (by omega) (by omega) (by omega) (by omega)
  · by_cases b0 : x b = 0
    · exact ⟨1,by omega,by omega,h⟩
    refine ⟨2,by omega,by omega,?_⟩
    rintro ⟨u,v,e,r,t⟩
    by_cases m : u = a
    · subst u; omega
    by_cases l : u.val < a.val
    · exact s.pair u v a b e ab l (by omega) (by omega) (by omega)
    exact s.pair a b u v ab e (by omega) (by omega) (by omega) (by omega)

theorem only_drop (s : Sink x) (ab : b.val = a.val+1) (drop : x b < x a)
    (u v : Fin n) (uv : v.val = u.val+1) (ne : u ≠ a) : x u ≤ x v := by
  have := s.bound a
  have := s.bound u
  have := s.gap a b ab
  have := s.gap u v uv
  apply Nat.le_of_not_lt
  intro d
  by_cases h : u.val < a.val
  · exact s.pair u v a b uv ab h (by omega) (by omega) (by omega)
  exact s.pair a b u v ab uv (by omega) (by omega) (by omega) (by omega)

theorem separation (s : Sink x) (ab : b.val = a.val+1) (drop : x b < x a)
    {k : Nat} (nf : ¬ Flat x k) (lt : i.val < j.val) (xi : x i = k) (xj : x j = k) :
    i.val ≤ a.val ∧ a.val < j.val := by
  apply Classical.byContradiction
  intro h
  suffices k < x j by omega
  clear xj
  generalize e : j.val = m
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    let v : Fin n := ⟨j.val-1, by omega⟩
    have vj : j.val = v.val+1 := by simp [v]; omega
    have le := only_drop s ab drop v j vj (by omega)
    by_cases vi : i = v
    · rw [vi] at xi
      by_cases eq : x j = k
      · exact False.elim (nf ⟨v,j,vj,xi,eq⟩)
      omega
    have := ih v.val (by omega) (j := v) (by omega) (by omega) rfl
    omega

def CrossedTwice (x : Word n) : Prop :=
  ∃ (k : Nat) (p q : Fin n), p.val < q.val ∧ x p = k ∧ x q = k ∧
    (∀ t, x t = k → t = p ∨ t = q) ∧
    ∃ a b : Fin n, b.val = a.val+1 ∧ x b < k ∧ k < x a

theorem stuck_crossed (bound : ∀ i, x i ≤ 3) (l : Legal x)
    (last : ∀ i j, j.val+1 = n → x i ≤ x j)
    (s : Stuck x) (ab : b.val = a.val+1) (drop : x b < x a) : CrossedTwice x := by
  have sn := sink bound l.2 s
  obtain ⟨k,lk,hk,nf⟩ := obstruction sn ab drop
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨n-1, by omega⟩
  have u0 : u.val = 0 := rfl
  have vn : v.val+1 = n := by simp [v]; omega
  have lu := l.1 u u0
  have hv := last a v vn
  have ua : u ≠ a := by intro eq; rw [eq] at lu; omega
  have vb : v ≠ b := by intro eq; rw [eq] at hv; omega
  obtain ⟨p,_,pa,pk⟩ := Barrier.cross (k := k) l.2 (a := u) (b := a)
    (by omega) (by omega) hk
  obtain ⟨q,bq,_,qk⟩ := Barrier.cross (k := k) l.2 (a := b) (b := v)
    (by omega) lk (by omega)
  refine ⟨k,p,q,by omega,pk,qk,?_,a,b,ab,lk,hk⟩
  intro t tk
  by_cases h : t.val ≤ a.val
  · left
    by_cases lt : t.val < p.val
    · have := separation sn ab drop nf lt tk pk
      omega
    by_cases gt : p.val < t.val
    · have := separation sn ab drop nf gt pk tk
      omega
    omega
  right
  by_cases lt : t.val < q.val
  · have := separation sn ab drop nf lt tk qk
    omega
  by_cases gt : q.val < t.val
  · have := separation sn ab drop nf gt qk tk
    omega
  omega

/-- A maximal run between two fixed boundary positions has a legal
word with prescribed last value. -/
structure Slice (M : Nat) (x : Word n) : Prop where
  legal : Legal x
  bound : ∀ i, x i ≤ M
  last : ∀ i, i.val+1 = n → x i = M

def Locked (x : Word n) : Prop :=
  ∃ (k : Nat) (p q : Fin n), p.val < q.val ∧ x p = k ∧ x q = k ∧ Admissible k p q x

variable {M : Nat}

theorem locked_of_crossed (s : Slice M x) (c : CrossedTwice x) : Locked x := by
  obtain ⟨k,p,q,lt,pk,qk,un,a,b,ab,lo,hi⟩ := c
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
  refine ⟨k,p,q,lt,pk,qk,s.legal.2,?_,?_,?_,?_,?_⟩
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

theorem tally_swap (P : Nat → Prop) (x : Word n) (i j : Fin n) :
    tally (fun t => P (swap x i j t)) = tally (fun t => P (x t)) := by
  let r := List.finRange n
  have hp : (r.map (flipAt i j)).Perm r := by
    have nd : (r.map (flipAt i j)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      apply (List.nodup_finRange n).imp
      intro a b h e
      apply h
      simpa using congrArg (flipAt i j) e
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
    intro a
    exact ⟨fun _ => List.mem_finRange _, fun _ =>
      List.mem_map.mpr ⟨flipAt i j a, List.mem_finRange _,flip_flip _ _ _⟩⟩
  classical
  have hh := hp.countP_eq (fun k => @decide (P (x k)) (Classical.propDecidable _))
  rw [List.countP_map] at hh
  exact hh

theorem locked_swap (s : Slice M x) (t : Slice M (swap x i j))
    (h : Locked x) : Locked (swap x i j) := by
  obtain ⟨k,p,q,lt,pk,qk,adm⟩ := h
  have same : Admissible k p q (swap x i j) := by
    refine ⟨t.legal.2,?_,?_,?_,?_,?_⟩
    · intro a ha
      have := adm.left a ha
      rwa [t.legal.1 a ha, ← s.legal.1 a ha]
    · intro b hb
      have := adm.right b hb
      rwa [t.last b hb, ← s.last b hb]
    · intro r w z ne er ew ez
      have nw : flipAt i j r ≠ flipAt i j w := fun e =>
        ne (by simpa using congrArg (flipAt i j) e)
      rcases adm.two _ _ _ nw er ew ez with h1 | h2
      · left; simpa using congrArg (flipAt i j) h1
      · right; simpa using congrArg (flipAt i j) h2
    · rw [tally_swap (fun v => v < k)]; exact adm.lows
    · rw [tally_swap (fun v => k < v)]; exact adm.highs
  have e : Move k p q x (swap x i j) := by
    refine ⟨adm,same,?_,?_⟩
    all_goals
      intro a b h1 h2
      unfold swap flipAt at h1 h2
      repeat' first | split at h1 | split at h2
      all_goals subst_vars <;> omega
  have fixed := Barrier.step e lt pk qk
  exact ⟨k,p,q,lt,fixed.1,fixed.2,same⟩

theorem crossed_of_locked (h : Locked x) : CrossedTwice x := by
  obtain ⟨k,p,q,lt,pk,qk,adm⟩ := h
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
  refine ⟨k,p,q,lt,pk,qk,un,?_⟩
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

theorem least_nat (P : Nat → Prop) (w : Nat) (h : P w) :
    ∃ v, P v ∧ ∀ z, P z → v ≤ z := by
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases g : ∃ t, t < w ∧ P t
    · obtain ⟨t,l,p⟩ := g
      exact ih t l p
    exact ⟨w,h,fun z p => Nat.le_of_not_lt (fun t => g ⟨z,t,p⟩)⟩

theorem lex_least (P : Word n → Prop) (x : Word n) (h : P x)
    (m : Nat) (bound : m ≤ n) :
    ∃ y, P y ∧ ∀ i : Fin n, i.val < m → ∀ z, P z →
      (∀ j : Fin n, j.val < i.val → y j = z j) → y i ≤ z i := by
  induction m with
  | zero => exact ⟨x,h,by intros; omega⟩
  | succ m ih =>
    obtain ⟨y,py,miny⟩ := ih (by omega)
    let t : Fin n := ⟨m,by omega⟩
    let Q := fun a => ∃ w, P w ∧ (∀ j : Fin n, j.val < m → y j = w j) ∧ w t = a
    obtain ⟨_,⟨w,pw,eq,rfl⟩,mw⟩ := least_nat Q (y t) ⟨y,py,fun _ _ => rfl,rfl⟩
    refine ⟨w,pw,?_⟩
    intro i li z pz e
    by_cases small : i.val < m
    · rw [← eq i small]
      exact miny i small z pz (fun j l => (eq j (by omega)).trans (e j l))
    have te : t.val = m := rfl
    have it : i = t := by omega
    subst i
    exact mw (z t) ⟨z,pz,fun j l => (eq j l).trans (e j (by omega)),rfl⟩

def Transfer (M : Nat) (x y : Word n) := Slice M x ∧ Slice M y ∧
  ∃ i j, x i ≠ x j ∧ y = swap x i j

theorem sort (small : M ≤ 3) (s : Slice M x) (free : ¬ CrossedTwice x) :
    ∃ y, Walk (Transfer M) x y ∧ ∀ a b, b.val = a.val+1 → y a ≤ y b := by
  obtain ⟨y,walk,miny⟩ := lex_least (Walk (Transfer M) x) x .refl n (by omega)
  have facts : Slice M y ∧ ¬ Locked y := by
    clear miny
    induction walk with
    | refl => exact ⟨s,fun h => free (crossed_of_locked h)⟩
    | @next u v _ e ih =>
      obtain ⟨su,sv,i,j,_,rfl⟩ := e
      refine ⟨sv,fun h => ih.2 ?_⟩
      have su' : Slice M (swap (swap u i j) i j) := by simpa
      simpa using locked_swap sv su' h
  obtain ⟨sy,fr⟩ := facts
  have stuck : Stuck y := by
    intro i j lt d rise
    have bi := sy.bound i
    have ii : i.val ≠ 0 := by intro e; have := sy.legal.1 _ e; omega
    have jj : j.val+1 ≠ n := by intro e; have := sy.last _ e; omega
    have ok : Slice M (swap y i j) := by
      refine ⟨⟨?_,rise⟩,fun k => sy.bound _,?_⟩
      · intro t ht
        simpa [swap, flipAt, show t ≠ i by omega, show t ≠ j by omega] using sy.legal.1 _ ht
      · intro t ht
        simpa [swap, flipAt, show t ≠ i by omega, show t ≠ j by omega] using sy.last _ ht
    have e : Transfer M y (swap y i j) := ⟨sy,ok,i,j,by omega,rfl⟩
    have less := miny i i.isLt _ (walk.next e) (by
      intro k h
      simp [swap, flipAt, show k ≠ i by omega, show k ≠ j by omega])
    simp [swap] at less
    omega
  refine ⟨y,walk,?_⟩
  intro a b ab
  apply Nat.le_of_not_lt
  intro bad
  apply fr
  apply locked_of_crossed sy
  exact stuck_crossed (fun i => Nat.le_trans (sy.bound i) small) sy.legal
    (fun i j h => by rw [sy.last j h]; exact sy.bound i) stuck ab bad

end Rook.Short
