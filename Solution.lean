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

-- Order
namespace Rook
namespace Finite
variable {α β : Type}

/-- An explicit enumeration with neither omissions nor repetitions. -/
def Lists (P : α → Prop) (l : List α) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ P x

def Size (P : α → Prop) (s : Nat) : Prop :=
  ∃ l, Lists P l ∧ l.length = s

theorem Size.unique {P : α → Prop} {m n : Nat} (p : Size P m) (q : Size P n) : m = n := by
  obtain ⟨l,⟨hl,h⟩,rfl⟩ := p
  obtain ⟨r,⟨hr,g⟩,rfl⟩ := q
  exact ((List.perm_ext_iff_of_nodup hl hr).mpr (fun a => (h a).trans (g a).symm)).length_eq

theorem Size.congr {P Q : α → Prop} {m : Nat} (p : Size P m) (e : ∀ x, P x ↔ Q x) :
    Size Q m := by
  rwa [show Q = P from funext (fun x => propext (e x).symm)]

theorem sublist (P : α → Prop) (l : List α) :
    ∃ r, Lists (fun a => a ∈ l ∧ P a) r := by
  classical
  induction l with
  | nil => exact ⟨[], by simp [Lists]⟩
  | cons a l ih =>
    obtain ⟨r,hr,mem⟩ := ih
    by_cases already : a ∈ l
    · refine ⟨r,hr,?_⟩
      intro x
      simp only [mem,List.mem_cons]
      exact ⟨fun h => ⟨.inr h.1,h.2⟩, fun h =>
        ⟨h.1.elim (fun e => e.symm ▸ already) id,h.2⟩⟩
    by_cases ha : P a
    · refine ⟨a::r,List.nodup_cons.mpr ⟨?_,hr⟩,?_⟩
      · simp [mem,already]
      intro x
      simp only [mem,List.mem_cons]
      constructor
      · rintro (rfl|h)
        · simp [ha]
        exact ⟨.inr h.1,h.2⟩
      rintro ⟨rfl|h,g⟩
      · exact .inl rfl
      exact .inr ⟨h,g⟩
    refine ⟨r,hr,?_⟩
    intro x
    simp only [mem,List.mem_cons]
    constructor
    · exact fun h => ⟨.inr h.1,h.2⟩
    rintro ⟨rfl|h,g⟩
    · contradiction
    exact ⟨h,g⟩

theorem union {P Q : α → Prop} {m n : Nat}
    (p : Size P m) (q : Size Q n) (dis : ∀ x, P x → Q x → False) :
    Size (fun x => P x ∨ Q x) (m+n) := by
  obtain ⟨l,⟨hl,h⟩,rfl⟩ := p
  obtain ⟨r,⟨hr,g⟩,rfl⟩ := q
  refine ⟨l++r,⟨List.nodup_append.mpr ⟨hl,hr,?_⟩,?_⟩,List.length_append⟩
  · rintro a ha b hb rfl
    exact dis a ((h a).mp ha) ((g a).mp hb)
  · simp [h,g]

theorem by_key (P : α → Prop) (f : α → β) (w : β → Nat) (keys : List β)
    (nd : keys.Nodup)
    (exactSize : ∀ a ∈ keys, Size (fun x => P x ∧ f x = a) (w a)) :
    Size (fun x => P x ∧ f x ∈ keys) (keys.map w).sum := by
  induction keys with
  | nil => exact ⟨[],by simp [Lists]⟩
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have p := exactSize a (.head _)
    have q := ih nl (fun b hb => exactSize b (.tail _ hb))
    rw [List.map_cons, List.sum_cons]
    apply (union p q (by rintro x ⟨_,rfl⟩ ⟨_,h⟩; contradiction)).congr
    intro x
    simp only [List.mem_cons,and_or_left]

def allWords : (n : Nat) → Nat → List (Word n)
  | 0, _ => [fun i => Fin.elim0 i]
  | n+1,b => (List.range b).flatMap fun a =>
      (allWords n b).map fun t => Fin.cases (motive := fun _ => Nat) a t

theorem contains {n b : Nat} (x : Word n) (h : ∀ i, x i < b) :
    x ∈ allWords n b := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨x 0,List.mem_range.mpr (h _),List.mem_map.mpr ⟨fun i => x i.succ,
      ih _ (fun i => h _),?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

theorem bounded {n b : Nat} (P : Word n → Prop) (bound : ∀ x, P x → ∀ i, x i < b) :
    ∃ l, Lists P l := by
  obtain ⟨l,nd,mem⟩ := sublist P (allWords n b)
  exact ⟨l,nd,fun x => (mem x).trans
    ⟨And.right,fun h => ⟨contains x (bound x h),h⟩⟩⟩

end Finite

variable {n : Nat} {x y s t : Word n}
open Finite

def Least (P : Word n → Prop) (s : Word n) :=
  P s ∧ ∀ i : Fin n, ∀ t, P t → (∀ j : Fin n, j.val < i.val → s j = t j) → s i ≤ t i

theorem least_exists (x : Word n) : ∃ s, Least (address x) s := by
  obtain ⟨s,mem,lo⟩ := Short.lex_least (address x) (layout x) .refl n (by omega)
  exact ⟨s,mem,fun i => lo i i.isLt⟩

theorem Least.unique {P : Word n → Prop} (hs : Least P s) (ht : Least P t) : s = t := by
  funext i
  generalize e : i.val = m
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    have sm : ∀ j : Fin n, j.val < i.val → s j = t j :=
      fun j l => ih j.val (by omega) j rfl
    exact Nat.le_antisymm (hs.2 i t ht.1 sm) (ht.2 i s hs.1 (fun j h => (sm j h).symm))

theorem least_iff (lx : Legal x) (ly : Legal y) (hc : mult x = mult y)
    (p : Least (address x) s) (q : Least (address y) t) :
    Walk Edge x y ↔ s = t := by
  constructor
  · intro h
    have e := ((address_iff lx ly).mp h).2
    rw [e] at p
    exact p.unique q
  rintro rfl
  obtain ⟨a,wa,la,ma,ka⟩ := lift lx p.1
  obtain ⟨b,wb,lb,mb,kb⟩ := lift ly q.1
  exact wa.join ((fibre la lb (ma.trans (hc.trans mb.symm)) (ka.trans kb.symm)).join wb.rev)

theorem root_bound (h : Legal x) (i : Fin n) : x i ≤ i.val := by
  generalize e : i.val = m
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    by_cases z : i.val = 0
    · rw [h.1 i z]; omega
    let j : Fin n := ⟨i.val-1,by omega⟩
    have ji : i.val = j.val+1 := by simp [j]; omega
    have := h.2 j i ji
    have := ih j.val (by omega) j rfl
    omega

def Fills (x s z : Word n) := Legal z ∧ mult z = mult x ∧ layout z = s

theorem order_fibres (l : Legal x) :
    ∃ (keys : List (Word n)) (w : Word n → Nat), Lists (address x) keys ∧
    (∀ s, Size (Fills x s) (w s)) ∧ Size (Walk Edge x) (keys.map w).sum := by
  have ex : ∀ s, ∃ m, Size (Fills x s) m := by
    intro s
    obtain ⟨r,g⟩ := bounded (b := n) (Fills x s) (fun z h i =>
      Nat.lt_of_le_of_lt (root_bound h.1 i) i.isLt)
    exact ⟨r.length,r,g,rfl⟩
  let w := fun s => Classical.choose (ex s)
  have size : ∀ s, Size (Fills x s) (w s) := fun s => Classical.choose_spec (ex s)
  obtain ⟨keys,k⟩ := bounded (b := n) (address x) (by
    intro s hs i
    obtain ⟨z,_,lz,_,rfl⟩ := lift l hs
    have := root_bound lz i
    unfold layout
    omega)
  refine ⟨keys,w,k,size,?_⟩
  have cover := by_key (fun z => Legal z ∧ mult z = mult x) layout w keys k.1 (by
    intro s _
    exact (size s).congr (fun z => and_assoc.symm))
  apply cover.congr
  intro z
  rw [k.2]
  constructor
  · rintro ⟨⟨lz,mz⟩,path⟩
    exact (components l lz).mpr ⟨mz.symm,path⟩
  · intro walk
    have lz : Legal z := by
      cases walk with
      | refl => exact l
      | next _ e => exact e.2.1
    exact ⟨⟨lz,(project walk).1⟩,(project walk).2⟩
end Rook

-- Counting
namespace Rook.Finite
variable {α β : Type} {m n : Nat} {P : α → Prop} {Q : β → Prop}

theorem singleton (a : α) : Size (fun x => x = a) 1 :=
  ⟨[a],by simp [Lists]⟩

theorem zero (P : α → Prop) (none : ∀ x, ¬P x) : Size P 0 :=
  ⟨[],by simp [Lists,none]⟩

theorem Size.exists (h : Size P m) (pos : 0 < m) : ∃ x, P x := by
  obtain ⟨l,⟨_,mem⟩,rfl⟩ := h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (by intro e; simp [e] at pos)
  exact ⟨x,(mem x).mp hx⟩

theorem Size.image (h : Size P m) (f : α → β)
    (inj : ∀ a, P a → ∀ b, P b → f a = f b → a = b) :
    Size (fun y => ∃ x, P x ∧ f x = y) m := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := h
  refine ⟨l.map f,⟨?_,?_⟩, List.length_map _⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    have sub : ∀ a ∈ l, P a := fun a => (mem a).mp
    clear mem
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
      refine List.pairwise_cons.mpr ⟨?_,ih nl (fun b hb => sub b (.tail _ hb))⟩
      intro b hb he
      have := inj a (sub a (.head _)) b (sub b (.tail _ hb)) he
      exact na (this.symm ▸ hb)
  · simp [mem]

theorem Size.bij (h : Size P m) (f : α → β) (g : β → α)
    (send : ∀ x, P x → Q (f x)) (back : ∀ y, Q y → P (g y))
    (left : ∀ x, P x → g (f x) = x) (right : ∀ y, Q y → f (g y) = y) : Size Q m := by
  apply (h.image f (by
    intro x hx y hy eq
    rw [← left x hx,eq,left y hy])).congr
  intro y
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact send x hx, fun hy => ⟨g y,back y hy,right y hy⟩⟩

theorem Size.prod (h : Size P m) (q : Size Q n) :
    Size (fun z : α × β => P z.1 ∧ Q z.2) (m*n) := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := h
  have sum : (l.map (fun _ => n)).sum = l.length*n := by
    clear nd mem
    induction l <;> simp_all [Nat.succ_mul,Nat.add_comm]
  rw [←sum]
  have g := by_key (fun z : α × β => P z.1 ∧ Q z.2) Prod.fst (fun _ => n) l nd (by
    intro a ha
    apply q.bij (Prod.mk a) Prod.snd
    · exact fun x hx => ⟨⟨(mem a).mp ha,hx⟩,rfl⟩
    · exact fun _ h => h.1.2
    · exact fun _ _ => rfl
    rintro ⟨b,y⟩ ⟨_,e⟩
    simp at e
    rw [e])
  exact g.congr (fun z => ⟨And.left,fun hz => ⟨hz,(mem _).mpr hz.1⟩⟩)

theorem tally_size (P : Fin n → Prop) : Size P (tally P) := by
  classical
  refine ⟨(List.finRange n).filter (fun i => decide (P i)),⟨?_,?_⟩,?_⟩
  · exact List.Pairwise.filter _ (List.nodup_finRange n)
  · simp [List.mem_finRange]
  · exact List.countP_eq_length_filter.symm

theorem tally_add {R S T : Fin n → Prop} (h : ∀ x, R x ↔ S x ∨ T x)
    (dis : ∀ x, S x → T x → False) : tally R = tally S + tally T :=
  (tally_size R).unique ((union (tally_size S) (tally_size T) dis).congr (fun x => (h x).symm))

theorem tally_mono {A B : Fin n → Prop} (sub : ∀ x, A x → B x) : tally A ≤ tally B := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨x,a,b⟩ := Barrier.witness h
  exact b (sub x a)

def choose : Nat → Nat → Nat
  | 0,k => if k = 0 then 1 else 0
  | _+1,0 => 1
  | n+1,k+1 => choose n k + choose n (k+1)

theorem positive {a b : Nat} (le : b ≤ a) : 0 < choose a b := by
  induction a generalizing b with
  | zero => have : b = 0 := by omega
            simp [this,choose]
  | succ a ih =>
    cases b with
    | zero => simp [choose]
    | succ b =>
      have := ih (b := b) (by omega)
      rw [choose]
      omega

variable {A : Fin n → Prop}

def SubsetOfSize (A : Fin n → Prop) (k : Nat) (S : Fin n → Prop) :=
  (∀ i, S i → A i) ∧ tally S = k

theorem tally_zero (S : Fin n → Prop) : tally S = 0 ↔ ∀ i, ¬S i := by
  classical
  simp [tally,List.countP_eq_zero,List.mem_finRange]

theorem tally_insert (i : Fin n) (S : Fin n → Prop) (ne : ¬ S i) :
    tally (fun x => x = i ∨ S x) = 1+tally S :=
  (tally_size _).unique (union (singleton i) (tally_size S) (by rintro x rfl; exact ne))

theorem subsets (A : Fin n → Prop) (k : Nat) :
    Size (SubsetOfSize A k) (choose (tally A) k) := by
  classical
  generalize e : tally A = m
  induction m generalizing A k with
  | zero =>
    have notA := (tally_zero A).mp e
    rw [choose]
    split
    · rename_i z
      subst k
      apply (singleton (fun _ : Fin n => False)).congr
      intro S
      constructor
      · rintro rfl
        exact ⟨by simp,(tally_zero _).mpr (by simp)⟩
      intro h
      exact funext (fun i => propext ⟨fun hi => notA i (h.1 i hi),False.elim⟩)
    · apply zero
      intro S h
      have := tally_mono h.1
      have := h.2
      omega
  | succ m ih =>
    cases k with
    | zero =>
      rw [choose]
      apply (singleton (fun _ : Fin n => False)).congr
      intro S
      constructor
      · rintro rfl
        exact ⟨by simp,(tally_zero _).mpr (by simp)⟩
      intro h
      exact funext (fun i => propext ⟨(tally_zero _).mp h.2 i,False.elim⟩)
    | succ k =>
      obtain ⟨i,ai⟩ := (tally_size A).exists (by omega)
      let B := fun x => A x ∧ x ≠ i
      let ins := fun S : Fin n → Prop => fun x => x = i ∨ S x
      let del := fun S : Fin n → Prop => fun x => S x ∧ x ≠ i
      have eq : ∀ S : Fin n → Prop, S i → ins (del S) = S := by
        intro S si
        funext x
        by_cases h : x = i <;> simp [ins,del,h,si]
      have size : ∀ S : Fin n → Prop, S i → tally S = 1 + tally (del S) := by
        intro S si
        have g := tally_insert i (del S) (by simp [del])
        change tally (ins (del S)) = _ at g
        rwa [eq S si] at g
      have bm : tally B = m := by
        change tally (del A) = m
        have := size A ai
        omega
      have has : Size (fun S => SubsetOfSize A (k+1) S ∧ S i) (choose m k) := by
        apply (ih B k bm).bij ins del
        · rintro S ⟨sub,st⟩
          have ne : ¬ S i := fun h => (sub i h).2 rfl
          refine ⟨⟨?_,(tally_insert i S ne).trans (by omega)⟩,Or.inl rfl⟩
          rintro x (rfl|h)
          · assumption
          exact (sub x h).1
        · rintro S ⟨⟨sub,st⟩,hi⟩
          have := size S hi
          exact ⟨fun x h => ⟨sub x h.1,h.2⟩,by omega⟩
        · intro S h
          funext x
          by_cases u : x = i
          · have ne : ¬ S i := fun t => (h.1 i t).2 rfl
            simp [del,u,ne]
          simp [del,ins,u]
        · exact fun S h => eq S h.2
      rw [choose]
      apply (union has (ih B (k+1) bm) (by rintro S ⟨_,hi⟩ h; exact (h.1 i hi).2 rfl)).congr
      intro S
      constructor
      · rintro (h|h)
        · exact h.1
        exact ⟨fun x t => (h.1 x t).1,h.2⟩
      intro h
      by_cases u : S i
      · exact .inl ⟨h,u⟩
      exact .inr ⟨fun x t => ⟨h.1 x t,fun e => u (e ▸ t)⟩,h.2⟩

end Rook.Finite

namespace Rook.Finite
variable {α : Type}

def Rows (A : Nat → α → Prop) (defaultValue : α) (keys : List Nat) (z : Nat → α) :=
  (∀ k ∈ keys, A k (z k)) ∧ ∀ k, k ∉ keys → z k = defaultValue

theorem product_rows (A : Nat → α → Prop) (d : α) (w : Nat → Nat)
    (W : ∀ i, Size (A i) (w i)) (keys : List Nat) (nd : keys.Nodup) :
    Size (Rows A d keys) (keys.map w).prod := by
  induction keys with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    apply (singleton (fun _ : Nat => d)).congr
    intro z
    constructor
    · rintro rfl
      simp [Rows]
    exact fun h => funext (fun k => h.2 k (by simp))
  | cons a ks ih =>
    obtain ⟨na,nk⟩ := List.nodup_cons.mp nd
    let join := fun p : α × (Nat → α) => fun k => if k = a then p.1 else p.2 k
    let cut := fun z : Nat → α => (z a,fun k => if k = a then d else z k)
    rw [List.map_cons,List.prod_cons]
    apply ((W a).prod (ih nk)).bij join cut
    · rintro ⟨v,z⟩ ⟨hv,hz⟩
      constructor
      · intro k h
        rcases List.mem_cons.mp h with rfl|h
        · simpa [join] using hv
        have ne : k ≠ a := by intro e; subst k; contradiction
        simpa [join,ne] using hz.1 k h
      intro k h
      simp only [List.mem_cons,not_or] at h
      simpa [join,h.1] using hz.2 k h.2
    · intro z hz
      refine ⟨hz.1 a (.head _),?_,?_⟩
      · intro k h
        have ne : k ≠ a := by intro e; subst k; contradiction
        simpa [cut,ne] using hz.1 k (.tail _ h)
      intro k h
      by_cases u : k = a
      · simp [cut,u]
      simpa [cut,u] using hz.2 k (by simp [h,u])
    · rintro ⟨v,z⟩ ⟨_,hz⟩
      apply Prod.ext
      · simp [cut,join]
      funext k
      have za : z a = d := hz.2 a na
      by_cases u : k = a <;> simp [cut,join,u,za]
    · intro z _
      funext k
      by_cases u : k = a <;> simp [cut,join,u]

end Rook.Finite

-- Johnson
namespace Rook.Pairs
open Finite
variable {n : Nat} {x s z y : Word n} {k : Nat} {i : Fin n}

/-- A retained layout has the prescribed pair totals and passes the local test. -/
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

theorem total {s z : Word n} (h : layout z = s) (k : Nat) :
    mult s k = mult z (2*k) + mult z (2*k+1) := by
  apply tally_add
  · intro i
    subst s
    simp only [layout]
    omega
  · intros; omega

theorem valid (h : Fills x s z) : Valid x s := by
  constructor
  · intro k; rw [←h.2.1]; exact total h.2.2 k
  · rw [←h.2.1]
    exact capacity_of ((box s z).mp ⟨h.2.2,h.1⟩)

theorem forced (v : Valid x s) {a : Nat} (d : demands (permits s) i a) :
    permits s i a := by
  obtain ⟨b,h⟩ := v.caps.1 i
  rwa [←d b h]

theorem no_force (free : Free s k i) {a : Nat} (d : demands (permits s) i a) : False := by
  have := d _ free.2.1
  have := d _ free.2.2
  omega

theorem eitherPin (_v : Valid x s) (eq : s i = k) :
    demands (permits s) i (2*k) ∨ demands (permits s) i (2*k+1) ∨ Free s k i := by
  by_cases a : permits s i (2*k)
  · by_cases b : permits s i (2*k+1)
    · exact .inr (.inr ⟨eq,a,b⟩)
    left
    intro c h
    have := h.1
    by_cases e : c = 2*k+1
    · subst c; contradiction
    omega
  right; left
  intro c h
  have := h.1
  by_cases e : c = 2*k
  · subst c; contradiction
  omega

theorem slots (v : Valid x s) (k : Nat) :
    mult s k = tally (fun i => demands (permits s) i (2*k)) +
      (tally (fun i => demands (permits s) i (2*k+1)) + tally (Free s k)) := by
  let A := fun i => demands (permits s) i (2*k)
  let B := fun i => demands (permits s) i (2*k+1)
  have bc : tally (fun i => B i ∨ Free s k i) = tally B + tally (Free s k) :=
    tally_add (fun _ => Iff.rfl) (fun _ d f => no_force f d)
  change mult s k = tally A + (tally B + _)
  rw [←bc]
  apply tally_add
  · intro i
    refine ⟨eitherPin v,?_⟩
    rintro (a|b|f)
    · have := (forced v a).1; omega
    · have := (forced v b).1; omega
    exact f.1
  · intro i d h
    rcases h with g|f
    · have := d _ (forced v g); omega
    exact no_force f d

theorem enough (v : Valid x s) (k : Nat) : need x s k ≤ tally (Free s k) := by
  have := slots v k
  have := v.totals k
  have := v.caps.2 (2*k+1)
  unfold need
  omega

theorem count_even (v : Valid x s) (h : ∀ i, permits s i (z i)) (k : Nat) :
    mult z (2*k) = tally (fun i => demands (permits s) i (2*k)) + tally (pick s z k) := by
  apply tally_add
  · intro i
    constructor
    · intro e
      have l := (h i).1
      have eq : s i = k := by omega
      rcases eitherPin v eq with a|b|f
      · exact .inl a
      · have := b _ (h i); omega
      exact .inr ⟨f,e⟩
    · rintro (d|p)
      · exact d _ (h i)
      exact p.2
  exact fun _ d p => no_force p.1 d

theorem select (v : Valid x s) (h : Fills x s z) : Selection x s (pick s z) := by
  intro k
  refine ⟨fun _ p => p.1,?_⟩
  have e := count_even v ((box _ _).mp ⟨h.2.2,h.1⟩) k
  rw [h.2.1] at e
  unfold need
  omega

theorem unpack (h : Fills x s z) : word s (pick s z) = z := by
  have v := valid h
  have p := (box _ _).mp ⟨h.2.2,h.1⟩
  funext i
  unfold word
  split
  · rename_i g
    exact (g.elim (fun d => d _ (p i)) (fun t => t.2)).symm
  · rename_i bad
    rcases eitherPin v (i := i) rfl with d|d|f
    · exact False.elim (bad (.inl d))
    · exact (d _ (p i)).symm
    have ne : z i ≠ 2*s i := fun e => bad (.inr ⟨f,e⟩)
    have := (p i).1
    omega

variable {r : Nat → Fin n → Prop}

theorem pack (a : Selection x s r) : pick s (word s r) = r := by
  funext k i
  apply propext
  constructor
  · rintro ⟨f,h⟩
    unfold word at h
    rw [f.1] at h
    split at h
    · rename_i d
      exact d.elim (fun t => False.elim (no_force f t)) id
    omega
  · intro h
    have f := (a k).1 i h
    exact ⟨f,by simp [word,f.1,h]⟩

theorem fill (v : Valid x s) (a : Selection x s r) : Fills x s (word s r) := by
  have p : ∀ i, permits s i (word s r i) := by
    intro i
    unfold word
    split
    · rename_i d
      exact d.elim (forced v) (fun h => ((a _).1 i h).2.1)
    rename_i d
    rcases eitherPin v (i := i) rfl with h|h|f
    · exact False.elim (d (.inl h))
    · exact forced v h
    exact f.2.2
  obtain ⟨l,leg⟩ := (box _ _).mpr p
  refine ⟨leg,?_,l⟩
  funext u
  let k := u/2
  have count := count_even v p k
  rw [pack a, (a k).2] at count
  unfold need at count
  have := v.caps.2 (2*k)
  have := total l k
  have := v.totals k
  have e : u = 2*k ∨ u = 2*k+1 := by unfold k; omega
  rcases e with e|e <;> rw [e] <;> omega

noncomputable def weight (x s : Word n) (k : Nat) :=
  choose (tally (Free s k)) (need x s k)

theorem free_slots (v : Valid x s) (k : Nat) :
    tally (Free s k) = mult s k - tally (fun i => demands (permits s) i (2*k))
      - tally (fun i => demands (permits s) i (2*k+1)) := by
  have := slots v k
  omega

theorem count (v : Valid x s) (keys : List Nat) (nd : keys.Nodup)
    (cover : ∀ i, s i ∈ keys) :
    Size (Fills x s) (keys.map (weight x s)).prod := by
  have S : Size (Selection x s) (keys.map (weight x s)).prod := by
    apply (product_rows (Row x s) (fun _ => False) (weight x s)
      (fun _ => subsets _ _) keys nd).congr
    intro r
    constructor
    · intro h k
      by_cases hk : k ∈ keys
      · exact h.1 k hk
      rw [h.2 k hk]
      have z : tally (Free s k) = 0 := (tally_zero _).mpr (by
        intro i f
        exact hk (f.1 ▸ cover i))
      have := enough v k
      refine ⟨by simp,?_⟩
      rw [(tally_zero (n := n) (fun _ => False)).mpr (by simp)]
      omega
    · intro h
      refine ⟨fun k _ => h k,?_⟩
      intro k hk
      funext i
      exact propext ⟨fun t => hk (((h k).1 i t).1 ▸ cover i),False.elim⟩
  exact S.bij (word s) (pick s) (fun _ => fill v) (fun _ => select v)
    (fun _ => pack) (fun _ => unpack)

theorem criterion : Valid x s ↔ ∃ z, Fills x s z := by
  constructor
  · intro v
    obtain ⟨keys,nd,mem⟩ := sublist (fun _ => True) ((List.finRange n).map s)
    have cover : ∀ i, s i ∈ keys := fun i => (mem _).mpr ⟨List.mem_map_of_mem (List.mem_finRange i), trivial⟩
    apply (count v keys nd cover).exists
    clear cover nd mem
    induction keys with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons,List.prod_cons]
      exact Nat.mul_pos (positive (enough v a)) ih
  exact fun ⟨_,f⟩ => valid f

/-- Cartesian product of Johnson adjacencies. A row loses i and gains j.
    Every other membership stays fixed. -/
def Exchange (r t : Nat → Fin n → Prop) :=
  ∃ k i j, r k i ∧ ¬ t k i ∧ ¬ r k j ∧ t k j ∧
    ∀ a u, (a ≠ k ∨ (u ≠ i ∧ u ≠ j)) → (r a u ↔ t a u)

theorem forward (f : Fills x s z) (g : Fills x s y) {i j : Fin n}
    (eq : y = swap z i j) (lt : z i < z j) : Exchange (pick s z) (pick s y) := by
  have p := (box _ _).mp ⟨f.2.2,f.1⟩
  have q := (box _ _).mp ⟨g.2.2,g.1⟩
  have yi : y i = z j := by simp [eq,swap]
  have yj : y j = z i := by simp [eq,swap]
  have := (p i).1
  have := (p j).1
  have := (q i).1
  have same : s j = s i := by omega
  have ev : z i = 2*s i := by omega
  have od : z j = 2*s i + 1 := by omega
  have a : Free s (s i) i := ⟨rfl, ev ▸ p i, by rw [←od,←yi]; exact q i⟩
  have b : Free s (s i) j := ⟨same, by rw [←ev,←yj]; exact q j, od ▸ p j⟩
  refine ⟨s i,i,j,⟨a,ev⟩,fun h => ?_,fun h => ?_,⟨b,yj.trans ev⟩,?_⟩
  · have := h.2; omega
  · have := h.2; omega
  intro k u good
  by_cases h : u = i ∨ u = j
  · have ne : s u ≠ k := by rcases h with rfl|rfl <;> omega
    exact ⟨fun t => False.elim (ne t.1.1), fun t => False.elim (ne t.1.1)⟩
  have ui : u ≠ i := fun e => h (.inl e)
  have uj : u ≠ j := fun e => h (.inr e)
  simp [eq,pick,swap,flipAt,ui,uj]

theorem edges (f : Fills x s z) (g : Fills x s y) :
    Edge z y ↔ Exchange (pick s z) (pick s y) := by
  constructor
  · rintro ⟨_,_,i,j,d,eq⟩
    by_cases less : z i < z j
    · exact forward f g eq less
    have eq' : y = swap z j i := by
      rw [eq]
      funext u
      unfold swap flipAt
      repeat' split
      all_goals subst_vars <;> first | rfl | omega
    exact forward f g eq' (by omega)
  rintro ⟨k,i,j,a,b,c,d,rest⟩
  have zi := a.2
  have yj := d.2
  have si := a.1.1
  have sj := d.1.1
  have hi : y i ≠ 2*k := fun h => b ⟨a.1,h⟩
  have hj : z j ≠ 2*k := fun h => c ⟨d.1,h⟩
  have := ((box _ _).mp ⟨f.2.2,f.1⟩ j).1
  have := ((box _ _).mp ⟨g.2.2,g.1⟩ i).1
  refine ⟨f.1,g.1,i,j,by omega,?_⟩
  funext u
  by_cases ui : u = i
  · subst u; simp [swap]; omega
  by_cases uj : u = j
  · subst u; simp [swap]; omega
  have h : word s (pick s z) u = word s (pick s y) u := by
    unfold word
    rw [propext (rest (s u) u (.inr ⟨ui,uj⟩))]
  rw [unpack f,unpack g] at h
  simpa [swap,flipAt,ui,uj] using h.symm

end Rook.Pairs

-- Binary
namespace Rook.Local
open Short Finite
variable {n M a b : Nat} {x y z : Word n}

/-- The local graph with alphabet 0 through M and specified capacities.
    Starting and ending at the extremes forces all intermediate levels. -/
structure Vertex (M : Nat) (c : Nat → Nat) (x : Word n) : Prop where
  nonempty : 0 < n
  slice : Slice M x
  fits : ∀ i, i ≤ M → mult x i ≤ c i

def Edit (x y : Word n) :=
  (∃ i j, y = swap x i j) ∨ (∃ i, ∀ t, t ≠ i → y t = x t)

def Step (M : Nat) (c : Nat → Nat) (x y : Word n) :=
  Vertex M c x ∧ Vertex M c y ∧ x ≠ y ∧ Edit x y

variable {c : Nat → Nat}

theorem rev (h : Walk (Step M c) x y) : Walk (Step M c) y x := by
  induction h with
  | refl => exact .refl
  | @next u v _ e ih =>
    obtain ⟨u1,v1,ne,edit⟩ := e
    have g : Step M c v u := by
      refine ⟨v1,u1,ne.symm,?_⟩
      rcases edit with ⟨i,j,rfl⟩|⟨i,h⟩
      · exact .inl ⟨i,j,(swap_swap _ _ _).symm⟩
      exact .inr ⟨i,fun t a => (h t a).symm⟩
    exact (Walk.next .refl g).join ih

theorem lift_order (v : Vertex M c x) (h : Walk (Transfer M) x y) :
    Vertex M c y ∧ Walk (Step M c) x y := by
  induction h with
  | refl => exact ⟨v,.refl⟩
  | @next u w _ e ih =>
    obtain ⟨_,s,i,j,ne,rfl⟩ := e
    have vz : Vertex M c (swap u i j) :=
      ⟨v.nonempty,s,by rw [mult_swap]; exact ih.1.fits⟩
    have d : u ≠ swap u i j := by
      intro eq
      exact ne (by simpa [swap] using congrFun eq i)
    exact ⟨vz, ih.2.next ⟨ih.1,vz,d,.inl ⟨i,j,rfl⟩⟩⟩

theorem sorted (v : Vertex M c x) (small : M ≤ 3) (free : ¬ CrossedTwice x) :
    ∃ y, Vertex M c y ∧ Walk (Step M c) x y ∧ mult y = mult x ∧
      ∀ i j, i.val ≤ j.val → y i ≤ y j := by
  obtain ⟨y,w,h⟩ := Short.sort small v.slice free
  obtain ⟨u,r⟩ := lift_order v w
  have same : mult y = mult x := by
    clear h u r
    induction w with
    | refl => rfl
    | next _ e ih =>
      obtain ⟨_,_,i,j,_,rfl⟩ := e
      exact (mult_swap _ _ _).trans ih
  refine ⟨y,u,r,same,?_⟩
  intro i j le
  generalize e : j.val = m
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases g : i = j
    · simp [g]
    let k : Fin n := ⟨j.val-1,by omega⟩
    have kj : j.val = k.val+1 := by simp [k]; omega
    exact Nat.le_trans (ih k.val (by omega) k (by omega) rfl) (h k j kj)

theorem head_count (n k : Nat) (le : k ≤ n) :
    tally (fun i : Fin n => i.val < k) = k := by
  have r := (tally_size (fun i : Fin n => i.val < k)).image Fin.val
    (by intro i _ j _ e; exact Fin.ext e)
  apply r.unique
  refine ⟨List.range k,⟨List.nodup_range,?_⟩,List.length_range⟩
  intro m
  rw [List.mem_range]
  constructor
  · exact fun h => ⟨⟨m,by omega⟩,h,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact h

def binary (n k : Nat) : Word n := fun i => if i.val < k then 0 else 1

theorem counts (z : Word n) (b : ∀ i, z i ≤ 1) : mult z 0 + mult z 1 = n := by
  have := tally_add (R := fun i : Fin n => i.val < n)
    (S := fun i => z i = 0) (T := fun i => z i = 1)
    (fun i => by have := b i; omega) (fun _ => by intros; omega)
  rw [head_count _ _ (by omega)] at this
  exact this.symm

theorem range_zero (v : Vertex 1 c x) :
    1 ≤ mult x 0 ∧ mult x 0 < n ∧ mult x 0 ≤ c 0 ∧ n - mult x 0 ≤ c 1 := by
  let i : Fin n := ⟨0,v.nonempty⟩
  let j : Fin n := ⟨n-1,by have := v.nonempty;omega⟩
  have e := v.slice.legal.1 i rfl
  have f := v.slice.last j (by simp [j];have := v.nonempty; omega)
  have a : mult x 0 ≠ 0 := fun g => (tally_zero _).mp g i e
  have b : mult x 1 ≠ 0 := fun g => (tally_zero _).mp g j f
  have := counts x v.slice.bound
  have := v.fits 0 (by omega)
  have := v.fits 1 (by omega)
  omega

theorem binary_vertex {k : Nat} (pos : 1 ≤ k) (lt : k < n) (lo : k ≤ c 0) (hi : n-k ≤ c 1) :
    Vertex 1 c (binary n k) := by
  have b : ∀ i, binary n k i ≤ 1 := by intro i;unfold binary;split <;> omega
  have z : mult (binary n k) 0 = k := by
    unfold mult
    rw [show (fun i => binary n k i = 0) = (fun i : Fin n => i.val < k) from
      funext (fun i => propext (by simp [binary]))]
    exact head_count _ _ (by omega)
  have := counts _ b
  refine ⟨by omega,⟨⟨?_,?_⟩,b,?_⟩,?_⟩
  · intro i e; unfold binary;split <;> omega
  · intro i j _
    have := b j
    omega
  · intro i e;unfold binary;split <;> omega
  intro i le
  rcases show i = 0 ∨ i = 1 by omega with e|e <;> rw [e] <;> omega

theorem normalize (v : Vertex 1 c x) :
    Walk (Step 1 c) x (binary n (mult x 0)) := by
  have free : ¬ CrossedTwice x := by
    rintro ⟨k,_,_,_,_,_,_,a,b,_,lo,hi⟩
    have := v.slice.bound a
    omega
  obtain ⟨y,vy,r,same,monotone⟩ := sorted v (by omega) free
  suffices y = binary n (mult x 0) by rwa [←this]
  rw [←same]
  funext i
  unfold binary
  split
  · rename_i lt
    have z := head_count n i.val (by omega)
    by_cases zero : y i = 0
    · exact zero
    have le := tally_mono (A := fun j => y j = 0) (B := fun j => j.val < i.val) (by
      intro j hj
      by_cases u : j.val < i.val
      · exact u
      have := monotone i j (by omega)
      omega)
    unfold mult at lt
    omega
  rename_i le
  have := vy.slice.bound i
  by_cases ne : y i = 0
  · have l := tally_mono (A := fun j : Fin n => j.val < i.val+1) (B := fun j => y j = 0)
      (fun j hj => by have := monotone j i (by omega); omega)
    rw [head_count _ _ (by omega)] at l
    unfold mult at le
    omega
  omega

theorem binary_walk {k l : Nat} (pos : 1 ≤ k) (lt : l < n)
    (lo : l ≤ c 0) (hi : n-k ≤ c 1) (le : k ≤ l) :
    Walk (Step 1 c) (binary n k) (binary n l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases eq : k = l+1
    · rw [eq];exact .refl
    have w := ih (by omega) (by omega) (by omega)
    refine w.next ⟨binary_vertex (by omega) (by omega) (by omega) (by omega),
      binary_vertex (by omega) lt lo (by omega),?_,.inr ⟨⟨l,by omega⟩,?_⟩⟩
    · intro e
      have := congrFun e ⟨l,by omega⟩
      simp [binary] at this
    intro j ne
    have ne' : j.val ≠ l := fun e => ne (Fin.ext e)
    unfold binary
    split <;> split <;> omega

theorem two_connected (v : Vertex 1 c x) (w : Vertex 1 c y) : Walk (Step 1 c) x y := by
  obtain ⟨a,b,d,e⟩ := range_zero v
  obtain ⟨f,g,h,i⟩ := range_zero w
  apply (normalize v).join
  refine Walk.join ?_ (rev (normalize w))
  rcases Nat.le_total (mult x 0) (mult y 0) with u|u
  · exact binary_walk a g h e u
  exact rev (binary_walk f b d i u)

theorem one_connected (v : Vertex 0 c x) (w : Vertex 0 c y) : Walk (Step 0 c) x y := by
  have eq : x = y := funext (fun i => by have := v.slice.bound i; have := w.slice.bound i; omega)
  rw [eq]
  exact .refl

def Lengths (M : Nat) (c : Nat → Nat) (n : Nat) := ∃ x : Word n, Vertex M c x

theorem two_lengths (a : 2 ≤ c 0) (b : 2 ≤ c 1) :
    Size (Lengths 1 c) (1 + (c 0 - 1) + (c 1 - 1)) := by
  refine ⟨List.range' 2 (1+(c 0-1)+(c 1-1)),⟨List.nodup_range' _ (by simp),?_⟩,
    List.length_range'⟩
  intro n
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨binary n (min (n-1) (c 0)),binary_vertex (by omega) (by omega) (by omega) (by omega)⟩
  rintro ⟨x,v⟩
  have := range_zero v
  exact ⟨n-2,by omega,by omega⟩

theorem one_lengths (a : 2 ≤ c 0) :
    Size (Lengths 0 c) (1 + (c 0 - 1)) := by
  refine ⟨List.range' 1 (1+(c 0-1)),⟨List.nodup_range' _ (by simp),?_⟩,List.length_range'⟩
  intro n
  rw [List.mem_range']
  simp only [Nat.one_mul]
  have every : ∀ x : Word n, (∀ i, x i ≤ 0) → mult x 0 = n := by
    intro x h
    unfold mult
    rw [show (fun i => x i = 0) = (fun i : Fin n => i.val < n) from
      funext (fun i => propext (by have := h i; omega))]
    exact head_count _ _ (by omega)
  constructor
  · rintro ⟨i,hi,e⟩
    refine ⟨fun _ => 0,by omega,⟨⟨by simp,by simp⟩,by simp,by simp⟩,?_⟩
    intro k le
    rw [show k = 0 by omega,every _ (by simp)]
    omega
  rintro ⟨x,v⟩
  have := v.nonempty
  have := v.fits 0 (by omega)
  have := every x v.slice.bound
  exact ⟨n-1,by omega,by omega⟩

end Rook.Local

-- Series
namespace Rook.Tiles
open Finite

def Allowed (u : Code) := ∀ r ∈ u, r = 1 ∨ 3 ≤ r

def Signature (d : Nat) (u : Code) := Allowed u ∧ u.sum ≤ d

theorem sig_allowed (u : Code) : Allowed (sig u) := by
  induction u with
  | nil => simp [Allowed,sig]
  | cons r t ih =>
    unfold Allowed at *
    match r with
    | 0 | 1 | 2 | _+3 => simp [sig];exact ih

theorem pad (u : Code) (h : Allowed u) (n : Nat) :
    sig (u ++ List.replicate n 0) = u ∧
    width (u ++ List.replicate n 0) = u.sum + n := by
  induction u with
  | nil =>
    clear h
    induction n with
    | zero => simp [sig,width]
    | succ n ih =>
      simp [width,List.replicate_succ] at *
      obtain ⟨a,b⟩ := ih
      simp [a,b,Nat.add_comm]
  | cons r u ih =>
    have e := h r (.head _)
    obtain ⟨a,b⟩ := ih (fun x hx => h x (.tail _ hx))
    match r with
    | 0 | 2 => omega
    | 1 | _+3 => simp [sig,width,a,b] <;> omega

theorem realized (u : Code) (d : Nat) :
    Signature d u ↔ ∃ v, width v = d ∧ sig v = u := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨s,w⟩ := pad u a (d-u.sum)
    exact ⟨_,w.trans (by omega),s⟩
  rintro ⟨v,rfl,rfl⟩
  exact ⟨sig_allowed v, by have := mass v; omega⟩

def Large (d : Nat) (u : Code) := Signature d u ∧ ∃ a t, u = a::t ∧ 3 ≤ a

theorem add_head {a d n : Nat} (s : Size (Signature d) n) :
    Size (fun u => ∃ v, Signature d v ∧ a::v = u) n :=
  s.image (List.cons a) (by simp)

theorem split_sig {d b m : Nat} (s : Size (Signature d) b) (g : Size (Large (d+1)) m) :
    Size (Signature (d+1)) (1+b+m) := by
  have left := union (singleton ([] : Code)) (add_head (a := 1) s)
    (by rintro _ rfl ⟨v,_,e⟩; contradiction)
  apply (union left g (by
    rintro u (rfl|⟨t,_,rfl⟩) ⟨_,a,v,e,h⟩
    · contradiction
    · simp at e; omega)).congr
  intro u
  constructor
  · rintro ((rfl|⟨t,⟨a,b⟩,rfl⟩)|h)
    · simp [Signature,Allowed]
    · unfold Allowed at a
      exact ⟨by simp [Allowed];exact a,by simp; omega⟩
    · exact h.1
  intro h
  cases u with
  | nil => exact .inl (.inl rfl)
  | cons x t =>
    rcases h.1 x (.head _) with rfl|big
    · have := h.2
      simp at this
      exact .inl (.inr ⟨t,⟨fun r hr => h.1 r (.tail _ hr),by omega⟩,rfl⟩)
    exact .inr ⟨h,x,t,rfl,big⟩

def bump : Code → Code
  | [] => []
  | a::t => (a+1)::t

theorem split_large {d b m : Nat} (s : Size (Signature d) b) (g : Size (Large (d+2)) m) :
    Size (Large (d+3)) (b+m) := by
  have right := g.image bump (by
    rintro _ ⟨_,a,u,rfl,_⟩ _ ⟨_,b,v,rfl,_⟩ e
    simpa [bump] using e)
  apply (union (add_head (a := 3) s) right (by
    rintro u ⟨v,_,rfl⟩ ⟨_,⟨_,a,w,rfl,g⟩,e⟩
    simp [bump] at e
    omega)).congr
  intro u
  constructor
  · rintro (⟨v,⟨a,b⟩,rfl⟩|⟨_,⟨⟨c,e⟩,x,v,rfl,h⟩,rfl⟩)
    · unfold Allowed at a
      exact ⟨⟨by simp [Allowed];exact a,by simp;omega⟩,3,v,rfl,by omega⟩
    simp [Allowed] at c
    simp at e
    exact ⟨⟨by simp [Allowed,bump];exact ⟨.inr (by omega),c.2⟩,by simp [bump];omega⟩,x+1,v,rfl,by omega⟩
  rintro ⟨⟨a,b⟩,x,v,rfl,h⟩
  simp at b
  have av : Allowed v := fun r hr => a r (.tail _ hr)
  by_cases eq : x = 3
  · subst x; exact .inl ⟨v,⟨av,by omega⟩,rfl⟩
  right
  refine ⟨(x-1)::v,⟨⟨?_,by simp;omega⟩,x-1,v,rfl,by omega⟩,?_⟩
  · simp [Allowed] at av ⊢
    exact ⟨.inr (by omega),av⟩
  simp [bump]; omega

theorem small_large {d : Nat} (h : d < 3) : Size (Large d) 0 := by
  apply zero
  rintro u ⟨⟨_,le⟩,a,t,rfl,b⟩
  simp at le
  omega

theorem empty_size : Size (Signature 0) 1 := by
  apply (singleton ([] : Code)).congr
  intro u
  constructor
  · rintro rfl; simp [Signature,Allowed]
  rintro ⟨a,b⟩
  cases u with
  | nil => rfl
  | cons x t =>
    have := a x (.head _)
    simp at b
    omega

theorem counts_exist (d : Nat) : ∃ b m, Size (Signature d) b ∧ Size (Large d) m := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => exact ⟨1,0,empty_size,small_large (by omega)⟩
    | succ n =>
      obtain ⟨b,m,s,l⟩ := ih n (by omega)
      by_cases h : n < 2
      · exact ⟨_,_,split_sig s (small_large (by omega)),small_large (by omega)⟩
      obtain ⟨a,_,z,_⟩ := ih (n-2) (by omega)
      have e : n = n-2+2 := by omega
      have g : Size (Large (n+1)) (a+m) := by
        have w : Size (Large (n-2+2)) m := by rwa [←e]
        simpa only [show n-2+3=n+1 by omega] using split_large z w
      exact ⟨_,_,split_sig s g,g⟩

noncomputable def number (d : Nat) : Nat := by
  classical
  exact if h : ∃ b, Size (Signature d) b then Classical.choose h else 0

theorem counts (d : Nat) : Size (Signature d) (number d) := by
  obtain ⟨b,_,g,_⟩ := counts_exist d
  have e : ∃ n, Size (Signature d) n := ⟨b,g⟩
  unfold number
  simp only [e,dite_true]
  exact Classical.choose_spec e

/-- Coefficient identity for (1 - 2z + z² - z³) N(z) = 1. -/
theorem coefficients :
    number 0 = 1 ∧ number 1 = 2 ∧ number 2 = 3 ∧
    ∀ d, number (d+3) + number (d+1) = 2 * number (d+2) + number d := by
  have one : Size (Signature 1) 2 := split_sig empty_size (small_large (by omega))
  have two : Size (Signature 2) 3 := split_sig one (small_large (by omega))
  refine ⟨(counts 0).unique empty_size,(counts 1).unique one,(counts 2).unique two,?_⟩
  intro d
  obtain ⟨_,m,_,g⟩ := counts_exist (d+2)
  have := (counts (d+2)).unique (split_sig (counts (d+1)) g)
  have := (counts (d+3)).unique (split_sig (counts (d+2)) (split_large (counts d) g))
  omega

theorem classes (d : Nat) :
    Size (fun u => ∃ v, width v = d ∧ sig v = u) (number d) ∧
    ∀ v w, width v = d → width w = d → (Walk Move v w ↔ sig v = sig w) :=
  ⟨(counts d).congr (fun u => realized u d),fun _ _ hv hw => fixed_width (hv.trans hw.symm)⟩

end Rook.Tiles

-- Encoding
namespace Rook.Tiles
open Finite

/-- Read a word with current upper bound q and final bound d.
    At the root q is the minimum. For a nonempty complete block, the last
    letter must be d-1. -/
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

theorem balance (h : Steps q d u) (i : Nat) :
    u.count i + hit q i = hit d i + (drops q u).countP (cover i) := by
  induction u generalizing q with
  | nil => simp [Steps] at h; simp [drops,h]
  | cons a u ih =>
    obtain ⟨le,_,s⟩ := h
    have e := ih s
    simp only [hit] at e
    simp only [List.count_cons,drops,hit]
    by_cases small : a < q
    · simp [small, List.countP_cons,cover]
      repeat' first | split at e | split
      all_goals omega
    have eq : q = a := by omega
    simp [eq]
    repeat' first | split at e | split
    all_goals omega

theorem occurs (s : Steps q d u) (lo : q ≤ i) (hi : i < d) : i ∈ u := by
  have e := balance s i
  simp [hit, Nat.not_lt_of_ge lo,hi] at e
  exact List.count_pos_iff.mp (by omega)

theorem conservation (h : Double q d u) (lo : q ≤ i) (hi : i < d) :
    u.count i = 1 + (drops q u).countP (cover i) ∧ (drops q u).countP (cover i) ≤ 1 := by
  have e := balance h.2.1 i
  simp [hit,Nat.not_lt_of_ge lo,hi] at e
  have := h.2.2.2 i
  omega

def emit (q : Nat) : Code → Code
  | [] => []
  | 0::t => q::emit (q+1) t
  | (r+1)::t => List.range' q (r+1) ++ List.range' q (r+1) ++ emit (q+(r+1)) t

theorem ramp (h : q+a ≤ d) : Steps q d (List.range' q a ++ u) ↔ Steps (q+a) d u := by
  induction a generalizing q with
  | zero => simp
  | succ a ih =>
    rw [List.range'_succ, List.cons_append]
    simp only [Steps,Nat.le_refl, true_and, show q < d by omega]
    rw [ih (by omega),show q+1+a=q+(a+1) by omega]

theorem mem_ramp : i ∈ List.range' q a ↔ q ≤ i ∧ i < q+a := by
  rw [List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨k,t,rfl⟩;omega
  intro h
  exact ⟨i-q,by omega,by omega⟩

theorem count_ramp : (List.range' q a).count i = if q ≤ i ∧ i < q+a then 1 else 0 := by
  induction a generalizing q with
  | zero => simp
  | succ a ih =>
    simp only [List.range'_succ,List.count_cons,ih,beq_iff_eq]
    repeat' split
    all_goals omega

theorem lo_emit (q : Nat) (v : Code) (i : Nat) (hi : i ∈ emit q v) : q ≤ i := by
  induction v generalizing q with
  | nil => simp [emit] at hi
  | cons a v ih =>
    cases a with
    | zero =>
      simp only [emit,List.mem_cons] at hi
      rcases hi with rfl|h
      · omega
      have := ih _ h
      omega
    | succ a =>
      simp only [emit,List.mem_append,mem_ramp] at hi
      rcases hi with (h|h)|h
      · omega
      · omega
      have := ih _ h
      omega

theorem forward_word (q : Nat) (t : Code) : Double q (q+width t) (emit q t) := by
  refine ⟨by omega,?_,lo_emit q t,?_⟩
  · induction t generalizing q with
    | nil => simp [emit,Steps,width]
    | cons a t ih =>
      cases a with
      | zero => simp [emit,Steps,width,←Nat.add_assoc,ih];omega
      | succ a =>
        simp only [emit,width,Nat.max_eq_left (show 1 ≤ a+1 by omega),List.append_assoc]
        rw [ramp (by omega)]
        have change : Steps q (q+(a+1+width t)) (List.range' q (a+1) ++ emit (q+(a+1)) t) :=
          (ramp (by omega)).mpr (by rw [←Nat.add_assoc q (a+1)]; exact ih _)
        rw [List.range'_succ,List.cons_append] at change ⊢
        exact ⟨by omega,change.2⟩
  · intro i
    induction t generalizing q with
    | nil => simp [emit]
    | cons a t ih =>
      cases a with
      | zero =>
        by_cases e : i = q
        · have h : i ∉ emit (q+1) t := fun h => by have := lo_emit _ _ _ h;omega
          subst q; simp [emit,List.count_eq_zero_of_not_mem h]
        simpa [emit,List.count_cons,Ne.symm e] using ih (q+1)
      | succ a =>
        simp only [emit,List.count_append,count_ramp]
        split
        · rename_i h
          have ne : i ∉ emit (q+(a+1)) t := fun e => by have := lo_emit _ _ _ e;omega
          rw [List.count_eq_zero_of_not_mem ne];omega
        simpa using ih (q+(a+1))

theorem step_bound (s : Steps q d u) (h : i ∈ u) : i < d := by
  induction u generalizing q with
  | nil => contradiction
  | cons a u ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact s.2.1
    exact ih s.2.2 h

/-- Without repeats a prefix starting at its minimum is the staircase. -/
theorem staircase (s : Steps q d (u++v)) (lo : ∀ i ∈ u, q ≤ i)
    (once : ∀ i, u.count i ≤ 1) : u = List.range' q u.length := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    have e : a = q := Nat.le_antisymm s.1 (lo a (.head _))
    subst a
    have a := once q
    simp at a
    have g : ∀ i ∈ u, q+1 ≤ i := by
      intro i hi
      have := lo i (.tail _ hi)
      have ne : i ≠ q := by
        intro e
        subst i
        have := List.count_pos_iff.mpr hi
        omega
      omega
    have o : ∀ i, u.count i ≤ 1 := by
      intro i
      have h := once i
      rw [List.count_cons] at h
      omega
    rw [List.length_cons,List.range'_succ]
    exact congrArg (List.cons q) (ih s.2.2 g o)

theorem peel (s : Double q d u) (top : q+a ≤ d)
    (once : ∀ i, q ≤ i → i < q+a → u.count i ≤ 1) :
    ∃ v, u = List.range' q a ++ v ∧ Double (q+a) d v := by
  induction a generalizing q u with
  | zero => exact ⟨u,by simp,by simpa using s⟩
  | succ a ih =>
    cases u with
    | nil => have := s.2.1; simp [Steps] at this;omega
    | cons b u =>
      have eq : b = q := Nat.le_antisymm s.2.1.1 (s.2.2.1 b (.head _))
      subst b
      have ne : q ∉ u := by
        intro h
        have := once q (by omega) (by omega)
        simp at this
        have := List.count_pos_iff.mpr h
        omega
      have r : Double (q+1) d u := by
        refine ⟨by omega,s.2.1.2.2,?_,?_⟩
        · intro i hi
          have := s.2.2.1 i (.tail _ hi)
          have : i ≠ q := fun e => ne (e ▸ hi)
          omega
        intro i
        have h := s.2.2.2 i
        rw [List.count_cons] at h
        omega
      obtain ⟨v,h,e⟩ := ih r (by omega) (by
        intro i lo hi
        have h := once i (by omega) (by omega)
        rw [List.count_cons] at h
        omega)
      refine ⟨v,by simp [List.range'_succ,h],?_⟩
      rwa [show q+(a+1)=q+1+a by omega]

theorem decompose (s : Double q d u) : ∃ t, emit q t = u ∧ q + width t = d := by
  generalize h : u.length = m
  induction m using Nat.strongRecOn generalizing u q with
  | ind m ih =>
    cases u with
    | nil =>
      have := s.2.1
      simp [Steps] at this
      exact ⟨[],rfl,by simp [width,this]⟩
    | cons b u =>
      have eq : b = q := Nat.le_antisymm s.2.1.1 (s.2.2.1 b (.head _))
      subst b
      have qd := s.2.1.2.1
      by_cases mem : q ∈ u
      · obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
        subst u
        let p := q::l
        let w := q::r
        have st : Steps q d (p++w) := s.2.1
        have lo : ∀ i ∈ p, q ≤ i := fun i hi =>
          s.2.2.1 i (List.mem_append_left w hi)
        have last : Steps q d w := by
          suffices ∀ t : Code, ∀ j, Steps j d (t++w) → Steps q d w from this p q st
          intro t
          induction t with
          | nil => exact fun j h => ⟨by omega,h.2⟩
          | cons _ t it => exact fun _ h => it _ h.2.2
        have all : ∀ i, p.count i + w.count i ≤ 2 := by
          intro i
          rw [← List.count_append]
          exact s.2.2.2 i
        have rp := staircase st lo (by
          intro i
          by_cases e : i ∈ p
          · have upper := step_bound st (List.mem_append_left w e)
            have j := List.count_pos_iff.mpr (occurs last (lo i e) upper)
            have := all i
            omega
          simp [List.count_eq_zero_of_not_mem e])
        have upper : q+p.length ≤ d := by
          have a : q+l.length ∈ p := by
            rw [rp]
            rw [mem_ramp]
            simp [p]
          have := step_bound st (List.mem_append_left w a)
          simp [p];omega
        have sw : Double q d w :=
          ⟨by omega,last,fun i hi => s.2.2.1 i (List.mem_append_right p hi),
            fun i => by have := all i; omega⟩
        obtain ⟨v,e,sv⟩ := peel sw upper (by
          intro i a b
          have mem : i ∈ p := by
            rw [rp]
            exact mem_ramp.mpr ⟨a,b⟩
          have := List.count_pos_iff.mpr mem
          have := all i
          omega)
        have shorter : v.length < m := by
          have := congrArg List.length e
          simp [p,w] at this h
          omega
        obtain ⟨t,et,wt⟩ := ih v.length shorter sv rfl
        refine ⟨(l.length+1)::t,?_,?_⟩
        · change emit q ((l.length+1)::t) = p++w
          simp only [emit,List.append_assoc]
          change emit (q+(l.length+1)) t = v at et
          rw [et,e]
          exact congrArg (fun z => z ++ (List.range' q p.length ++ v)) rp.symm
        · simp [p] at wt
          simp [width];omega
      have m1 : (q::u).count q ≤ 1 := by simp [List.count_eq_zero_of_not_mem mem]
      obtain ⟨v,e,sv⟩ := peel s (a:=1) (by omega) (by
        intro i a b
        rwa [show i=q by omega])
      simp [List.range'_succ] at e
      subst v
      obtain ⟨t,et,wt⟩ := ih u.length (by simp at h;omega) sv rfl
      exact ⟨0::t,by simp [emit,et],by simp [width];omega⟩

theorem drops_range (q k : Nat) (u : Code) :
    drops q (List.range' q k ++ u) = drops (q+k) u := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ,List.cons_append]
    simp only [drops,Nat.lt_irrefl,ite_false]
    rw [ih,show q+1+k=q+(k+1) by omega]

theorem drops_tile (q r : Nat) (u : Code) :
    drops q (emit q ((r+1)::u)) =
      (q,q+(r+1)) :: drops (q+(r+1)) (emit (q+(r+1)) u) := by
  rw [emit,List.append_assoc,drops_range]
  conv => lhs; arg 2; lhs; rw [List.range'_succ]
  simp only [List.cons_append,drops,show q<q+(r+1) by omega,ite_true]
  rw [drops_range,show q+1+r=q+(r+1) by omega]

theorem drops_zero (q : Nat) (u : Code) :
    drops q (emit q (0::u)) = drops (q+1) (emit (q+1) u) := by simp [emit,drops]

theorem above (q : Nat) (u : Code) (k : Nat × Nat)
    (h : k ∈ drops q (emit q u)) : q ≤ k.1 := by
  induction u generalizing q with
  | nil => simp [emit,drops] at h
  | cons a t ih =>
    cases a with
    | zero =>
      rw [drops_zero] at h
      have := ih _ h
      omega
    | succ a =>
      rw [drops_tile] at h
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_refl _
      have := ih _ h
      omega

theorem drops_unique (wu : width u = width v)
    (e : drops q (emit q u) = drops q (emit q v)) : u = v := by
  induction u generalizing v q with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp [width] at wu <;> omega
  | cons a u ih =>
    cases v with
    | nil => simp [width] at wu <;> omega
    | cons b v =>
      cases a <;> cases b
      · rw [drops_zero,drops_zero] at e
        exact congrArg (List.cons 0) (ih (by simp [width] at wu <;> omega) e)
      · rw [drops_zero,drops_tile] at e
        have bad := above (q+1) u _ (e.symm ▸ List.mem_cons_self)
        simp at bad; omega
      · rw [drops_tile,drops_zero] at e
        have bad := above (q+1) v _ (e ▸ List.mem_cons_self)
        simp at bad; omega
      · rw [drops_tile,drops_tile] at e
        obtain ⟨eq,tail⟩ := List.cons.inj e
        simp at eq
        subst_vars
        exact congrArg (List.cons _) (ih (by simp [width] at wu <;> omega) tail)

def part (b : Nat × Nat) : Code :=
  if b.2-b.1=2 then [1,1] else [b.2-b.1]

def scan (q : Nat) (u : Code) := (drops q u).flatMap part

theorem scan_emit (q : Nat) (u : Code) : scan q (emit q u) = sig u := by
  unfold scan
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    cases a with
    | zero => rw [drops_zero,sig_zero,ih]
    | succ a =>
      rw [drops_tile,List.flatMap_cons,ih]
      match a with
      | 0 | 1 | _+2 => simp [part,sig]

end Rook.Tiles

-- Moves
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

theorem good_zero (du : Double 0 d u) : Good 0 d u :=
  ⟨du.2.1,fun i => by simpa [hit] using du.2.2.2 i⟩

theorem tail (g : Good q d (x::u)) : Good (x+1) d u := by
  refine ⟨g.1.2.2,?_⟩
  intro i
  have h := g.2 i
  have l := g.1.1
  simp only [List.count_cons,beq_iff_eq,hit] at h ⊢
  repeat' first | split at h | split
  all_goals omega

theorem strict_after (g : Good q d (x::b::u)) (low : x < q) : b=x+1 := by
  have z := g.1.2.2.1
  apply Classical.byContradiction
  intro ne
  have mem : x ∈ b::u := by
    by_cases e : b=x
    · simp [e]
    exact .tail _ (occurs g.1.2.2.2.2 (by omega) g.1.2.1)
  have a := List.count_pos_iff.mpr mem
  have k := g.2 x
  simp only [List.count_cons_self,hit,low,ite_true] at k
  omega

theorem down (gx : Good q d (x::b::u)) (gy : Good q d (y::b::v)) (lt : y < x) :
    q=x ∧ b=y+1 := by
  have := gx.1.1
  have by' := gy.1.2.2.1
  refine ⟨?_, strict_after gy (by omega)⟩
  apply Classical.byContradiction
  intro ne
  have := strict_after gx (by omega)
  omega

theorem later (gu : Good q d (m++u)) (gv : Good q d (m++v)) :
    ∃ p, Good p d u ∧ Good p d v := by
  induction m generalizing q with
  | nil => exact ⟨q,gu,gv⟩
  | cons a m ih => exact ih (tail gu) (tail gv)

theorem impossible_swap (lt : y < x)
    (gu : Good q d (x::b::(m++y::t))) (gv : Good q d (y::b::(m++x::t))) : False := by
  obtain ⟨rfl,rfl⟩ := down gu gv lt
  obtain ⟨p,gy,gx⟩ := later (tail (tail gu)) (tail (tail gv))
  cases t with
  | nil =>
    have := gy.1.2.2
    have := gx.1.2.2
    simp only [Steps] at *
    omega
  | cons c s =>
    obtain ⟨_,eq⟩ := down gx gy lt
    have h := gu.2 (y+1)
    simp only [List.count_cons,List.count_append,beq_iff_eq,hit,eq,ite_true] at h
    repeat' split at h
    all_goals omega

abbrev Events := List (Nat × Nat)

inductive Step : Events → Events → Prop where
  | shift (y x : Nat) (lt : y < x) (l : Events) :
      Step ((y+1,x+1)::l) ((y,x)::l)
  | bisect (y : Nat) (l : Events) :
      Step ((y,y+2)::l) ((y,y+1)::(y+1,y+2)::l)
  | rev {u v : Events} : Step u v → Step v u
  | keep (k : Nat × Nat) {u v : Events} : Step u v → Step (k::u) (k::v)

theorem change_step (lt : y < x) (gu : Good q d (x::t)) (gv : Good q d (y::t)) :
    Step (drops q (x::t)) (drops q (y::t)) := by
  cases t with
  | nil =>
    have := gu.1.2.2
    have := gv.1.2.2
    simp only [Steps] at *
    omega
  | cons b s =>
    obtain ⟨rfl,rfl⟩ := down gu gv lt
    simp [drops,lt]
    exact .shift _ _ lt _

theorem swap_step (lt : y < x)
    (gu : Good q d (x::(m++y::t))) (gv : Good q d (y::(m++x::t))) :
    Step (drops q (x::(m++y::t))) (drops q (y::(m++x::t))) := by
  cases m with
  | cons b m => exact False.elim (impossible_swap lt gu gv)
  | nil =>
    have l := gv.1.2.2.1
    have h := gu.1.1
    have e : q = x := by
      apply Classical.byContradiction
      intro ne
      have := strict_after gu (by omega)
      omega
    have f : x = y+1 := by omega
    cases t with
    | nil =>
      have := gu.1.2.2.2.2
      have := gv.1.2.2.2.2
      simp only [Steps] at *
      omega
    | cons c s =>
      have g := strict_after (tail gu) (by omega)
      simp [drops,e,f,g,show y<y+1+1 by omega]
      exact .bisect _ _

theorem edit_step (r : Raw u v) (gu : Good q d u) (gv : Good q d v) :
    Step (drops q u) (drops q v) := by
  induction r generalizing q with
  | change ne t =>
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact .rev (change_step lt gv gu)
    exact change_step lt gu gv
  | swap ne m t =>
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact .rev (swap_step lt gv gu)
    exact swap_step lt gu gv
  | keep a r ih =>
    have e := ih (tail gu) (tail gv)
    simp only [drops]
    split
    · exact .keep _ e
    exact e

theorem step_sig {l k : Events} (s : Step l k) : l.flatMap part = k.flatMap part := by
  induction s with
  | shift y x _ l => simp [part]
  | bisect y l => simp [part]
  | rev _ ih => exact ih.symm
  | keep _ _ ih => simp [ih]

theorem raw_rev (r : Raw u v) : Raw v u := by
  induction r with
  | change h t => exact .change h.symm t
  | swap h m t => exact .swap h.symm m t
  | keep a _ ih => exact .keep a ih

theorem raw_prefix (s : Code) (r : Raw u v) : Raw (s++u) (s++v) := by
  induction s with
  | nil => exact r
  | cons a s ih => exact .keep a ih

theorem slide_raw (q r : Nat) (t : Code) :
    Raw (emit q (0::(r+1)::t)) (emit q ((r+1)::0::t)) := by
  have e : List.range' (q+1) (r+1) = List.range' (q+1) r ++ [q+(r+1)] := by
    rw [List.range'_concat,Nat.one_mul,show q+1+r=q+(r+1) by omega]
  rw [emit,emit,emit,emit]
  conv => lhs; arg 2; lhs; lhs; rw [e]
  conv => rhs; lhs; lhs; rw [List.range'_succ]
  conv => rhs; lhs; rhs; rw [List.range'_succ]
  have e' : List.range' (q+1) r ++ [q+(r+1)] = List.range' (q+1) (r+1) := e.symm
  simp only [List.cons_append,List.append_assoc,List.nil_append,show q+1+(r+1)=q+(r+1)+1 by omega]
  apply Raw.keep
  apply raw_prefix
  rw [← e',List.append_assoc,List.cons_append,List.nil_append]
  exact .change (by omega) _

theorem split_raw (q : Nat) (u : Code) :
    Raw (emit q (2::u)) (emit q (1::1::u)) := by
  change Raw (q::(q+1)::q::(q+1)::emit (q+2) u)
    (q::q::(q+1)::(q+1)::emit (q+2) u)
  exact .keep _ (.swap (by omega) [] _)

theorem move_raw (e : Move u v) (q : Nat) :
    emit q u = emit q v ∨ Raw (emit q u) (emit q v) := by
  induction e generalizing q with
  | slide r t =>
    cases r with
    | zero => exact .inl rfl
    | succ r => exact .inr (slide_raw _ _ _)
  | split => exact .inr (split_raw _ _)
  | rev _ ih =>
    rcases ih q with h|h
    · exact .inl h.symm
    exact .inr (raw_rev h)
  | keep r e ih =>
    cases r with
    | zero =>
      rw [emit,emit]
      rcases ih (q+1) with h|h
      · exact .inl (congrArg _ h)
      exact .inr (.keep _ h)
    | succ r =>
      rw [emit,emit]
      rcases ih (q+(r+1)) with h|h
      · left; rw [h]
      exact .inr (raw_prefix _ h)

theorem build (w : width u = d) : Double 0 d (emit 0 u) := by
  simpa [w] using forward_word 0 u

theorem project (w : width u = d) (p : Walk Move u v) :
    Walk (Edit d) (emit 0 u) (emit 0 v) := by
  induction p with
  | refl => exact .refl
  | @next a b h e ih =>
    have wa : width a = d := by rw [←w,mass,mass,(tiles_iff.mp h).1,(tiles_iff.mp h).2]
    have wb : width b = d := by rw [←wa,mass,mass,(invariant e).1,(invariant e).2]
    rcases move_raw e 0 with s|s
    · rwa [←s]
    exact ih.next ⟨build wa,build wb,s⟩

theorem scan_iff (du : Double 0 d u) (dv : Double 0 d v) :
    Walk (Edit d) u v ↔ scan 0 u = scan 0 v := by
  constructor
  · intro h
    clear dv
    induction h with
    | refl => rfl
    | next _ e ih =>
      exact ih.trans (step_sig (edit_step e.2.2 (good_zero e.1) (good_zero e.2.1)))
  obtain ⟨a,rfl,ha⟩ := decompose du
  obtain ⟨b,rfl,hb⟩ := decompose dv
  rw [scan_emit,scan_emit]
  exact fun e => project (by omega) ((fixed_width (by omega)).mpr e)

theorem possible (s : Code) (d : Nat) :
    Signature d s ↔ ∃ u, Double 0 d u ∧ scan 0 u = s := by
  rw [realized]
  constructor
  · rintro ⟨a,w,rfl⟩
    exact ⟨_,build w,scan_emit 0 a⟩
  rintro ⟨u,h,rfl⟩
  obtain ⟨v,rfl,w⟩ := decompose h
  exact ⟨v,by omega,(scan_emit 0 v).symm⟩

theorem counted (d : Nat) :
    Size (fun s => ∃ u, Double 0 d u ∧ scan 0 u = s) (number d) :=
  (counts d).congr (fun s => possible s d)

end Rook.Tiles

-- Packing
namespace Rook.Tiles

def Valid (d : Nat) : Nat → Events → Prop
  | q, [] => q ≤ d
  | q, (a,b)::l => q ≤ a ∧ a < b ∧ Valid d b l

def pack (d : Nat) : Nat → Events → Code
  | q, [] => List.replicate (d-q) 0
  | q, (a,b)::l => List.replicate (a-q) 0 ++ (b-a)::pack d b l

variable {q d : Nat} {u v : Code} {l k : Events}

theorem pack_next (h : Valid d (q+1) l) :
    Valid d q l ∧ pack d q l = 0::pack d (q+1) l := by
  cases l with
  | nil =>
    simp only [Valid,pack] at *
    refine ⟨by omega,?_⟩
    rw [show d-q=d-(q+1)+1 by omega,List.replicate_succ]
  | cons p l =>
    obtain ⟨a,b⟩ := p
    simp only [Valid,pack] at *
    refine ⟨⟨by omega,h.2⟩,?_⟩
    rw [show a-q=a-(q+1)+1 by omega,List.replicate_succ,List.cons_append]

theorem inverse (w : q+width u=d) :
    Valid d q (drops q (emit q u)) ∧ pack d q (drops q (emit q u)) = u := by
  induction u generalizing q with
  | nil => simp [width] at w; simp [w,drops,emit,Valid,pack]
  | cons a u ih =>
    simp only [width] at w
    cases a with
    | zero =>
      rw [drops_zero]
      obtain ⟨h,r⟩ := ih (q:=q+1) (by omega)
      obtain ⟨v,e⟩ := pack_next h
      exact ⟨v,by rw [e,r]⟩
    | succ a =>
      rw [drops_tile]
      obtain ⟨h,r⟩ := ih (q:=q+(a+1)) (by omega)
      simp [Valid,pack,show q<q+(a+1) by omega,h,r]

theorem prefixed (t : Code) (h : Move u v) : Move (t++u) (t++v) := by
  induction t with
  | nil => exact h
  | cons a s ih => exact .keep a ih

theorem lift_step (s : Step l k) (a : Valid d q l) (b : Valid d q k) :
    Move (pack d q l) (pack d q k) := by
  induction s generalizing q with
  | shift y x lt l =>
    simp only [pack]
    have lo := b.1
    have e := (pack_next a.2.2).2
    rw [e,show y+1-q=y-q+1 by omega,List.replicate_succ',List.append_assoc,
      show x+1-(y+1)=x-y by omega]
    exact prefixed _ (.slide _ _)
  | bisect y l =>
    simp [pack]
    exact prefixed _ (.split _)
  | rev _ ih => exact .rev (ih b a)
  | keep p _ ih =>
    obtain ⟨x,y⟩ := p
    rw [pack,pack]
    exact prefixed _ (.keep _ (ih a.2.2 b.2.2))

theorem edges (hu : width u=d) (hv : width v=d) :
    Move u v ∧ u ≠ v ↔ Edit d (emit 0 u) (emit 0 v) := by
  have a := inverse (u:=u) (q:=0) (d:=d) (by omega)
  have b := inverse (u:=v) (q:=0) (d:=d) (by omega)
  constructor
  · rintro ⟨m,ne⟩
    refine ⟨build hu,build hv,?_⟩
    rcases move_raw m 0 with eq|r
    · exact False.elim (ne (drops_unique (hu.trans hv.symm) (congrArg (drops 0) eq)))
    exact r
  intro e
  have r := edit_step e.2.2 (good_zero e.1) (good_zero e.2.1)
  have m := lift_step r a.1 b.1
  rw [a.2,b.2] at m
  refine ⟨m,?_⟩
  intro h
  have neq : ∀ {s t}, Raw s t → s ≠ t := by
    intro s t z
    induction z with
    | change n _ | swap n _ _ => exact fun g => n (List.cons.inj g).1
    | keep a _ ih => exact fun g => ih (List.cons.inj g).2
  exact neq e.2.2 (congrArg _ h)

end Rook.Tiles

-- Total
namespace Rook.Finite

variable {α β : Type} {P Q : α → Prop} {f g : α → Nat} {m n : Nat}

def Total (P : α → Prop) (f : α → Nat) (n : Nat) :=
  ∃ l, Lists P l ∧ (l.map f).sum = n

theorem Total.unique (p : Total P f m) (q : Total P f n) : m = n := by
  obtain ⟨l,⟨hl,h⟩,rfl⟩ := p
  obtain ⟨r,⟨hr,g⟩,rfl⟩ := q
  have p := (((List.perm_ext_iff_of_nodup hl hr).mpr
    (fun a => (h a).trans (g a).symm)).map f)
  suffices ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum from this p
  intro a b h
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem Total.congr (p : Total P f m) (e : ∀ x, P x ↔ Q x) :
    Total Q f m := by
  rwa [show Q = P from funext (fun x => propext (e x).symm)]

theorem Total.union (p : Total P f m) (q : Total Q f n)
    (dis : ∀ x, P x → Q x → False) : Total (fun x => P x ∨ Q x) f (m+n) := by
  obtain ⟨l,⟨hl,h⟩,rfl⟩ := p
  obtain ⟨r,⟨hr,g⟩,rfl⟩ := q
  refine ⟨l++r,⟨List.nodup_append.mpr ⟨hl,hr,?_⟩,?_⟩,by simp⟩
  · rintro a ha b hb rfl
    exact dis a ((h a).mp ha) ((g a).mp hb)
  · simp [h,g]

theorem partition (P : α → Prop) (f : α → Nat) (key : α → β) (w : β → Nat) (keys : List β)
    (nd : keys.Nodup)
    (exactSum : ∀ a ∈ keys, Total (fun x => P x ∧ key x = a) f (w a)) :
    Total (fun x => P x ∧ key x ∈ keys) f (keys.map w).sum := by
  induction keys with
  | nil => exact ⟨[],by simp [Lists]⟩
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have p := exactSum a (.head _)
    have q := ih nl (fun b hb => exactSum b (.tail _ hb))
    rw [List.map_cons, List.sum_cons]
    apply (p.union q (by rintro x ⟨_,rfl⟩ ⟨_,h⟩; contradiction)).congr
    intro x
    simp only [List.mem_cons,and_or_left]

theorem map_mul (l : List α) (k : Nat) (e : ∀ a ∈ l, g a = k*f a) :
    (l.map g).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add,e a (.head _),
      ih (fun b hb => e b (.tail _ hb))]

theorem Total.image {h : β → Nat} (p : Total P f m) (F : α → β) (k : Nat)
    (inj : ∀ a, P a → ∀ b, P b → F a = F b → a = b)
    (val : ∀ a, P a → h (F a) = k*f a) :
    Total (fun y => ∃ x, P x ∧ F x = y) h (k*m) := by
  obtain ⟨l,⟨nd,mem⟩,rfl⟩ := p
  refine ⟨l.map F,⟨?_,by simp [mem]⟩,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    have sub : ∀ a ∈ l, P a := fun a => (mem a).mp
    clear mem
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
      refine List.pairwise_cons.mpr ⟨?_,ih nl (fun b hb => sub b (.tail _ hb))⟩
      intro b hb he
      have := inj a (sub a (.head _)) b (sub b (.tail _ hb)) he
      exact na (this.symm ▸ hb)
  rw [List.map_map]
  exact map_mul _ _ (fun a ha => val a ((mem _).mp ha))

theorem constant (p : Size P m) (k : Nat) : Total P (fun _ => k) (m*k) := by
  obtain ⟨l,h,rfl⟩ := p
  refine ⟨l,h,?_⟩
  clear h
  induction l <;> simp_all [Nat.succ_mul,Nat.add_comm]

end Rook.Finite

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
