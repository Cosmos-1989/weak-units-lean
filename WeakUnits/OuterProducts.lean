module
public import WeakUnits.WreathIntervals

@[expose] public section

/-! # Composition extracted by the two-column Segal bijection -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

open Interval.Enriched
variable {a b c : (homs K).obj x}

noncomputable def entry (t : K.obj X) (p : Pick x X) (i j h k) :=
  K.res (ray p i j h k) t

noncomputable def part (K : SetPre (wreath C)) (x : C.Obj) (n : Nat)
    (t : K.obj (rep x n)) (i j : Nat) (h : i ≤ j) (k : j ≤ n) := entry t (allId x n) i j h k

theorem entry_left (t : K.obj X) (p : Pick x X) (i j h k) :
    src K (entry t p i j h k) = K.res (vertex X i (Nat.le_trans h k)) t :=
  (K.comp _ _ _).trans (congrArg (fun f => K.res f _) (ray_left _ _ _ _ _))

theorem entry_right (t : K.obj X) (p : Pick x X) (i j h k) :
    dst K (entry t p i j h k) = K.res (vertex X j k) t :=
  (K.comp _ _ _).trans (congrArg (fun f => K.res f _) (ray_right _ _ _ _ _))

theorem entry_edge (t : K.obj X) (p : Pick x X) (i : Fin X.len) :
    entry t p i.val (i.val+1) (Nat.le_succ _) i.isLt = K.res (edge i (p i)) t :=
  congrArg (fun f => K.res f _) (ray_adjacent _ _)

theorem part_adj (t : K.obj (rep x n)) (i : Fin n) :
    part K x n t i.val (i.val+1) (Nat.le_succ _) i.isLt = (Strip.read K t).col i :=
  entry_edge t (allId x n) i

theorem part_single (a : (homs K).obj x) :
    part K x 1 a 0 1 (Nat.zero_le _) (Nat.le_refl _) = a :=
  (congrArg (fun f => K.res f a) (ray_self x)).trans (K.ident _)

theorem part_res (t : K.obj X) (p : Pick x X) (f : Arrow n X.len)
    {i j} (h : i ≤ j) (k : j ≤ n) :
    part K x n (K.res (test f p) t) i j h k =
      entry t p _ _ (f.mono _ _ (Nat.le_trans h k) k h) (f.bound _ k) :=
  (K.comp _ _ _).trans (congrArg (fun v => K.res v _) (ray_test _ _))

theorem strip_one {t u : K.obj (rep x (n+1))} (s : Spine K)
    (h : ∀ i, (Strip.read K t).col i = (Strip.read K u).col i) : t = u := by
  apply Spine.one s
  refine Strip.ext ?_ h
  intro i hi
  cases i with
  | zero =>
    let j : Fin (n+1) := ⟨0,Nat.succ_pos _⟩
    exact ((Strip.read K t).left j).symm.trans ((congrArg (src K) (h j)).trans
      ((Strip.read K u).left j))
  | succ i =>
    let j : Fin (n+1) := ⟨i,hi⟩
    exact ((Strip.read K t).right j).symm.trans ((congrArg (dst K) (h j)).trans
      ((Strip.read K u).right j))

noncomputable def double (h : dst K a = src K b) : Strip K (rep x 2) where
  obj i _ := if i = 0 then src K a else if i = 1 then dst K a else dst K b
  col j := if j.val = 0 then a else b
  left := by
    intro j
    change Fin 2 at j
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl
    · rfl
    exact h.symm
  right := by
    intro j
    change Fin 2 at j
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl|rfl <;> rfl

noncomputable def triple (h : dst K a = src K b) (g : dst K b = src K c) :
    Strip K (rep x 3) where
  obj i _ := if i = 0 then src K a else
    if i = 1 then dst K a else if i = 2 then dst K b else dst K c
  col j := if j.val = 0 then a else if j.val = 1 then b else c
  left := by
    intro j
    change Fin 3 at j
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl
    · rfl
    · exact h.symm
    exact g.symm
  right := by
    intro j
    change Fin 3 at j
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> rfl

noncomputable def product (s : Spine K) (a b : (homs K).obj x) : (homs K).obj x := by
  classical
  exact if h : dst K a = src K b then
    part K x 2 (s.build (double h)) 0 2 (Nat.zero_le _) (Nat.le_refl _) else a

theorem product_eq (s : Spine K) (t : K.obj (rep x 2)) :
    product s (part K x 2 t 0 1 (by decide) (by decide))
      (part K x 2 t 1 2 (by decide) (by decide)) = part K x 2 t 0 2 (by decide) (by decide) := by
  have h := (entry_right t (allId x 2) 0 1 (by decide) (show 1 ≤ 2 by decide)).trans
    (entry_left t (allId x 2) 1 2 (by decide) (show 2 ≤ 2 by decide)).symm
  have e : s.build (double h) = t := by
    apply strip_one (x := x) (n := 1) s
    rw [Spine.read]
    intro i
    change Fin 2 at i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · exact part_adj t (0 : Fin 2)
    exact part_adj t (1 : Fin 2)
  exact (dite_eq_left h).trans (congrArg (fun u => part K x 2 u 0 2 (by decide) (by decide)) e)

end WeakUnits.Theta.Strings
