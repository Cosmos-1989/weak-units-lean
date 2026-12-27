module
public import WeakUnits.HomSegal

@[expose] public section

/-! # Interval and triangle restrictions with a common inner parameter -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

open Interval.Enriched

def rep (x : C.Obj) (n : Nat) : Shape C := ⟨n,fun _ => x⟩

def test (a : Arrow n X.len) (p : Pick x X) : Hom (rep x n) X :=
  ⟨a,fun _ j _ => p j⟩

def endpoints (i j : Nat) (h : i ≤ j) (k : j ≤ n) : Arrow 1 n where
  atV a _ := if a = 0 then i else j
  bound _ _ := by split; exact Nat.le_trans h k; exact k
  mono a b _ _ e := by
    split <;> split
    · exact Nat.le_refl _
    · exact h
    · rename_i ha hb
      exact False.elim (ha (Nat.eq_zero_of_le_zero (Nat.le_trans e (Nat.le_of_eq hb))))
    · exact Nat.le_refl _

def triangle (i j k : Nat) (a : i ≤ j) (b : j ≤ k) (h : k ≤ n) : Arrow 2 n where
  atV l _ := if l = 0 then i else if l = 1 then j else k
  bound _ _ := by split <;> try split
                  all_goals omega
  mono _ _ _ _ _ := by repeat' split
                       all_goals omega

def ray (p : Pick x X) (i j : Nat) (h : i ≤ j) (k : j ≤ X.len) : Hom (susp x) X :=
  test (endpoints i j h k) p

theorem arrow_ext {p q : Arrow 1 n} (a : p.first = q.first) (b : p.last = q.last) : p = q := by
  apply Arrow.ext
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|t
  · exact b
  cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t)
  exact a

theorem ray_left (p : Pick x X) (i j h k) :
    mul (source x) (ray p i j h k) = vertex X i (Nat.le_trans h k) := point_one rfl

theorem ray_right (p : Pick x X) (i j h k) :
    mul (target x) (ray p i j h k) = vertex X j k := point_one rfl

theorem ray_zero (p : Pick x X) (i h) :
    ray p i i (Nat.le_refl _) h = atVertex (susp x) i h :=
  constant_iff _ rfl

theorem ray_adjacent (p : Pick x X) (i : Fin X.len) :
    ray p i.val (i.val+1) (Nat.le_succ _) i.isLt = edge i (p i) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro j t _ h
  obtain rfl := edge_unique i h
  rfl

def expandMap (f : C.hom x y) (n) : Hom (rep x n) (rep y n) :=
  ⟨Arrow.ident _,fun _ _ _ => f⟩

theorem ray_res (p : Pick y X) (f : C.hom x y) (i j a b) :
    mul (up f) (ray p i j a b) = ray (fun k => C.mul f (p k)) i j a b := by
  refine Hom.ext rfl ?_
  intro l k h t
  exact component (up f) (ray p i j a b) l l k (self l) t h

theorem repeat_column (f : C.hom x y) (j : Fin n) :
    mul (column (rep x n) j) (expandMap f n) = edge (X := rep y n) j f := by
  refine Hom.ext rfl ?_
  intro i l h t
  obtain rfl := edge_unique j t
  exact (component (column (rep x n) j) (expandMap f n) i j j t (self j) h).trans (C.left _)

def allId (x : C.Obj) (n : Nat) : Pick x (rep x n) := fun _ => C.unit _

theorem ray_test (p : Pick x X) (a : Arrow n X.len) {i j h k} :
    mul (ray (allId x n) i j h k) (test a p) =
      ray p _ _ (a.mono _ _ (Nat.le_trans h k) k h) (a.bound j k) := by
  refine Hom.ext (arrow_ext rfl rfl) ?_
  intro b l u _
  obtain ⟨t,w,v⟩ := split_cross (f := (endpoints _ _ h k)) (g := a) u
  exact (component _ (test a p) b t l w v u).trans (C.left _)

theorem ray_self (x : C.Obj) :
    ray (allId x 1) 0 1 (Nat.zero_le _) (Nat.le_refl _) = unit (susp x) :=
  (ray_adjacent (allId x 1) (0 : Fin 1)).trans ((single (C.unit _)).trans (up_unit _))

end WeakUnits.Theta.Strings
