module
public import WeakUnits.GlobularProducts
public import WeakUnits.InternalFixedBoundaries

@[expose] public section

/-! # Boundaries of products and the criterion for composing over prescribed faces -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {F : Family V} {n k i j : Nat}

theorem side_pair (n k : Nat) (e : Bool) {A B : (strict n).Obj}
    (a : (cells n (k+1)).obj A) (b : (cells n (k+1)).obj B) :
    side n k e _ ((pairs n (k+1)).pair a b) =
      (pairs n k).pair (side n k e A a) (side n k e B b) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => cases e <;> rfl
    | succ k => exact congrArg (Slot.mk _ _) (ih k a.term b.term)

theorem lateral (s : k+1 ≤ n) (h : i < k)
    {A : (strict n).Obj} {a b c : (cells n (k+1)).obj A} (p : productAt n (k+1) i A a b c)
    (e : Bool) :
    productAt n k i A (side n k e A a) (side n k e A b) (side n k e A c) := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero =>
        change Across (pairs n (k+1)) A a b c at p
        obtain ⟨u,v,w,f,g,rfl,rfl,rfl⟩ := p
        refine ⟨u,v,w,_,_,rfl,rfl,congrArg (Slot.mk u w) ?_⟩
        exact (side_map n k e (Enriched.toGraph A |>.compose u v w) _).trans
          (congrArg ((cells n k).map _) (side_pair n k e f g))
      | succ i =>
        change Within (cells n (k+1)) (productAt n (k+1) i) A a b c at p
        obtain ⟨u,v,f,g,t,rfl,rfl,rfl,r⟩ := p
        exact ⟨u,v,_,_,_,rfl,rfl,rfl,ih (Nat.le_of_succ_le_succ s)
          (Nat.lt_of_succ_lt_succ h) r⟩

theorem external_faces (e : Bool) (s : k+1 ≤ n)
    {A : (strict n).Obj} {a b c : (cells n (k+1)).obj A} (p : productAt n (k+1) k A a b c) :
    side n k e A c = side n k e A (if e then b else a) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      change Across (pairs n 0) A a b c at p
      obtain ⟨_,_,_,_,_,rfl,rfl,rfl⟩ := p
      cases e <;> rfl
    | succ k =>
      change Within (cells n (k+1)) (productAt n (k+1) k) A a b c at p
      obtain ⟨u,v,f,g,t,rfl,rfl,rfl,r⟩ := p
      have w := congrArg (Slot.mk (F := cells n k) (A := A) u v) (ih (Nat.le_of_succ_le_succ s) r)
      cases e <;> exact w

theorem end_side (h : i < k) (e d : Bool) {A : (strict n).Obj}
    (a : (cells n (k+1)).obj A) :
    endAt n k i h e A (side n k d A a) = endAt n (k+1) i (Nat.lt_succ_of_lt h) e A a := by
  induction n generalizing k i with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => rfl
      | succ i => exact congrArg (Slot.mk _ _) (ih (Nat.lt_of_succ_lt_succ h) a.term)

end
end WeakUnits.StrictTower.Globes
