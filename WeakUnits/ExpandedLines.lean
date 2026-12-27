module
public import WeakUnits.SimplePadding

@[expose] public section

/-! # A route after substitution is obtained by inserting lists of fresh letters -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Padding
variable {R : Amount G} {u v w : Tile (Adjoin G)} {e : Sigma E}
    {a b c : Sigma (Adjoin G)} {d f : Bool} {h m n : Nat} {q : Piece (paths E)}

variable {l l' r r' : List (Sigma G)} {a₁ a₂ b₁ b₂ t t' : List (Sigma (Adjoin G))}

structure Inserts (G : (paths E).Ends → Type) (n : Nat) (l : List (Sigma (Adjoin G))) : Prop where
  fresh : ∀ a, lifted a ∉ l
  empty : n = 0 → l = []

theorem Inserts.zero : Inserts G 0 [] := ⟨fun _ => List.not_mem_nil,fun _ => rfl⟩

inductive Expands (R : Amount G) :
    List (Sigma G) → List (Sigma (Adjoin G)) → Prop
  | nil : Expands R [] []
  | cons {α : Sigma G} {l p q t} :
    Inserts G (R.inlet α) p → Inserts G (R.outlet α) q → Expands R l t →
    Expands R (α :: l) (p ++ lifted α :: (q ++ t))

namespace Expands

theorem append (u : Expands R l t) (v : Expands R r t') :
    Expands R (l ++ r) (t ++ t') := by
  induction u with
  | nil => exact v
  | cons f g _ ih =>
    rw [List.cons_append,List.append_assoc,List.cons_append,List.append_assoc]
    exact .cons f g ih

theorem unique_old (a b : Sigma G) : lifted a = lifted b ↔ a = b := by
  cases a
  cases b
  constructor
  · intro h
    obtain ⟨rfl,e⟩ := Sigma.mk.inj h
    cases eq_of_heq e
    rfl
  exact fun h => congrArg lifted h

theorem contains (p : Expands R l t) (α : Sigma G) :
    lifted α ∈ t ↔ α ∈ l := by
  induction p with
  | nil => simp
  | cons f g _ ih =>
    simp only [List.mem_append,List.mem_cons,unique_old,ih,f.fresh,g.fresh,false_or]

theorem clear (p : Expands R l t) (h : R.clear l) : t = l.map lifted := by
  induction p with
  | nil => rfl
  | @cons α l p q t f g _ ih =>
    have w := h _ (List.mem_cons_self ..)
    rw [f.empty w.1,g.empty w.2,ih (fun a k => h _ (List.mem_cons.mpr (.inr k)))]
    rfl

theorem locate (h : Expands R (l ++ α :: r) t) :
    ∃ a b p q, t = (a ++ p) ++ lifted α :: (q ++ b) ∧
      Expands R l a ∧ Expands R r b ∧ Inserts G (R.inlet α) p ∧ Inserts G (R.outlet α) q := by
  induction l generalizing t with
  | nil =>
    cases h with
    | cons f g k => exact ⟨[],_,_,_,rfl,.nil,k,f,g⟩
  | cons β l ih =>
    rw [List.cons_append] at h
    cases h with
    | cons f g k =>
      obtain ⟨a,b,p,q,rfl,v,w,m,n⟩ := ih k
      exact ⟨_,_,_,_,by simp only [List.append_assoc,List.cons_append],.cons f g v,w,m,n⟩

end Expands

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
