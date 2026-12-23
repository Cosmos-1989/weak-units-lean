module
public import WeakUnits.PlaneSquares

@[expose] public section

/-! # Spelling a positive path by its generating edges -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace PathCode
variable {E : (objects O).Ends → Type} {a : (objects O).Ends}
abbrev paths (E : (objects O).Ends → Type) := free (objects O).next E

def spelling : ∀ {a}, Term (objects O).next E a → List (Sigma E)
  | _, .gen y => [⟨_,y⟩]
  | _, .mul _ u v => spelling u ++ spelling v

theorem invariant {x y : Term (objects O).next E a} (e : Eqn x y) :
    spelling x = spelling y := by
  induction e with
  | same => rfl
  | sym _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh
  | cong _ _ _ ih jh => simp only [spelling,ih,jh]
  | assoc => exact List.append_assoc _ _ _
  | exchange ij p =>
    exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le ij
      (Nat.le_of_lt_succ ((objects O).next.below p)))).elim

def word (x : Piece (paths E)) : List (Sigma E) :=
  Quotient.lift spelling (fun _ _ h => invariant h) x.val

def edge (e : Sigma E) : Piece (paths E) := ⟨_,includeGen _ e.2⟩

def reads (x : Term (objects O).next E a) : Piece (paths E) :=
  ⟨a,Quotient.mk _ x⟩

variable {x y z : Piece (paths E)}

theorem cat (p : H x y z) : word z = word x ++ word y := by
  cases p with
  | join _ x y => exact Quotient.inductionOn₂ x y (fun _ _ => rfl)

inductive Spells : List (Sigma E) → Piece (paths E) → Prop
  | single (e : Sigma E) : Spells [e] (edge e)
  | cons (e : Sigma E) {s : List (Sigma E)} {x y : Piece (paths E)} :
    Spells s x → H (edge e) x y → Spells (e :: s) y

namespace Spells
variable {s t : List (Sigma E)}

theorem pos (p : Spells s x) : 0 < s.length := by cases p <;> exact Nat.zero_lt_succ _

theorem unique (p : Spells s x) (q : Spells s y) : x = y := by
  induction p generalizing y with
  | single =>
    cases q with
    | single => rfl
    | cons _ r => exact (Nat.lt_irrefl 0 r.pos).elim
  | cons _ r t ih =>
    cases q with
    | single => exact (Nat.lt_irrefl 0 r.pos).elim
    | cons _ h k => cases ih h; exact t.unique k

theorem append (p : Spells s x) (q : Spells t y) (r : H x y z) : Spells (s ++ t) z := by
  induction p generalizing z with
  | single => exact .cons _ q r
  | cons e _ u ih =>
    obtain ⟨a,v⟩ := Product.along (i := 0) rfl (u.line.2.2.symm.trans r.line.2.1)
    exact .cons e (ih v) (u.assoc r v)

end Spells

theorem spelled (x : Piece (paths E)) : Spells (word x) x := by
  rcases x with ⟨a,x⟩
  induction x using Quotient.inductionOn with | _ x =>
  induction x with
  | gen e => exact .single ⟨_,e⟩
  | @mul i a b c p x y hx hy =>
    obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((objects O).next.below p)))
    exact hx.append hy (.join (A := paths E) p (Quotient.mk _ x) (Quotient.mk _ y))

end PathCode

end
end WeakUnits.Cells.Plane
