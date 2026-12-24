module
public import WeakUnits.TravelRelations

@[expose] public section

/-! # Directed port-to-port paths are independent of the syntax of a word -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

open Expression
variable (D : Widths U) {w : U.Ends}

def unit (g : G w) : Travel G := fun i j l =>
  i < D.len (Tile.symbol g).src ∧ j < D.len (Tile.symbol g).tgt ∧ l = [⟨w,g⟩]

def raw : ∀ {w}, Term U.next G w → Travel G
  | _,.gen g => unit D g
  | _,.mul (i := i) _ x y =>
    if i = 0 then side (D.len (pack x).src) (D.len (pack x).tgt) (raw x) (raw y)
    else seq (raw x) (raw y)

theorem bounds (e : Term U.next G w) : Bounded (D.len (pack e).src) (D.len (pack e).tgt) (raw D e) := by
  induction e with
  | gen g => exact fun _ _ _ p => ⟨p.1,p.2.1⟩
  | mul p x y l r =>
    rcases direction p with rfl|rfl
    · obtain ⟨a,b⟩ := (join p x y).horizontal
      rw [D.add a,D.add b]
      rintro i j m (h|⟨k,n,rfl,rfl,h⟩)
      · obtain ⟨_,_⟩ := l h
        omega
      obtain ⟨_,_⟩ := r h
      omega
    obtain ⟨a,_,b⟩ := (join p x y).vertical
    rw [a,b]
    rintro _ _ _ ⟨_,_,_,h,k,_⟩
    exact ⟨(l h).1,(r k).2⟩

theorem across {a b c : U.Ends} (p : U.next.P 0 a b c)
    (x : Term U.next G a) (y : Term U.next G b) :
    raw D (.mul p x y) = side (D.len (pack x).src) (D.len (pack x).tgt) (raw D x) (raw D y) := rfl

theorem down {a b c : U.Ends} (p : U.next.P 1 a b c)
    (x : Term U.next G a) (y : Term U.next G b) :
    raw D (.mul p x y) = seq (raw D x) (raw D y) := rfl

theorem invariant {x y : Term U.next G w} (e : Eqn x y) : raw D x = raw D y := by
  induction e with
  | same => rfl
  | sym _ h => exact h.symm
  | seq _ _ h k => exact h.trans k
  | cong _ f _ h k => simp only [raw,pack_eq f,h,k]
  | assoc p _ _ _ x y z =>
    rcases direction p with rfl|rfl
    · obtain ⟨a,b⟩ := (join p x y).horizontal
      simp only [across,D.add a,D.add b]
      exact side_assoc
    exact seq_assoc
  | exchange ij p q r _ _ _ x y z w =>
    rcases direction p with rfl|rfl <;> rcases direction r with rfl|rfl
    · contradiction
    · contradiction
    · obtain ⟨a,b,c⟩ := (join p x y).vertical
      have f := bounds D y
      rw [← b] at f
      simp only [across,down,a,← b,c]
      exact grid (bounds D x) f
    · contradiction

def travel (x : Tile G) : Travel G := Quotient.lift (raw D) (fun _ _ h => invariant D h) x.val

theorem bound (x : Tile G) : Bounded (D.len x.src) (D.len x.tgt) (travel D x) := by
  rcases x with ⟨_,x⟩
  exact Quotient.inductionOn x (bounds D)

theorem single (g : G w) : travel D (Tile.symbol g) = unit D g := rfl

theorem horizontal (p : H x y z) :
    travel D z = side (D.len x.src) (D.len x.tgt) (travel D x) (travel D y) := by
  cases p with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

theorem vertical (p : Vt x y z) : travel D z = seq (travel D x) (travel D y) := by
  cases p with | join p x y => exact Quotient.inductionOn₂ x y fun _ _ => rfl

end Paths

end
end WeakUnits.Cells.Plane
