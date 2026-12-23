module
public import WeakUnits.PositiveWidths

@[expose] public section

/-! # A recursive description of the possible global seams of a planar expression -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S} {i j : Fin 4}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

variable {x y z t r s u v a b c f g l m : Piece V}

abbrev Cuts (V : Layer U.next) := Piece V → Piece V → Prop

namespace Cuts
variable {P Q R T : Cuts V}

/-- A split can occur within the left subword, at the visible seam,
    or within the right subword. -/
inductive Across (x y : Piece V) (P Q : Cuts V) : Cuts V
  | middle : Across x y P Q x y
  | left {a b c : Piece V} : P a b → H b y c → Across x y P Q a c
  | right {a b c : Piece V} : Q b c → H x b a → Across x y P Q a c

/-- A vertical composite inherits precisely the seams with matching
    intermediate paths. Both projected composites have to exist. -/
inductive Stack (P Q : Cuts V) : Cuts V
  | bind {a b c f g l : Piece V} : P a b → Q c f → Vt a c g → Vt b f l → Stack P Q g l

def Sound (P : Cuts V) (x : Piece V) := ∀ ⦃a b⦄, P a b → H a b x

theorem sound_across (p : H x y z) (u : Sound P x) (v : Sound Q y) :
    Sound (Across x y P Q) z := by
  intro a b e
  cases e with
  | middle => exact p
  | left i j => exact (u i).assoc p j
  | right i j => exact j.unassoc (v i) p

theorem sound_stack (p : Vt x y z) (u : Sound P x) (v : Sound Q y) :
    Sound (Stack P Q) z := by
  intro a b e
  cases e with
  | bind i j e f => exact e.exchange (by decide) f (u i) (v j) p

theorem across_forward (l : H x y r) (m : H y z s) :
    Across r z (Across x y P Q) R a b → Across x s P (Across y z Q R) a b := by
  intro w
  cases w with
  | middle => exact .right .middle l
  | left e f =>
    cases e with
    | middle => cases m.unique f; exact .middle
    | left p u => exact .left p (u.assoc f m)
    | right q v => exact .right (.left q f) v
  | right e f =>
    obtain ⟨_,p,q⟩ := h_assoc l f
    exact .right (.right e p) q

theorem across_assoc (l : H x y r) (m : H y z s) :
    Across r z (Across x y P Q) R = Across x s P (Across y z Q R) := by
  funext a b
  apply propext
  refine ⟨across_forward l m,?_⟩
  intro w
  cases w with
  | middle => exact .left .middle m
  | right e f =>
    cases e with
    | middle => cases l.unique f; exact .middle
    | left q u => exact .left (.right q f) u
    | right p v => exact .right p (l.unassoc v f)
  | left e f =>
    obtain ⟨_,p,q⟩ := h_reverse m f
    exact .left (.left e p) q

theorem stack_assoc : Stack (Stack P Q) R = Stack P (Stack Q R) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨⟨p,q,i,j⟩,r,s,t⟩
    obtain ⟨_,k,l⟩ := v_assoc i s
    obtain ⟨_,u,v⟩ := v_assoc j t
    exact .bind p (.bind q r k u) l v
  · rintro ⟨p,⟨q,r,i,j⟩,s,t⟩
    obtain ⟨_,k,l⟩ := v_reverse i s
    obtain ⟨_,u,v⟩ := v_reverse j t
    exact .bind (.bind p q k u) r l v

end Cuts

end
end WeakUnits.Cells.Plane
