module
public import WeakUnits.PlainFlanks

@[expose] public section

/-! # Extending the outside of a distinguished band by one horizontal factor -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


namespace Triple
variable {G K : U.Ends → Type} {D : Widths U}
    {x y z u v w a b c d e g : Tile G} {l r t L R P : Flank G} {i j n m : Nat}

variable {A B C F J N T : Triple G}

inductive MoreLeft : Tile G → Flank G → Flank G → Prop where
  | one (a : Tile G) : MoreLeft a none (some a)
  | add {a b c : Tile G} : H a b c → MoreLeft a (some b) (some c)

inductive MoreRight : Flank G → Tile G → Flank G → Prop where
  | one (a : Tile G) : MoreRight none a (some a)
  | add {a b c : Tile G} : H a b c → MoreRight (some a) b (some c)

structure AddLeft (a : Tile G) (A B : Triple G) : Prop where
  side : MoreLeft a A.left B.left
  mid : B.mid = A.mid
  kept : B.right = A.right

structure AddRight (A : Triple G) (a : Tile G) (B : Triple G) : Prop where
  kept : B.left = A.left
  mid : B.mid = A.mid
  side : MoreRight A.right a B.right

theorem MoreLeft.unique (p : MoreLeft a l r) (q : MoreLeft a l t) : r = t := by
  cases p with
  | one => cases q; rfl
  | add p => cases q with | add q => exact congrArg some (p.unique q)

theorem MoreRight.unique (p : MoreRight l a r) (q : MoreRight l a t) : r = t := by
  cases p with
  | one => cases q; rfl
  | add p => cases q with | add q => exact congrArg some (p.unique q)

theorem AddLeft.unique (p : AddLeft a A B) (q : AddLeft a A C) : B = C :=
  ext (p.side.unique q.side) (p.mid.trans q.mid.symm) (p.kept.trans q.kept.symm)

theorem AddRight.unique (p : AddRight A a B) (q : AddRight A a C) : B = C :=
  ext (p.kept.trans q.kept.symm) (p.mid.trans q.mid.symm) (p.side.unique q.side)

theorem MoreLeft.assoc (h : H a b c) (p : MoreLeft b l r) (q : MoreLeft a r t) :
    MoreLeft c l t := by
  cases p with
  | one =>
    cases q with
    | add q => cases h.unique q; exact .one _
  | add p => cases q with | add q => exact .add (h.unassoc p q)

theorem MoreRight.assoc (h : H a b c) (p : MoreRight l a r) (q : MoreRight r b t) :
    MoreRight l c t := by
  cases p with
  | one =>
    cases q with
    | add q => cases h.unique q; exact .one _
  | add p => cases q with | add q => exact .add (p.assoc q h)

theorem AddLeft.assoc (h : H a b c) (p : AddLeft b A B) (q : AddLeft a B C) :
    AddLeft c A C :=
  ⟨p.side.assoc h q.side,q.mid.trans p.mid,q.kept.trans p.kept⟩

theorem AddRight.assoc (h : H a b c) (p : AddRight A a B) (q : AddRight B b C) :
    AddRight A c C :=
  ⟨q.kept.trans p.kept,q.mid.trans p.mid,p.side.assoc h q.side⟩

theorem commute (p : AddLeft a A B) (q : AddRight B b C)
    (u : AddRight A b F) (v : AddLeft a F J) : C = J := by
  apply ext
  · have e := v.side
    rw [u.kept] at e
    exact q.kept.trans (p.side.unique e)
  · exact (q.mid.trans p.mid).trans (v.mid.trans u.mid).symm
  have e := q.side
  rw [p.kept] at e
  exact (e.unique u.side).trans v.kept.symm

theorem MoreLeft.in_size (D : Widths U) (p : MoreLeft a l r) :
    width D (inputs r) = D.len a.src + width D (inputs l) := by
  cases p with
  | one => rfl
  | add p => exact D.add p.horizontal.1

theorem MoreLeft.out_size (D : Widths U) (p : MoreLeft a l r) :
    width D (outputs r) = D.len a.tgt + width D (outputs l) := by
  cases p with
  | one => rfl
  | add p => exact D.add p.horizontal.2

end Triple

end
end WeakUnits.Cells.Plane
