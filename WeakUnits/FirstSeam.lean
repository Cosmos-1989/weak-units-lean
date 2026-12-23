module
public import WeakUnits.SeamLift

@[expose] public section

/-! # The first refinement displaying a prescribed horizontal seam -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

variable {s : Label G X} {t : Label G Y} {u : Label G Z}

structure First (D : Widths U) (k : Nat) (s : Label G X) where
  shape : Profile 2
  large : shape.large
  label : Label G shape
  visible : Sees D k label
  enter : Ref s label
  extend : ∀ {Y : Profile 2} {u : Label G Y}, Sees D k u → ∀ f : Ref s u,
    ∃ g : Ref label u, enter.seq g = f
  unique : ∀ {Y : Profile 2} {u : Label G Y} {g h : Ref label u}, enter.seq g = enter.seq h → g = h

variable {D : Widths U} {k : Nat}

def reflected (D : Widths U) {i : Fin X.outer.len} (v : Label G (double X i)) :
    First D (position D v) (collapse v) where
  shape := double X i
  large := double_large _ _
  label := v
  visible := ⟨_,_,rfl⟩
  enter := expansion v
  extend := fun b f => lift D f b
  unique := fun h => lift_unique D h

def present (h : X.large) (q : Sees D k s) : First D k s where
  shape := X
  large := h
  label := s
  visible := q
  enter := Ref.one s
  extend _ f := ⟨f, Ref.ext ((theta 2).left f.map)⟩
  unique := by
    intro Y u g h e
    exact Ref.ext (((theta 2).left g.map).symm.trans ((congrArg Ref.map e).trans
      ((theta 2).left h.map)))

theorem visible_large (r : 0 < k) (v : k < D.len (product s).src)
    (e : Sees D k s) : X.large := by
  obtain ⟨l,w,c⟩ := e
  have lo : 0 < l := reflect D s (a := Nat.zero_le _) (b := w)
    (by rw [zero,c]; exact r)
  have hi : l < X.outer.len := reflect D s (a := w) (b := Nat.le_refl _)
    (by rw [c,last_coord]; exact v)
  exact fun g => Nat.not_le_of_gt (Nat.lt_of_le_of_lt lo hi) g.1

theorem first_seam (D : Widths U) {a b : Tile G} (p : H a b (product s)) :
    Nonempty (First D (D.len a.src) s) := by
  rcases locate D p with e|e
  · exact ⟨present (visible_large (D.pos _) (D.short_left p.horizontal.1) e) e⟩
  obtain ⟨i,y,rfl,eq⟩ := insert D e
  exact ⟨(show position D y = D.len a.src from eq) ▸ reflected D y⟩

end Panel

end
end WeakUnits.Cells.Plane
