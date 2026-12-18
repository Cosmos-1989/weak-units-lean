module
public import WeakUnits.ResolutionCells

@[expose] public section

/-! # Interpreting resolution cells in the comma category of elements -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Resolution
open Ran
variable {z : C.Obj}

abbrev under (C : Cat) (x : C.Obj) := Forms.comma (Wide.all C) x
abbrev elements (X : Pre C) (x : C.Obj) := Forms.diagram (whole X) x

def forget (C : Cat) (x : C.Obj) : Ordinary.Fun (under C x) (Rect.params (Wide.all C)) where
  obj a := a.1
  map g := ⟨g.val,trivial⟩
  one _ := rfl
  mul _ _ := rfl

def stretch (p : SpineC C n) (f : C.hom x p.first) : Bar.String (under C x) n where
  obj i h := ⟨p.obj i h,C.mul f (p.hom 0 i (Nat.zero_le _) h).val⟩
  hom i j b c := ⟨(p.hom i j b c).val,trivial,(C.assoc _ _ _).trans
    (congrArg (C.mul f) (congrArg Subtype.val (p.comp 0 i j (Nat.zero_le _) b c)))⟩
  unit i h := Forms.Over.ext (congrArg Subtype.val (p.unit i h))
  comp i j k a b c := Forms.Over.ext (congrArg Subtype.val (p.comp i j k a b c))

theorem recover_path (q : Bar.String (under C x) n) :
    stretch (q.post (forget C x)) q.first.2 = q := by
  have e (i h) : (stretch (q.post (forget C x)) q.first.2).obj i h = q.obj i h :=
    congrArg (fun g : C.hom x (q.obj i h).1 => Sigma.mk (q.obj i h).1 g)
      (q.hom 0 i (Nat.zero_le _) h).triangle
  have z {a b c d : (under C x).Obj} (h : a = c) (k : b = d)
      (f : (under C x).Hom a b) (g : (under C x).Hom c d) (u : HEq f.val g.val) : HEq f g := by
    subst c d
    exact heq_of_eq (Forms.Over.ext (eq_of_heq u))
  exact Bar.String.ext e (fun _ _ _ _ => z (e _ _) (e _ _) _ _ HEq.rfl)

def packet (a : Cell X x n) : (elements X x).Packet n :=
  ⟨stretch a.path a.leg,a.simplex⟩

def unpack (b : (elements X x).Packet n) : Cell X x n :=
  ⟨b.path.post (forget C x),b.path.first.2,b.last⟩

theorem left (a : Cell X x n) : unpack (packet a) = a :=
  Cell.eq ((congrArg (C.mul a.leg) (congrArg Subtype.val a.path.front_id)).trans
    (C.right _)) rfl

theorem right (b : (elements X x).Packet n) : packet (unpack b) = b := by
  cases b with
  | mk p s =>
    have e (u v : Bar.String (under C x) n) (h : u = v)
        (a : (X.obj u.last.1).obj n) (b : (X.obj v.last.1).obj n) (k : HEq a b) :
        (⟨u,a⟩ : (elements X x).Packet n) = ⟨v,b⟩ := by
      subst v; cases eq_of_heq k; rfl
    exact e _ _ (recover_path p) _ _ HEq.rfl

theorem unpack_move (u : Arrow m n) (a : (elements X x).Packet n) :
    unpack ((elements X x).pull u a) = (unpack a).pull u :=
  Cell.eq (a.path.front u).triangle.symm ((X.act _).natural u a.last).symm

def read (X : Pre C) (x : C.Obj) : Map (elements X x).hocolim ((resolve X).obj x) where
  app p := unpack ((elements X x).read p)
  natural := by
    intro m n u p
    have h := unpack_move u ((elements X x).read p)
    rw [← (elements X x).res_read,(elements X x).build_read] at h
    exact h

def cells (X : Pre C) (x : C.Obj) : Pasting.SimpIso (elements X x).hocolim ((resolve X).obj x) where
  to := read X x
  inv := ⟨fun a => (elements X x).build (packet a),by
    intro m n u a
    change Cell X x n at a
    have e := unpack_move u (packet a)
    rw [left a] at e
    replace e := congrArg packet e
    rw [right] at e
    change (elements X x).build (packet (a.pull u)) = _
    rw [← e,← (elements X x).res_read,(elements X x).build_read]⟩
  left p := by
    change (elements X x).build (packet (unpack ((elements X x).read p))) = _
    rw [right,(elements X x).build_read]
  right := by
    intro n a
    change Cell X x n at a
    change unpack ((elements X x).read ((elements X x).build (packet a))) = _
    rw [(elements X x).read_build,left]

end Resolution

end
end Entire
end Positive
end WeakUnits.Theta
