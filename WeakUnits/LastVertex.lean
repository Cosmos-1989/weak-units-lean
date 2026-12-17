module
public import WeakUnits.SimplicialReplacement

@[expose] public section

/-! # The string and last-simplex coordinates of the diagonal replacement -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

namespace Diagram
variable (P : Diagram J)

def forget (n) : Fun (P.elements n) J where
  obj a := a.idx
  map f := f.val
  one _ := rfl
  mul _ _ := rfl

structure Packet (n : Nat) where
  path : String J n
  last : (P.obj (path.obj n (Nat.le_refl _))).obj n

def read (p : P.hocolim.obj n) : P.Packet n := ⟨p.post (P.forget n),(p.obj n (Nat.le_refl _)).val⟩

def build (t : P.Packet n) : P.hocolim.obj n where
  obj i h := ⟨t.path.obj i h,(P.res (t.path.hom _ _ h (Nat.le_refl _))).app t.last⟩
  hom i j a b := ⟨t.path.hom i j a b,(P.comp _ _ _).trans
    (congrArg (fun f => (P.res f).app t.last) (t.path.comp _ _ _ a b (Nat.le_refl _)))⟩
  unit _ _ := Subtype.ext (t.path.unit _ _)
  comp _ _ _ _ _ _ := Subtype.ext (t.path.comp _ _ _ _ _ _)

theorem read_build (t : P.Packet n) : P.read (P.build t) = t := by
  have h : (P.res (t.path.hom n n (Nat.le_refl _) (Nat.le_refl _))).app t.last = t.last := by
    rw [t.path.unit]
    exact P.unit _
  exact congrArg (Packet.mk t.path) h

theorem build_read (p : P.hocolim.obj n) : P.build (P.read p) = p := by
  have h (i hi) : (P.build (P.read p)).obj i hi = p.obj i hi :=
    congrArg (Point.mk (p.obj i hi).idx) (p.hom i n hi (Nat.le_refl _)).property
  exact String.ext h (fun _ _ _ _ => P.across (h _ _) (h _ _) _ _ HEq.rfl)

def pull (u : Arrow m n) (t : P.Packet n) : P.Packet m :=
  ⟨t.path.res u,(P.obj _).act u
    ((P.res (t.path.hom _ n (u.bound m (Nat.le_refl _)) (Nat.le_refl _))).app t.last)⟩

theorem res_read (u : Arrow m n) (t : P.Packet n) :
    P.read (P.hocolim.act u (P.build t)) = P.pull u t := rfl

end Diagram
end WeakUnits.Bar
