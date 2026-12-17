module
public import WeakUnits.NaturalProducts
public import WeakUnits.Resolution

@[expose] public section

/-! # Nerves in each fixed fibre, with all products inherited from lower dimensions -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

/-- A strict inner nerve over each boundary. The outer multiplications
act on every diagram and commute with every restriction. -/
structure Family (S : Signature B d) (n : Nat) where
  nerve : B → SetPre (theta n)
  strict : ∀ a, StrictSegal (Support.thetaSystem n) (nerve a)
  act : ∀ {x}, Ops (fun a => (nerve a).obj x) S.P
  laws : ∀ x, Strict (P := S.P) (Y := fun a => (nerve a).obj x) (act (x := x))
  natural : ∀ {x y} (f : (theta n).hom x y) {i a b c} (p : S.P i a b c) t u,
    (nerve c).res f (act p t u) = act p ((nerve a).res f t) ((nerve b).res f u)

namespace Family

noncomputable def start (K : SetPre (theta n)) (h : StrictSegal (Support.thetaSystem n) K) :
    Family initial n where
  nerve _ := K
  strict _ := h
  act p := False.elim p
  laws _ := ⟨fun p => False.elim p,fun _ p => False.elim p⟩
  natural _ := fun p => False.elim p

variable (F : Family S n)

def level (x : (theta n).Obj) : Layer S where
  X a := (F.nerve a).obj x
  op := F.act
  laws := F.laws x

noncomputable abbrev vertices := F.level (theta n).pt

variable (F : Family S (n+1))

theorem spine_at (a) : Spine (C := theta n) (F.nerve a) :=
  spine (S := Support.thetaSystem n) (F.strict a)

noncomputable def action (p : S.P i a b c) :
    Binary (C := theta n) (F.nerve a) (F.nerve b) (F.nerve c) :=
  ⟨F.act p,fun f _ _ => F.natural f p _ _⟩

noncomputable def higher (u : F.vertices.Ends) : SetPre (theta n) :=
  between (C := theta n) (F.nerve u.wall) u.src u.tgt

theorem higher_strict (u) : StrictSegal (Support.thetaSystem n) (F.higher u) :=
  strict_between (F.strict u.wall) (theta_constant n) _ _

end Family
end WeakUnits.Cells
