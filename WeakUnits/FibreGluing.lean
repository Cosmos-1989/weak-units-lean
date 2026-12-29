module
public import WeakUnits.StrictFibreExtension

@[expose] public section

/-! # Gluing over a subobject by a map on the specified fibres -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}

structure Linking (D : Sub B) (u : Map D.toSimp C) (p : Map X C) (q : Map Y B) where
  send : Map (Fork.obj u p) Y
  over : ∀ {n} (z : Fork.Pair u p n), z.fst.val = q.app (send.app z)

namespace Linking
variable (g : Linking D u p q)

/-- A simplex in the extension consists of an ambient lift together
with compatible lifts on every operator landing in the subobject. -/
structure Piece (g : Linking D u p q) (n : Nat) where
  base : B.obj n
  outer : Y.obj n
  over : base = q.app outer
  inner : ∀ {m} (f : Arrow m n), D.has (B.act f base) → X.obj m
  natural : ∀ {k m} (f : Arrow k m) (j : Arrow m n) h l,
    inner (f.comp j) h = X.act f (inner j l)
  meet : ∀ {m} (f : Arrow m n) h, u.app ⟨B.act f base,h⟩ = p.app (inner f h)
  agree : ∀ {m} (f : Arrow m n) h, g.send.app ⟨_,_,meet f h⟩ = Y.act f outer

theorem Piece.ext {g : Linking D u p q} {s t : Piece g n} (h : s.base = t.base) (l : s.outer = t.outer)
    (e : ∀ {m} (f : Arrow m n) a b, s.inner f a = t.inner f b) : s = t := by
  cases s
  cases t
  cases h
  cases l
  have a := funext fun m => funext fun f => funext fun k => @e m f k k
  dsimp at a
  cases a
  rfl

def face (f : Arrow m n) (s : Piece g n) : Piece g m where
  base := B.act f s.base
  outer := Y.act f s.outer
  over := (congrArg (B.act f) s.over).trans (q.natural _ _).symm
  inner j h := s.inner (j.comp f) (B.comp j f s.base ▸ h)
  natural a j h k := s.natural a (j.comp f) _ _
  meet j h := by
    refine Eq.trans ?_ (s.meet (j.comp f) (B.comp j f s.base ▸ h))
    exact congrArg u.app (Subtype.ext (B.comp j f _))
  agree j h := by
    refine Eq.trans ?_ ((s.agree (j.comp f) (B.comp j f s.base ▸ h)).trans (Y.comp j f _).symm)
    exact congrArg g.send.app (Fork.Pair.ext (Subtype.ext (B.comp j f _)) rfl)

def space : Simp where
  obj := Piece g
  act := face g
  ident _ := Piece.ext (B.ident _) (Y.ident _) (fun _ _ _ => rfl)
  comp a b _ := Piece.ext (B.comp a b _) (Y.comp a b _) (fun _ _ _ => rfl)

def projection : Map g.space B := ⟨Piece.base,fun _ _ => rfl⟩
def outside : Map g.space Y := ⟨Piece.outer,fun _ _ => rfl⟩

end Linking
end
end WeakUnits.Pasting.Horn.Classifier
