module
public import WeakUnits.SmallVerticalKan
public import WeakUnits.LayeredExtension
public import WeakUnits.PushoutReplacement

@[expose] public section

/-! # Change of indexing between small simplicial spaces and presheaves on Θ₁ -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer Coordinates
open Pasting (Arrow Simp Map HEquiv KanObject TrivialFibration PartialMap Sub Below)
open Enriched (asSpace)
open Classical
noncomputable section

namespace Line
open Theta (theta Pre Transform horizontal includeArrow InjectiveFibrant)
variable {m n k l : Nat} {L K M : Simp} {A B X Y : Space.{0} 1}
  {R S T : Pre (theta 1)}

abbrev line (m : Nat) := horizontal (theta 0) m
abbrev move (d : Delta m n) := includeArrow (theta 0) (ordinal d)
abbrev pair (d : Delta m n) : Op (n := 1) (m,()) (n,()) := (d,())

def present (A : Space.{0} 1) : Pre (theta 1) where
  obj x := axis A (x.len,())
  act f := hor A (pair (Coordinates.simplex f.outer))
  ident _ := A.ident _
  comp _ _ _ := A.comp _ _ _ _ _

def indexed (i : Hom A B) : Transform (present A) (present B) :=
  ⟨fun x => onAxis i (x.len,()),fun _ t => i.nat _ _ t⟩

def read (S : Pre (theta 1)) : Space.{0} 1 where
  pt p k := (S.obj (line p.1)).obj k
  res d s x := (S.obj _).act (ordinal s) ((S.act (move d.1)).app x)
  ident x := by
    change (S.obj _).act _ ((S.act ((theta 1).unit _)).app x) = x
    erw [S.ident]
    exact (S.obj _).ident _
  comp b c s t x := by
    erw [(S.act _).natural,S.comp,(S.obj _).comp]
    rfl

def readMap (f : Transform S T) : Hom (read S) (read T) :=
  ⟨fun x => (f.val _).app x,fun b s x => ((f.val _).natural (ordinal s) _).trans
    (congrArg ((T.obj _).act _) (f.natural (move b.1) x))⟩

theorem res (X : Space.{0} 1) {p q : Shape 1} (b : Op p q) (s : Delta k l) (x : X.pt q l) :
    (read (present X)).res b s x = X.res b s x :=
  X.comp (Op.ident p) b s (Delta.ident l) x

def decode (u : Hom A (read S)) : Transform (present A) S where
  val x := ⟨fun y => u.app (p := (x.len,())) y,fun d t => by
    refine (u.nat (Op.ident _) (Coordinates.simplex d) t).trans ?_
    exact congrArg ((S.obj x).act d) (S.ident _)⟩
  natural {x y _} b t := (u.nat (pair (Coordinates.simplex b.outer)) (Delta.ident _) t).trans
    ((S.obj x).ident _)

def encode (f : Transform (present A) S) : Hom A (read S) where
  app {p _} x := (f.val (line p.1)).app x
  nat b s x := (congrArg (f.val _).app (res A b s x).symm).trans
    (((f.val _).natural (ordinal s) _).trans
      (congrArg ((S.obj _).act _) (f.natural (move b.1) x)))

theorem to_from (u : Hom A (read S)) : encode (decode u) = u := rfl
theorem from_to (f : Transform (present A) S) : decode (encode f) = f := rfl

end Line

end
end WeakUnits.Rezk.Kan.Basis
