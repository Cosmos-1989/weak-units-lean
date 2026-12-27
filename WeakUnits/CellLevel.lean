module
public import WeakUnits.NaturalSeeds
public import WeakUnits.Functorial

@[expose] public section

/-! # An adjacent pair of pure nerves with the strict cells in its top dimension -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View
variable {A B D : Four.{0}}

namespace Bundle
variable {d : Nat} {X Y Z : Type}
    {S : Signature X d} {T : Signature Y d} {W : Signature Z d}
    {U : Layer S} {V : Layer T} {K : Layer W} {p : FaceMap S T} {r : FaceMap T W}

abbrev Total (U : Layer S) := Sigma U.X

abbrev move (f : Step p U V) (t : Total U) : Total V := ⟨_,f.val t.1 t.2⟩

theorem packed {q : FaceMap S T} {f : Step p U V} {g : Step q U V} (e : p = q)
    (h : ∀ t, move f t = move g t) : f.pack = g.pack := by
  subst q
  exact congrArg Step.pack (Step.ext fun a t => eq_of_heq (Sigma.mk.inj (h ⟨a,t⟩)).2)

theorem generate {q : FaceMap S T} {G : X → Type}
    {f : Step p (free S G) V} {g : Step q (free S G) V} (e : p = q)
    (h : ∀ a (t : G a), move f ⟨a,includeGen S t⟩ = move g ⟨a,includeGen S t⟩) :
    f.pack = g.pack := by
  subst q
  exact congrArg Step.pack (StrictSide.free_ext fun a t => eq_of_heq (Sigma.mk.inj (h a t)).2)

def extend {G : X → Type} (p : FaceMap S T)
    (v : ∀ a, G a → V.X (p.map a)) : Step p (free S G) V :=
  ⟨extension (p.pull V) v,(free_extension (p.pull V) v).1⟩

def void (p : FaceMap S T) (V : Layer T) : Step p (blank S) V :=
  ⟨fun _ t => (nomatch t),fun _ t => nomatch t⟩

theorem vacuous {q : FaceMap S T} {f : Step p (blank S) V} {g : Step q (blank S) V}
    (e : p = q) : f.pack = g.pack := packed e (fun t => nomatch t.2)

end Bundle

open Bundle (Total move)

structure CellLevel (n : Nat) where
  lo : View n
  hi : View (n+1)
  rim : Border lo hi
  wall : Four.{0} → Type
  sig : ∀ A, Signature (wall A) (n+1)
  layer : ∀ A, Layer (sig A)
  base : ∀ {A B}, StrictMap A B → FaceMap (sig A) (sig B)
  map : ∀ {A B} (f : StrictMap A B), Step (base f) (layer A) (layer B)
  unit : ∀ A, base (StrictMap.ident A) = FaceMap.ident _
  compose : ∀ {A B D} (f : StrictMap A B) (g : StrictMap B D),
    base (f.seq g) = (base f).seq (base g)
  id_cell : ∀ {A} (t), move (map (StrictMap.ident A)) t = t
  seq_cell : ∀ {A B D} (f : StrictMap A B) (g : StrictMap B D) (t),
    move (map (f.seq g)) t = move (map g) (move (map f) t)
  side : ∀ {A}, wall A → Bool → (lo.nerve A).obj (peak n)
  disk : ∀ {A}, Total (layer A) → (hi.nerve A).obj (peak (n+1))
  face : ∀ {A} (t : Total (layer A)) (i),
    (hi.nerve A).res (rim.sides.face i) (disk t) = (rim.coord A).inc (side t.1 i)
  onSide : ∀ {A B} (f : StrictMap A B) (w) (i),
    (lo.map f).app (side w i) = side ((base f).map w) i
  onDisk : ∀ {A B} (f : StrictMap A B) (t),
    (hi.map f).app (disk t) = disk (move (map f) t)

end
end WeakUnits.Theta.Indexed
