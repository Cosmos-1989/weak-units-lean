module
public import WeakUnits.TimeAdjunction

@[expose] public section

/-! # Horizontal partial maps are labels of the corresponding union of time sections -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)}

def strip (G : SetPre (wreath C)) (U : Pasting.Sub (simplex m)) : Part (times G m) where
  has x := U.has x.2
  stable f _ h := U.stable f.outer h

def decode (p : Pasting.PartialMap U (row (obj G T) n)) :
    Label (strip G U) (T.level n) where
  val t h := (p.val t.2 h).val (t.1,Arrow.ident _) trivial
  natural f t h :=
    (Label.at_eq (p.natural f.outer t.2 h) (G.res f t.1,Arrow.ident _) trivial).trans
      ((p.val t.2 h).natural f (t.1,Arrow.ident _) trivial)

def encode (p : Label (strip G U) (T.level n)) :
    Pasting.PartialMap U (row (obj G T) n) where
  val t h := {
    val := fun x _ => p.val (x.1,x.2.comp t) (U.stable x.2 h)
    natural := fun f x _ => p.natural f (x.1,x.2.comp t) (U.stable x.2 h) }
  natural _ _ _ := rfl

theorem encode_decode (p : Pasting.PartialMap U (row (obj G T) n)) :
    encode (decode p) = p :=
  Pasting.PartialMap.ext fun t h => Label.ext fun x _ =>
    Label.at_eq (p.natural x.2 t h) (x.1,Arrow.ident _) trivial

theorem fill_row (u : Pasting.Below U (Pasting.full _))
    (e : Exact T (strip G U) (full _)) (n)
    (p : Pasting.PartialMap U (row (obj G T) n)) :
    ∃ z : Pasting.PartialMap (Pasting.full (simplex m)) (row (obj G T) n), z.restr u = p := by
  have a : TrivialFibration (select T e.choose) := e.select_trivial
  obtain ⟨s⟩ := a.contracts
  let q := s.sectionMap.app (decode p)
  have r : q.restr e.choose = decode p := s.right _
  exact ⟨encode (U := Pasting.full _) q,(congrArg encode r).trans (encode_decode p)⟩

theorem inner_fills (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) (n)
    (l : 0 < i) (h : i < m)
    (p : Pasting.PartialMap (Pasting.Horn.horn m i) (row (obj (yo (C := wreath C) S) T) n)) :
    ∃ z : Pasting.PartialMap (Pasting.full (simplex m)) (row (obj (yo (C := wreath C) S) T) n),
      z.restr (Pasting.Horn.includeHorn m i) = p :=
  fill_row _ (inner_horn k S l h) _ p

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
