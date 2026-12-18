module
public import WeakUnits.OrdinalProduct
public import WeakUnits.EnrichedFibrancy

@[expose] public section

/-! # Free rectangular rows and the vertical lifting test -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Row
open Rect
open Bar (Bifunctor)
open Pasting (SimpIso)
variable {A B G H : Space (inj W)} {Y T : Space (inj V)}

namespace Free
open Pasting (discrete)
variable {i j : Nat}

def copy (I : Type) (f : Map K L) : Map (times (discrete I) K) (times (discrete I) L) :=
  ⟨fun t => (t.1,f.app t.2),fun u t => Prod.ext rfl (f.natural u t.2)⟩

theorem range (I : Type) (f : Map K L) (i : I) (s : L.obj n) :
    (copy I f).range.has (m := n) (i,s) ↔ f.range.has s := by
  constructor
  · rintro ⟨⟨_,x⟩,e⟩
    exact ⟨x,congrArg Prod.snd e⟩
  rintro ⟨x,rfl⟩
  exact ⟨(i,x),rfl⟩

open Vertical in
theorem vertical (I : Type) {f : Map K L} (h : VerticalTest f) : VerticalTest (copy I f) := by
  intro R Z U kan p
  have enter (i : I) {n} (t : (product L.asSpace Z).obj n)
      (v : (box f.range.asPart U).holds t) :
      (box (copy I f).range.asPart U).holds ((i,t.1),t.2) :=
    v.imp_left (range I f i _).mpr
  let old (i : I) : Partial (box f.range.asPart U) R :=
    ⟨fun t v => p.val _ (enter i t v),fun b t v => p.nat b _ (enter i t v)⟩
  have r (i) := h kan (old i)
  exact ⟨fun t => (r t.1.1).choose (t.1.2,t.2),
    fun u t => (r t.1.1).choose_spec.1 u (t.1.2,t.2),
    fun t w => (r t.1.1).choose_spec.2 (t.1.2,t.2) (w.imp_left (range I f t.1.1 _).mp)⟩

def obj (i : Nat) (P : Space W) : Space (inj W) where
  obj x := times (discrete (ord.Hom x.1 i)) (P.obj x.2)
  act f h :=
    ⟨fun t => (ord.mul ⟨f.1,h.1⟩ t.1,(P.act f.2 h.2).app t.2),
      fun u t => Prod.ext rfl ((P.act _ h.2).natural u t.2)⟩
  ident t := Prod.ext rfl (P.ident t.2)
  comp f g h l t := Prod.ext rfl (P.comp f.2 g.2 h.2 l.2 t.2)

def map (i : Nat) (f : Mor P Q) : Mor (obj i P) (obj i Q) where
  val x := copy (ord.Hom x.1 i) (f.val x.2)
  natural g k t := Prod.ext rfl (f.natural g.2 k.2 t.2)

theorem mono (i : Nat) {f : Mor P Q} (u : f.Monic) : (map i f).Monic :=
  by
    intro x n s t e
    have l := congrArg (fun v : ((obj i Q).obj x).obj n => v.1) e
    have r := congrArg (fun v : ((obj i Q).obj x).obj n => v.2) e
    exact Prod.ext l (u x.2 n r)

end Free

end Row
end Positive
end WeakUnits.Theta
