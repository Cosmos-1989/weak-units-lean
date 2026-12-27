module
public import WeakUnits.TopPairPath
public import WeakUnits.NativeBinaryDisks

@[expose] public section

/-! # The top comparison graph is a strict layer -/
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
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open CellLevel
namespace TopPairs
variable (P : Span B F)
variable {P} (h : LowerPath at₄ P R) {w : (D a).three.Ends}
variable (K : ∀ a, SegalFibrant (system 4) (R.obj a))

include K in
theorem closed {i : Fin 4} {u v w : (D a).three.Ends} (p : (D a).three.next.P i u v w)
    (x : (all P a).X u) (y : (all P a).X v) (l : linked h x) (r : linked h y) :
    linked h ((all P a).op p x y) := by
  obtain ⟨t,f,g,q⟩ := FourNerve.binary (ambient P a) p x y
  let s : (nerve₄ (ambient P a)).obj (Binary.pos i) := t
  have left := (criterion h (Binary.real i) s (Binary.port i 0).val x f).mpr l
  have right := (criterion h (Binary.real i) s (Binary.port i 1).val y g).mpr r
  exact (criterion h (Binary.real i) s (Binary.product i) _ q).mp
    (Binary.binary_path (K a) (fun f k => runs h (Binary.real i) s f k) left right)

/-- The two coordinates of each composite are inherited from the strict
    sides. Both strict laws follow by forgetting the lifting property. -/
def layer (K : ∀ a, SegalFibrant (system 4) (R.obj a)) (a : J.Obj) :
    Layer (D a).three.next where
  X := Cell h a
  op p x y := ⟨_,closed h K p _ _ x.property y.property⟩
  laws := by
    constructor
    · intro _ _ _ _ _ _ _ p q r s x y z
      exact Subtype.ext ((all P a).laws.1 p q r s x.val y.val z.val)
    intro _ _ _ _ _ _ _ _ _ _ _ lt p q r s t u x y z v
    exact Subtype.ext ((all P a).laws.2 lt p q r s t u x.val y.val z.val v.val)

def project (j : Fin 2) (a : J.Obj) :
    Step ((P.leg j).val a).three.next (layer h K a) (B.obj j a).four :=
  ⟨fun _ => proj h j,fun _ _ _ => rfl⟩

def obj (a : J.Obj) : Four.{0} := {D a with four := layer h K a}

def leg (j : Fin 2) (a : J.Obj) : StrictMap (obj h K a) (B.obj j a) :=
  let f := (P.leg j).val a
  ⟨f.obj,f.one,f.two,f.three,project h K j a⟩

end TopPairs

end
end WeakUnits.Theta.Indexed
