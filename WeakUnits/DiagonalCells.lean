module
public import WeakUnits.DoubleDiagram

@[expose] public section

/-! # Attaching a row of a bisimplicial presheaf along its latching object -/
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

open Pasting.Skeleta (sk boundary attachBoundary)

namespace Double
variable (B : Double C)

abbrev cells (k) := (B.layer k).tensor (simplex k)
abbrev rim (k) := Frame.object (B.latch k) (boundary k).incl
abbrev add (k) := Frame.incl (B.latch k) (boundary k).incl

def enter (k) : Transform (B.cells k) (B.part (k+1)) where
  val x :=
    { app := fun {n} t => ⟨(B.row x n).act t.2 t.1,⟨k,Nat.lt_succ_self _,t.2,t.1,rfl⟩⟩
      natural := fun u t => Subtype.ext (((B.vert u).natural (u.comp t.2) t.1).symm.trans
        (congrArg (B.vert u).app ((B.row x _).comp u t.2 t.1).symm)) }
  natural f t := Subtype.ext ((B.hor f).natural t.2 t.1).symm

theorem test {k} (t : ((B.cells k).obj x).obj n) :
    ((Frame.shape (B.latch k) (boundary k).incl).obj x).has t ↔
      (sk (B.row x n) k).has ((B.row x n).act t.2 t.1) := by
  constructor
  · rintro (⟨s,h⟩|⟨s,h⟩)
    · exact (sk _ _).stable _ (show (sk (B.row x n) k).has t.1 from
        (congrArg (sk (B.row x n) k).has h).mp s.property)
    exact Pasting.Skeleta.drop ((congrArg (boundary k).has h).mp s.property) _
  intro h
  by_cases v : (sk (B.row x n) k).has t.1
  · exact .inl ⟨⟨t.1,v⟩,rfl⟩
  exact .inr ⟨⟨_,(Pasting.Skeleta.old_iff v t.2).mp h⟩,rfl⟩

def back (k) : Transform (B.rim k) (B.part k) where
  val x :=
    { app := fun t => ⟨_,(B.test (x := x) t.val).mp t.property⟩
      natural := fun u t => by
        have z := congrArg Subtype.val (((B.enter k).val x).natural u t.val)
        exact Subtype.ext z }
  natural f t := by
    have z := congrArg Subtype.val ((B.enter k).natural f t.val)
    exact Subtype.ext z

theorem attach (k) : Attachment (B.add k) (B.back k) (B.enter k) (B.step k) := by
  refine ⟨rfl,fun _ _ _ _ h => by have z := congrArg Subtype.val h; exact Subtype.ext z,?_,?_,?_⟩
  · intro x n t
    by_cases h : (sk (B.row x n) k).has t.val
    · exact .inl ⟨⟨t.val,h⟩,rfl⟩
    obtain ⟨a,u,_,_,e⟩ := Pasting.Skeleta.generate (X := B.row x n) t.property h
    exact .inr ⟨(a,u),Subtype.ext e⟩
  · intro x n y z h
    have e := congrArg Subtype.val h
    exact ⟨⟨y,(B.test (x := x) y).mpr ((congrArg (sk (B.row x n) k).has e).mpr z.property)⟩,rfl⟩
  intro x n y v e l
  have w : ¬ (sk (B.row x n) k).has ((B.row x n).act y.2 y.1) :=
    fun h => l ⟨⟨_,h⟩,rfl⟩
  obtain ⟨r,s⟩ := Pasting.Skeleta.unique w (show (B.row x n).act y.2 y.1 =
    (B.row x n).act v.2 v.1 from congrArg Subtype.val e)
  exact Prod.ext r s

theorem next (k) (h : InjectiveFibrant T) (l : TrivialFibration ((B.latch k).into T)) :
    TrivialFibration ((B.step k).into T) :=
  (B.attach k).pushout.enriched (Frame.enriched (B.latch k) (boundary k).incl (B.latching k).monic
    (fun _ _ _ u => Subtype.ext u) h l)

end Double

end
end Entire
end Positive
end WeakUnits.Theta
