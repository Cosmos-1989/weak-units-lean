module
public import WeakUnits.IndexedSpaces
public import WeakUnits.KanMappingSpaces

@[expose] public section

/-! # Coproducts of small diagrams and their simplicial mapping spaces -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

def sum (E : I → Space W) : Space W where
  obj x :=
    { obj := fun n => Σ i, ((E i).obj x).obj n
      act := fun u t => ⟨t.1,((E t.1).obj x).act u t.2⟩
      ident := fun t => congrArg (Sigma.mk t.1) (((E t.1).obj x).ident t.2)
      comp := fun u v t => congrArg (Sigma.mk t.1) (((E t.1).obj x).comp u v t.2) }
  act f h :=
    ⟨fun t => ⟨t.1,((E t.1).act f h).app t.2⟩,fun u t =>
      congrArg (Sigma.mk t.1) (((E t.1).act f h).natural u t.2)⟩
  ident t := congrArg (Sigma.mk t.1) ((E t.1).ident t.2)
  comp f g h l t := congrArg (Sigma.mk t.1) ((E t.1).comp f g h l t.2)

abbrev fullSum (Y : I → Pre C) := Entire.diagram (sum (fun i => Entire.whole (Y i)))

def inj (E : I → Space W) (i : I) : Mor (E i) (sum E) :=
  ⟨fun _ => ⟨fun t => ⟨i,t⟩,fun _ _ => rfl⟩,fun _ _ _ => rfl⟩

def arrowSum (p : ∀ i, Mor (E i) (F i)) : Mor (sum E) (sum F) where
  val x := ⟨fun t => ⟨t.1,((p t.1).val x).app t.2⟩,fun u t =>
    congrArg (Sigma.mk t.1) (((p t.1).val x).natural u t.2)⟩
  natural f h t := congrArg (Sigma.mk t.1) ((p t.1).natural f h t.2)

def maps (E : I → Space W) (P : Space W) :
    SimpIso ((sum E).maps P) (pi (fun i => (E i).maps P)) where
  to := ⟨fun r i => ((inj E i).into P).app r,fun _ _ => rfl⟩
  inv :=
    { app := fun r =>
        { val := fun x =>
            ⟨fun t => ((r t.1.1).val x).app (t.1.2,t.2),
              fun u t => ((r t.1.1).val x).natural u (t.1.2,t.2)⟩
          natural := fun f h t => (r t.1.1).natural f h (t.1.2,t.2) }
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def fullMaps (Y : I → Pre C) (T : Pre C) :
    SimpIso ((fullSum Y).maps T) (pi (fun i => (Y i).maps T)) where
  to := ⟨fun r i => (unrestricted (Y i) T).inv.app
    ((maps (fun j => Entire.whole (Y j)) (Entire.whole T)).to.app
      ((unrestricted _ _).to.app r) i),fun _ _ => rfl⟩
  inv := ⟨fun r => (unrestricted _ _).inv.app
    ((maps (fun j => Entire.whole (Y j)) (Entire.whole T)).inv.app
      (fun i => (unrestricted (Y i) T).to.app (r i))),fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl
end
end Assembly

end Positive
end WeakUnits.Theta
