module
public import WeakUnits.ChangeCoordinate
public import WeakUnits.IndexedSpaces

@[expose] public section

/-! # Splitting a finite product into a shorter product and one factor -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Coordinates
open Arc (fibre)

def onBase (f : Map X Y) (A : Simp) : Map (times X A) (times Y A) :=
  ⟨fun t => (f.app t.1,t.2),fun u t => Prod.ext (f.natural u t.1) rfl⟩

theorem homotopy_base {f g : Map X Y} (h : Homotopic f g) (A : Simp) :
    Homotopic (onBase f A) (onBase g A) := by
  induction h with
  | step e => exact .step ⟨fun t u => (e.run t.1 u,t.2),fun u t v => Prod.ext (e.natural u t.1 v) rfl,
      fun t => Prod.ext (e.start t.1) rfl,fun t => Prod.ext (e.finish t.1) rfl⟩
  | symm _ e => exact .symm e
  | trans _ _ e k => exact .trans e k

theorem onBase_equiv {f : Map X Y} (h : HEquiv f) (A : Simp) : HEquiv (onBase f A) :=
  let ⟨g,s,t⟩ := h
  ⟨onBase g A,homotopy_base s A,homotopy_base t A⟩

abbrev list (X : Simp) (m : Nat) := Families.pi (fun _ : Fin m => X)

def first (X : Simp) (n : Nat) : SimpIso (list X (n+1)) (times (list X n) X) where
  to := ⟨fun t => (fun i => t i.succ,t 0),fun _ _ => rfl⟩
  inv :=
    { app t i := Fin.cases t.2 t.1 i
      natural _ _ := funext fun i => Fin.cases rfl (fun _ => rfl) i }
  left _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right _ := rfl

def last (X : Simp) (n : Nat) : SimpIso (list X (n+1)) (times (list X n) X) where
  to := ⟨fun t => (fun i => t i.castSucc,t (Fin.last n)),fun _ _ => rfl⟩
  inv :=
    { app {m} t i := Fin.lastCases (motive := fun _ => X.obj m) t.2 t.1 i
      natural u t := by
        funext i
        change Fin.lastCases (motive := fun _ => X.obj _) _ _ i = X.act u (Fin.lastCases (motive := fun _ => X.obj _) _ _ i)
        induction i using Fin.lastCases <;> simp [times,list,Families.pi] }
  left _ := by funext i; induction i using Fin.lastCases <;> simp
  right t := by apply Prod.ext <;> simp [list,Families.pi]

end Coordinates
end WeakUnits.Pasting
