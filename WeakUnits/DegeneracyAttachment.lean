module
public import WeakUnits.FirstVertex

@[expose] public section

/-! # Attaching all split horizontal degeneracies of one fixed degree -/
namespace WeakUnits.Theta
open Site

open Pasting
namespace Bisimplex
variable {a b c k l m n : Nat}

variable {X Y Z : Pre delta}

namespace Constant
open Skeleta (sk Onto)
open Track (line mono frame along cylinder)
open Cylinder (const)
noncomputable section

abbrev Surjections (a b : Nat) := {u : Arrow a b // Onto u}

def glue (X : Pre delta) (m k : Nat) :
    Pasting.Attachment (line (low X m k)) (line (low X m (k+1)))
      (line (low X k k)) (line (Pasting.full (X.obj k))) (Surjections m k) where
  maps u := ⟨fun t => ((X.act u.val).app t.1,t.2),
    fun f t => Prod.ext ((X.act u.val).natural f t.1) rfl⟩
  old := fun {n} t h => Skeleta.le (X := row X n) t.1 h
  land u y _ := stable u.val (Skeleta.all (X := row X _) y.1)
  boundary u y _ := reflect u.property y.1
  cover := by
    rintro n ⟨x,t⟩ h e
    obtain ⟨y,u,_,w,a⟩ := Skeleta.generate (X := row X n) h e
    exact ⟨⟨u,w⟩,(y,t),trivial,Prod.ext a rfl⟩
  separate := by
    rintro n u v ⟨x,t⟩ ⟨y,s⟩ _ _ h _ e
    have z : ¬ (sk (row X n) k).has ((row X n).act u.val x) :=
      fun g => h ((reflect (X := X) u.property x).mp g)
    obtain ⟨r,a⟩ := Skeleta.unique z (show (row X n).act u.val x = (row X n).act v.val y from
      congrArg Prod.fst e)
    exact ⟨Subtype.ext a,Prod.ext r (congrArg (fun q : (Track.slab (X.obj m)).obj n => q.2) e)⟩

end
end Constant

end Bisimplex
end WeakUnits.Theta
