module
public import WeakUnits.TypedRootMoves

@[expose] public section

/-! # A component of the graph of roots detects a free composite -/
namespace WeakUnits.Cells.Native.RootGraph
open Obstruction
variable {B : Type} {d : Nat} {S : Signature B d} {A : Layer S} {G : B → Type}

theorem detects (v w : Cut (free S G)) :
    v.total = w.total ↔ Nonempty (Route Move v w) := by
  refine ⟨fun e => ?_,fun ⟨r⟩ => unchanged r⟩
  let holds (x : Sigma (free S G).X) : Prop := (seen v).descend x.1 x.2
  have test (t : Cut (free S G)) : holds t.total ↔ Nonempty (Route Move v t) :=
    (seen v).descend_op t.side t.left t.right
  exact (test w).mp (e ▸ (test v).mpr ⟨.start⟩ : holds w.total)

theorem admits {a} (x : (free S G).X a) :
    (¬ ∃ g : G a, includeGen S g = x) ↔
      ∃ v : Cut (free S G), v.total = ⟨a,x⟩ := by
  rw [← Arity.one]
  let r := Arity.freeArity S G
  constructor
  · intro h
    have pos := r.pos x
    change r.count x ≠ 1 at h
    obtain ⟨i,b,c,p,y,z,e⟩ := Arity.split x (by change 1 < r.count x; omega)
    exact ⟨root p y z,congrArg (Sigma.mk a) e⟩
  rintro ⟨v,t⟩
  have eq := congrArg (fun y : Sigma (free S G).X => r.count y.2) t
  change r.count ((free S G).op v.side v.left v.right) = r.count x at eq
  rw [r.sum] at eq
  have l := r.pos v.left
  have m := r.pos v.right
  change r.count x ≠ 1
  omega

end WeakUnits.Cells.Native.RootGraph
