module
public import WeakUnits.TypedWords

@[expose] public section

/-! # A based panel is a diagram in the category of composable legal words -/
namespace WeakUnits.Interval.Enriched
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath
variable {C : Cat} {A B D : Enriched C} {x y z : C.Obj} {X Y : Shape C} {m n : Nat}
open Rewriting
namespace Boundary
variable {E : Type} {G : Incidence E} (L : Boundary A G)

noncomputable def read (p : L.typed.Panel X) : L.Based X where
  data := L.forget.panel p
  vertex i hi := (p.obj i hi).2
  legal i := by
    have h : G.Walk (L.typed.src (p.col i)).2 (L.word (p.col i).val.1)
        (L.typed.dst (p.col i)).2 := (p.col i).property
    rw [p.src,p.dst] at h
    exact h

noncomputable def write (p : L.Based X) : L.typed.Panel X where
  obj i hi := (p.data.obj i hi,p.vertex i hi)
  col i := ⟨(p.data.col i,p.vertex i.val (Nat.le_of_lt i.isLt),p.vertex (i.val+1) i.isLt),
    p.legal i⟩
  src i := Prod.ext (p.data.src i) rfl
  dst i := Prod.ext (p.data.dst i) rfl

theorem read_write (p : L.Based X) : L.read (L.write p) = p := rfl
theorem write_read (p : L.typed.Panel X) : L.write (L.read p) = p :=
  Panel.ext (fun _ _ => rfl) fun i => Subtype.ext (Prod.ext rfl
    (Prod.ext (congrArg (fun v : L.typed.Obj => v.2) (p.src i).symm) (congrArg (fun v : L.typed.Obj => v.2) (p.dst i).symm)))

noncomputable def readMap : NatMap L.typed.nerve L.nerve :=
  ⟨L.read,fun f p => Based.ext (L.forget.natural f p) (fun _ _ => rfl)⟩

noncomputable def iso : SetIso L.typed.nerve L.nerve :=
  L.readMap.iso (fun _ _ _ h => (L.write_read _).symm.trans
    ((congrArg L.write h).trans (L.write_read _))) (fun _ p => ⟨L.write p,L.read_write p⟩)

theorem strict {S : Support C} (s : ConstantOn S) (k : StrictSegal S A.hom) :
    StrictSegal S.wreathSystem L.nerve :=
  fun _ => (nerve_strict L.typed s (L.strict_paths s k) _).transfer L.iso

end Boundary
end WeakUnits.Interval.Enriched
