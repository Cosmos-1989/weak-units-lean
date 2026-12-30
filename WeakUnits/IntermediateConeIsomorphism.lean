module
public import WeakUnits.PackIntermediate

@[expose] public section

/-! # Intermediate lifts and coherent cones form isomorphic simplicial sets -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage.Intermediate
open Problem (read read_old read_given read_nat)
open Pasting (TrivialFibration)
variable {S : Stage B} {d : Problem B T U}

variable (a : (choices S d).obj n)

theorem unpack_value (t : K.obj n) (s : RelativeEntry B S.domain x n) :
    interpret ((unpack S d).app a) t s = valueAt a t (Arrow.ident n) s := by
  by_cases h : B.has s.label
  · exact (on_domain _ _ _ h).trans (value_old a t (Arrow.ident _) s h |>.symm)
  let p := (s.trace h).post (presentations S.domain s.label).forget
  exact (outside _ _ _ h).trans
    ((value_pull a t (Arrow.ident _) (RelativeEntry.display B p) (s.trace h).first.2.val).symm.trans
      (congrArg (valueAt a t _) (RelativeEntry.recover_display B s h)))

theorem pack_unpack :
    (pack S d).app ((unpack S d).app a) = a := by
  apply Subtype.ext
  apply Map.ext
  rintro m ⟨t,v⟩
  apply Transform.ext
  rintro x k ⟨s,u⟩
  exact (unpack_value ((choices S d).act (u.comp v) a) (K.act u t) s).trans
    (congrArg (fun q : ((S.intermediate).maps T).obj k =>
      (q.val x).app (m := k) (s,Arrow.ident k)) (a.val.natural u (t,v)))

noncomputable def iso (S : Stage B) (d : Problem B T U) :
    SimpIso (choices S d) (S.family d).limit :=
  ⟨unpack S d,pack S d,pack_unpack,unpack_pack⟩

end Stage.Intermediate

end WeakUnits.Theta.Attachment
