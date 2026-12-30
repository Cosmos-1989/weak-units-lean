module
public import WeakUnits.ExcisionIndex

@[expose] public section

/-! # Inverse functors of presentations over the unchanged domain shapes -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
variable {Q : SetPre C} {E : Part Q}
namespace PairMap.Excision
variable {f : PairMap E B} (h : f.Excision)

theorem arrow_eq {a b c d : Fresh B} (s : a = c) (t : b = d)
    (g : (index B).Hom a b) (k : (index B).Hom c d)
    (u : HEq g.val k.val) : HEq g k := by
  cases s
  cases t
  exact heq_of_eq (Subtype.ext (eq_of_heq u))

theorem left_index : Bar.seq h.forward h.backward = Bar.ident (index E) :=
  Bar.fun_ext h.to_from fun a b _ => arrow_eq (h.to_from a) (h.to_from b) _ _ HEq.rfl

theorem right_index : Bar.seq h.backward h.forward = Bar.ident (index B) :=
  Bar.fun_ext h.from_to fun a b _ => arrow_eq (h.from_to a) (h.from_to b) _ _ HEq.rfl

noncomputable def nerveIso : SimpIso (nerve (index E)) (nerve (index B)) :=
  ⟨induced h.forward,induced h.backward,
    fun t => congrArg (fun k => (induced k).app t) h.left_index,
    fun t => congrArg (fun k => (induced k).app t) h.right_index⟩

include h

theorem same_cut (s : Q.obj x) : cut E s = cut B (f.map.app s) := by
  apply Part.ext
  intro y v
  exact ⟨fun m => (congrArg B.has (f.map.natural v s)).mp (f.carry _ m),
    fun m => h.old _ ((congrArg B.has (f.map.natural v s)).mpr m)⟩

theorem atomic {s : Q.obj x} {p : P.obj x} (w : f.map.app s = p)
    (b : Atomic B p) : Atomic E s := by
  intro y u z
  apply b u
  intro k
  have i : (cut B (f.map.app s)).has u := (congrArg (fun t => B.has (P.res u t)) w).mpr k
  exact z ((congrArg (fun t : Part (yo x) => t.has u) (h.same_cut s)).mpr i)

end PairMap.Excision

end WeakUnits.Theta.Attachment
