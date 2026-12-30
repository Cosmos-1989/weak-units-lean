module
public import WeakUnits.RelativeSolutionAssembly

@[expose] public section

/-! # Acyclic relative lifts on representables give acyclic global lifts -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}
namespace Problem
open Pasting.Fillers (Acyclic)
variable {d : Problem B T U}

open Pasting.Fillers (Acyclic Fixed wall inc curry curry_value descend)

noncomputable def total (q : Map L (d.sections)) :
    Map (times L K) ((resolution B).maps T) :=
  (⟨fun t => (q.app t.1,t.2),fun u t => Prod.ext (q.natural u t.1) rfl⟩ :
    Map (times L K) (times (d.sections) K)).thenMap (d.assemble)

variable {a : PartialMap (wall W U) (space (full P) T)}
    (h : Fixed (select T (top B)) d.given d.base a) (q : Map L (d.sections))
    (e : ∀ {m} (t : L.obj m) w, q.app t = (d.cone).app ((curry a h).val t w))

include e in
theorem on_wall (t : (times L K).obj n) (g : (wall W U).has t) :
    (resolve B T).app (a.val t g) = (total q).app t := by
  rcases g with w|w
  · exact (congrArg (resolve B T).app (curry_value a h t.1 w t.2).symm).trans
      ((assemble_solution (d := d) _ t.2).symm.trans
        (congrArg (fun z => (d.assemble).app (m := n) (z,t.2)) (e t.1 w).symm))
  exact (congrArg (resolve B T).app (h.1 t.1 t.2 w)).trans
    (assemble_given (q.app t.1) t.2 w).symm

include e in
theorem rectify (k : InjectiveFibrant T) :
    ∃ r : PartialMap (Pasting.full (times L K)) (space (full P) T),
      r.restr (inc _) = a ∧ ∀ {m} (t : (times L K).obj m),
        (select T (top B)).app (r.val t trivial) = d.base.val t.2 trivial := by
  let b : Map (times L K) (space B T) :=
    ⟨fun t => d.base.val t.2 trivial,fun u t => d.base.natural u t.2 trivial⟩
  have z : KanObject (space B T) := space_kan k B
  obtain ⟨r,u,v⟩ := descend (a := select T (top B)) (b := previousMap (unchanged B) T)
    (f := resolve B T) (g := Pasting.identity _) (previous_resolve (unchanged B))
    (select_fib k _) (previous_kan (unchanged B) k) z z (resolve_equiv _ k)
    ⟨Pasting.identity _,.refl _,.refl _⟩ a b (total q) h.2
    (on_wall h q e) (fun t => assemble_base _ _)
  exact ⟨r.partial,PartialMap.ext u,v⟩

theorem acyclic_of_cones (k : InjectiveFibrant T) (l : Acyclic (d.sections)) :
    Acyclic d.solutions := by
  refine Pasting.Fillers.acyclic d.agree ?_
  intro L W a h
  obtain ⟨q,r⟩ := l W ((curry a h).post (d.cone))
  exact rectify h q r k


/-- For arbitrary presheaves, a fixed lifting problem descends provided
every restriction to a new representable has an acyclic space of lifts. -/
theorem descent (k : InjectiveFibrant T)
    (h : ∀ {x} (s : P.obj x), ¬ B.has s → Acyclic (d.atSection s)) : Acyclic d.solutions :=
  acyclic_of_cones k (Bar.Diagram.Base.limit_acyclic (P := d.diagram B)
    (fun i => h i.label i.out))

end Problem
end WeakUnits.Theta.Attachment
