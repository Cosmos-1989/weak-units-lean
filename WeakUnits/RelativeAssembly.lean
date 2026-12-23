module
public import WeakUnits.ConeAssembly

@[expose] public section

/-! # Rectification on the original presheaf relative to an arbitrary boundary of parameters -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

open Pasting.Fillers (Acyclic Fixed wall inc curry curry_value descend)

noncomputable def total (q : Map L (S.Coherent d)) :
    Map (times L K) ((resolution S.domain).maps T) :=
  (⟨fun t => (q.app t.1,t.2),fun u t => Prod.ext (q.natural u t.1) rfl⟩ :
    Map (times L K) (times (S.Coherent d) K)).thenMap (S.assemble d)

variable {a : PartialMap (wall W U) (space (full P) T)}
    (h : Fixed (select T (top B)) d.given d.base a) (q : Map L (S.Coherent d))
    (e : ∀ {m} (t : L.obj m) w, q.app t = (S.compare d).app ((curry a h).val t w))

include e in
theorem on_wall (t : (times L K).obj n) (g : (wall W U).has t) :
    (resolve S.domain T).app (a.val t g) = (total q).app t := by
  rcases g with w|w
  · exact (congrArg (resolve S.domain T).app (curry_value a h t.1 w t.2).symm).trans
      ((assemble_solution (S := S) _ t.2).symm.trans
        (congrArg (fun z => (S.assemble d).app (m := n) (z,t.2)) (e t.1 w).symm))
  exact (congrArg (resolve S.domain T).app (h.1 t.1 t.2 w)).trans
    (assemble_given (q.app t.1) t.2 w).symm

include e in
theorem rectify (k : InjectiveFibrant T) :
    ∃ r : PartialMap (Pasting.full (times L K)) (space (full P) T),
      r.restr (inc _) = a ∧ ∀ {m} (t : (times L K).obj m),
        (select T (top B)).app (r.val t trivial) = d.base.val t.2 trivial := by
  let b : Map (times L K) (space B T) :=
    ⟨fun t => d.base.val t.2 trivial,fun u t => d.base.natural u t.2 trivial⟩
  have z : KanObject (space B T) := space_kan k B
  obtain ⟨r,u,v⟩ := descend (a := select T (top B)) (b := previousMap S.old T)
    (f := resolve S.domain T) (g := Pasting.identity _) (previous_resolve S.old)
    (select_fib k _) (previous_kan S.old k) z z (resolve_equiv _ k)
    ⟨Pasting.identity _,.refl _,.refl _⟩ a b (total q) h.2
    (on_wall h q e) (fun t => assemble_base _ _)
  exact ⟨r.partial,PartialMap.ext u,v⟩

theorem acyclic (k : InjectiveFibrant T) (l : Acyclic (S.Coherent d)) :
    Acyclic d.solutions := by
  refine Pasting.Fillers.acyclic d.agree ?_
  intro L W a h
  obtain ⟨q,r⟩ := l W ((curry a h).post (S.compare d))
  exact rectify h q r k

end Stage

end WeakUnits.Theta.Attachment
