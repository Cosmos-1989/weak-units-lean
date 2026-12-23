module
public import WeakUnits.RelativeAssembly

@[expose] public section

/-! # A coherent solution gives a strict solution with the same prescribed data -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

namespace Stage
open Problem (read read_old read_given read_nat)
variable {S : Stage B} {d : Problem B T U}

open Pasting.Fillers (Acyclic descend basepoint)

theorem solve (k : InjectiveFibrant T) (c : (S.Coherent d).obj 0) :
    Nonempty (d.solutions.obj 0) := by
  let l : Map K (times (S.Coherent d) K) :=
    ⟨fun t => ((S.Coherent d).constant c _,t),fun u _ =>
      Prod.ext ((S.Coherent d).constant_natural c u).symm rfl⟩
  have z : KanObject (space B T) := space_kan k B
  obtain ⟨r,u,v⟩ := descend (a := select T (top B)) (b := previousMap S.old T)
    (f := resolve S.domain T) (g := Pasting.identity _) (previous_resolve S.old)
    (select_fib k _) (previous_kan S.old k) z z (resolve_equiv _ k)
    ⟨Pasting.identity _,.refl _,.refl _⟩ d.given d.base.global (l.thenMap (S.assemble d))
    (fun t h => Pasting.val_eq d.agree t h)
    (fun t h => (assemble_given ((S.Coherent d).constant c _) t h).symm)
    (fun t => assemble_base _ _)
  exact ⟨⟨⟨fun t => r.app t.1,fun u t => r.natural u t.1⟩,
    fun t _ => ⟨u t,v t⟩⟩⟩

theorem comparison (S : Stage B) (d : Problem B T U) (k : InjectiveFibrant T) :
    Nonempty (d.solutions.obj 0) ↔ Nonempty ((S.Coherent d).obj 0) :=
  ⟨fun ⟨t⟩ => ⟨(S.compare d).app t⟩,fun ⟨c⟩ => solve k c⟩

end Stage

end WeakUnits.Theta.Attachment
