module
public import WeakUnits.FiltrationPaths
public import WeakUnits.AcyclicResolution

@[expose] public section

/-! # Cancellation for relative path comparisons -/

namespace WeakUnits.Theta.Site.PathRestriction
open Pasting (Simp Map TrivialFibration KanFibration HEquiv val_eq)
open Pasting.Arc (atEnd border across over)
open Pasting.Fillers (Acyclic acyclic_fibre)
open Pasting.Fillers.FixedMaps (push maps ground restore forget fibration)
open Indexed (Extensions endpoints)
variable {X Y Z : Simp} {p : Map X Y} {q : Map Y Z}

/-- The reverse implication of the criterion by all strict path fibres.
A prescribed edge itself specifies the basepoint of the fixed-end map. -/
theorem of_trivial_push (e : Fin 2 → X.obj 0)
    (t : TrivialFibration (push (endpoints p e))) : All p e := by
  intro g h L W
  let s : (maps (border (fun a => p.app (e a)))).obj 0 :=
    ⟨⟨fun z => (across g).val z.1 trivial,fun v z => (across g).natural v z.1 trivial⟩,
      fun u _ => ⟨fun d => val_eq ((over p e g h).symm.trans (endpoints p e)) u d,rfl⟩⟩
  exact Acyclic.retract (acyclic_fibre t s) (restore (endpoints p e) s)
    (forget (endpoints p e) s) (fun _ => rfl) W

/-- The prescribed path may be kept on an intermediate object whenever
the two restrictions to the original base solve all path problems.
The first map must be a fibration, since its strict fibre is required. -/
theorem cancel (k : KanFibration p) (l : KanFibration q)
    (m : KanFibration (p.thenMap q)) (e : Fin 2 → X.obj 0)
    (a : All q (fun j => p.app (e j))) (b : All (p.thenMap q) e) : All p e := by
  apply of_trivial_push
  intro L U V i
  exact KanFibration.of_equivalence (fibration _ k)
    (HEquiv.cancel_right (HEquiv.of_trivial (trivial_push _ _ l a))
      (HEquiv.of_trivial (trivial_push _ _ m b))) i

end WeakUnits.Theta.Site.PathRestriction
