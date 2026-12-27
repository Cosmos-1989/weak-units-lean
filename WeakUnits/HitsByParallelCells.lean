module
public import WeakUnits.ParallelFibre

@[expose] public section

/-! # Coverage by cells implies coverage of all relative path classes -/
namespace WeakUnits.Pasting.Over
open Arc (fibre atEnd)
open PathObject Fillers Fillers.Moving
open Theta.Indexed (Extensions)
variable {X Y A B Z : Simp} {m n : Nat}

namespace Path
variable {P Q : Over Z} {a b : Hom P Q} (H : Path a b)
variable {D : Type} (e : Fin 2 → Q.space.obj 0)

/-- The evaluation homotopy is arbitrary over the lower boundary.
    Its action on relative path classes is forced to be surjective by
    the endpoint fibration and the equivalence of the final face. -/
theorem hits (l : Q.proj.app (e 0) = Q.proj.app (e 1))
    (k : KanFibration Q.proj) (s : KanFibration (paired a b))
    (t : HEquiv b.map)
    (r : D → P.space.obj 0)
    (u : ∀ x, a.map.app x = e 0 → b.map.app x = e 1 →
      ∃ i, Arc.Rel (paired a b) (r i) x) :
    Theta.Indexed.Hits Q.proj e (baseEdge Q e) (fun i => H.edge (r i)) := by
  intro z
  obtain ⟨x,v⟩ := (H.evaluate_equiv e l k s t).onto z
  have p : (paired a b).app x.val = endpoints Q e l :=
    x.property.trans ((Fork.obj _ _).constant_zero _)
  obtain ⟨i,g⟩ := u x.val (congrArg Fork.Pair.fst p) (congrArg Fork.Pair.snd p)
  let y : (cellsAt a b e l).obj 0 := ⟨r i,g.fixed.trans x.property⟩
  have d : (cellsAt a b e l).cls y = (cellsAt a b e l).cls x := Arc.to_fibre g
  exact ⟨i,(H.evaluate e l).app y,rfl,(congrArg (H.evaluate e l).components d).trans v⟩

end Path

end WeakUnits.Pasting.Over
