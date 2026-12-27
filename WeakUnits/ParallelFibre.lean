module
public import WeakUnits.PathClassesByCells

@[expose] public section

/-! # Reassembling the two strict endpoint conditions into one parallel boundary -/
namespace WeakUnits.Pasting.Over
open Arc (fibre atEnd)
open PathObject Fillers Fillers.Moving
open Theta.Indexed (Extensions)
variable {X Y A B Z : Simp} {m n : Nat}

variable {P Q : Over Z} (a b : Hom P Q)
variable (e : Fin 2 → Q.space.obj 0) (l : Q.proj.app (e 0) = Q.proj.app (e 1))

def endpoints (Q : Over Z) (e : Fin 2 → Q.space.obj 0)
    (l : Q.proj.app (e 0) = Q.proj.app (e 1)) : (Fork.obj Q.proj Q.proj).obj 0 :=
  ⟨e 0,e 1,l⟩

abbrev baseEdge (Q : Over Z) (e : Fin 2 → Q.space.obj 0) := Z.constant (Q.proj.app (e 0)) 1

include l in
theorem const_ends (i) : Q.proj.app (e i) = atEnd (baseEdge Q e) i := by
  unfold baseEdge
  rw [Arc.constant]
  rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
  · rfl
  exact l.symm

include l in
theorem const_end : Q.proj.app (e 1) = atEnd (baseEdge Q e) 0 :=
  l.symm.trans (Arc.constant _ _).symm

include l in
theorem const_edge : baseEdge Q e = Z.constant (Q.proj.app (e 1)) 1 :=
  congrArg (fun z => Z.constant z 1) l

abbrev cellsAt := (fibre (paired a b) (endpoints Q e l)).toSimp

def pairIso : SimpIso (cellsAt a b e l)
    (atPair a b e (baseEdge Q e) (const_ends e l) (const_end e l)) where
  to := {
    app := fun x => ⟨⟨x.val,congrArg Fork.Pair.snd x.property⟩,
      Subtype.ext (congrArg Fork.Pair.fst x.property)⟩
    natural := fun _ _ => rfl }
  inv := {
    app := fun t => ⟨t.val.val,Fork.Pair.ext (congrArg Subtype.val t.property) t.val.property⟩
    natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

namespace Path
variable {a b} (H : Path a b)

def evaluate : Map (cellsAt a b e l) (Extensions Q.proj e (baseEdge Q e)) :=
  (pairIso a b e l).to.thenMap
    (H.toRelative e _ (const_ends e l) (const_end e l) (const_edge e l))

theorem evaluate_equiv (k : KanFibration Q.proj) (s : KanFibration (paired a b))
    (t : HEquiv b.map) : HEquiv (H.evaluate e l) :=
  (HEquiv.of_iso (pairIso a b e l)).comp (H.relative_equiv _ _ _ _ _ k s t)

end Path

end WeakUnits.Pasting.Over
