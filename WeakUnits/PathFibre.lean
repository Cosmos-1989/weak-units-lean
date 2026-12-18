module
public import WeakUnits.EquivalenceOnFibres
public import WeakUnits.TruncatedEquivalence

@[expose] public section

/-! # Changing the base point in a Kan fibre along a path -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace PathObject
open Track

open Arc (fibre atEnd)
abbrev paths (p : Map X Y) := Functions.post (simplex 1) p

def corner (p : Map X Y) (i : Fin 2) : Map (path X) (Fork.obj p (ev Y i)) :=
  Fork.pair (ev X i) (paths p) (fun _ => rfl)

theorem corner_trivial {p : Map X Y} (k : KanFibration p) (i : Fin 2) :
    TrivialFibration (corner p i) := by
  intro K U V j a z w
  let b := z.post (Fork.first p (ev Y i))
  let q := z.post (Fork.last p (ev Y i))
  have s : a.post (ev X i) = b.restr j :=
    PartialMap.ext fun x l => congrArg Fork.Pair.fst (val_eq w x l)
  have r : a.post (paths p) = q.restr j :=
    PartialMap.ext fun x l => congrArg Fork.Pair.snd (val_eq w x l)
  obtain ⟨t,c,y,d⟩ := Track.lift k j i (trace a) b (trace q) s
    (congrArg trace r) (PartialMap.ext fun x l => (z.val x l).meet)
  have f := trace_pack t
  have e : (pack t).post (paths p) = q :=
    trace_inj ((congrArg (fun a => PartialMap.post a p) f).trans d)
  have v : (pack t).post (ev X i) = b := (congrArg (fun a => along a i) f).trans y
  exact ⟨pack t,trace_inj ((congrArg (fun a => a.restr (mono j)) f).trans c),
    PartialMap.ext fun x l => Fork.Pair.ext (val_eq v x l) (val_eq e x l)⟩

def evaluationOver (p : Map X Y) (s : (path Y).obj 0) (i : Fin 2) :
    Map (fibre (paths p) s).toSimp (fibre p ((ev Y i).app s)).toSimp :=
  Over.map (f := ev X i) (g := ev Y i) (paths p) p (fun _ => rfl) rfl

theorem moves {p : Map X Y} (k : KanFibration p) (s : (path Y).obj 0) (i : Fin 2) :
    TrivialFibration (evaluationOver p s i) :=
  Over.trivial (f := ev X i) (g := ev Y i) (paths p) p (fun _ => rfl) rfl (corner_trivial k i)

def walk (t : Y.obj 1) : (path Y).obj 0 :=
  ⟨fun u => Y.act u.1 t,fun u v => (Y.comp u v.1 t).symm⟩

theorem move_truncated {p : Map X Y} (k : KanFibration p) (t : Y.obj 1) (i j : Fin 2)
    (h : Truncated (fibre p (atEnd t i)).toSimp) :
    Truncated (fibre p (atEnd t j)).toSimp := by
  obtain ⟨g,l,r⟩ := HEquiv.of_trivial (moves k (walk t) j)
  have b : HEquiv g := ⟨_,r,l⟩
  apply Truncated.pull (Over.kan p k (atEnd t j)) (b.comp (.of_trivial (moves k (walk t) i)))
  exact h

theorem truncated_iff {p : Map X Y} (k : KanFibration p) {s t : Y.obj 0} (e : Y.cls s = Y.cls t) :
    Truncated (fibre p s).toSimp ↔ Truncated (fibre p t).toSimp := by
  have w : Components.Path Y.edges s t := Quotient.exact e
  clear e
  induction w with
  | step u =>
    obtain ⟨a,rfl,rfl⟩ := u
    exact ⟨move_truncated k a 0 1,move_truncated k a 1 0⟩
  | rev _ h => exact h.symm
  | concat _ _ h j => exact h.trans j

end PathObject
end WeakUnits.Pasting
