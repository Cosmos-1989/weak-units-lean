module
public import WeakUnits.TupleChangeOfSite

@[expose] public section

/-! # Transport of all tuples across restriction and injective replacement -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}
open Pasting (Arrow Map)

namespace Tuples
variable (F : Index V W) {X : Pre (delta C)} {Y : Pre (delta D)}
  (p : Transform (descend F X) Y) {a : Nat}
open Tuple (coords atPoints)

theorem on_fibres (h : InjectiveFibrant X) (k : InjectiveFibrant Y)
    (w : ∀ t, HEquiv (p.val t)) (z : Tuple.Points X a) (t : D.Obj) :
    HEquiv ((compare F p z).val t) :=
  Pasting.Over.equiv _ _ (vertices F p t) (chosen F p t z)
    (Tuple.coordinates_kan h a (F.obj t)) (Tuple.coordinates_kan k a t)
    (Pasting.Families.kan (fun _ => object_kan h (0,F.obj t)))
    (Pasting.Families.kan (fun _ => object_kan k (0,t)))
    (w (a,t)) (Pasting.Families.equiv (f := fun _ : Fin (a+1) => p.val (0,t))
      (fun _ => w _) (fun _ => object_kan h _) (fun _ => object_kan k _))

theorem all_fibres (h : Regular X) (k : InjectiveFibrant Y)
    (w : ∀ t, HEquiv (p.val t)) (z : Tuple.Points Y a) :
    ∃ b : Tuple.Points X a, ∃ f : Transform ((Tuple.fibre X b).pull F.toFun)
      (Tuple.fibre Y z), ∀ t, HEquiv (f.val t) := by
  have v := (h.zero (F.obj D.pt)).comp (w (0,D.pt))
  let b : Tuple.Points X a := fun i => (v.onto (z i)).choose
  obtain ⟨g,u⟩ := Tuple.shift k (s := points F p b) (t := z)
    (fun i => (v.onto (z i)).choose_spec)
  exact ⟨b,(compare F p b).thenMap g,
    fun t => (on_fibres F p h.injective k w b t).comp (u t)⟩

end Tuples

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
