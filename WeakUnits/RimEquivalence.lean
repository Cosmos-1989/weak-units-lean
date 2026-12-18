module
public import WeakUnits.SkeletonEquivalence

@[expose] public section

/-! # Strict top-globe fibres under a change of injectively fibrant diagram -/
namespace WeakUnits.Theta
open Site
open Pasting (Simp Map KanObject KanFibration TrivialFibration Truncated SimpIso HEquiv Homotopic)
variable {C : Cat} {S : Support C} {d : Height S}
    {x y z w : C.Obj} {K L : SetPre C} {X Y : Pre C} {n : Nat}
noncomputable section

namespace Rim
variable (r : Rim d z w) (p : ParallelPair S z (X.level 0))
open Pasting (Arc.fibre)

abbrev fixed : Pasting.Sub (X.obj w) :=
  Pasting.Arc.fibre ((d.unit X).val w) (r.bound p)

theorem fixed_iff (t : (X.obj w).obj n) : (r.fixed p).has t ↔
    ∀ e, (X.act (r.face e)).app t = (X.obj z).constant (p.side e) n := by
  have b (e) := congrArg (fun u => ParallelPair.side u e) (r.pair_bound p)
  constructor
  · intro a e
    exact (Label.at_eq a _ (r.inSk e)).trans (congrArg (fun y => (X.obj z).constant y n) (b e))
  intro a
  apply r.pair_one (K := X.level n)
  exact ParallelPair.ext fun e =>
    (a e).trans (congrArg (fun y => (X.obj z).constant y n) (b e).symm)

def iso : SimpIso (r.fibre X p) (r.fixed p).toSimp where
  to := ⟨fun t => ⟨t.val,(r.fixed_iff _ _).mpr t.property⟩,fun _ _ => Subtype.ext rfl⟩
  inv := ⟨fun t => ⟨t.val,(r.fixed_iff _ _).mp t.property⟩,fun _ _ => Subtype.ext rfl⟩
  left _ := rfl
  right _ := rfl

theorem boundary_map (f : Transform X Y) :
    ((d.map f).val w).app (r.bound p) = r.bound (p.map (f.level 0)) := by
  apply r.pair_one (K := Y.level 0)
  exact (congrArg (fun a => ParallelPair.map a (f.level 0)) (r.pair_bound p)).trans
    (r.pair_bound _).symm

def transfer (f : Transform X Y) :
    Map (r.fixed p).toSimp (r.fixed (p.map (f.level 0))).toSimp :=
  Pasting.Over.map (f := f.val w) (g := (d.map f).val w)
    ((d.unit X).val w) ((d.unit Y).val w)
    (fun t => Label.ext fun a _ => (f.natural a t).symm) (r.boundary_map p f)

theorem transfer_equiv {f : Transform X Y} (k : InjectiveFibrant X) (l : InjectiveFibrant Y)
    (e : ∀ w, HEquiv (f.val w)) : HEquiv (r.transfer p f) :=
  Pasting.Over.equiv _ _ (fun t => Label.ext fun a _ => (f.natural a t).symm)
    (r.boundary_map p f) (d.unit_fibration k w) (d.unit_fibration l w)
    (d.right_kan k w) (d.right_kan l w) (e w) (d.map_equiv k l e w)

theorem reflect {f : Transform X Y} (k : InjectiveFibrant X) (l : InjectiveFibrant Y)
    (e : ∀ w, HEquiv (f.val w)) (v : r.ZeroFibres Y) : r.ZeroFibres X := by
  intro p
  apply (r.iso p).truncated
  exact Truncated.pull (Pasting.Over.kan _ (d.unit_fibration k w) _)
    (r.transfer_equiv p k l e) ((r.iso _).symm.truncated (v _))
end Rim

end
end WeakUnits.Theta
