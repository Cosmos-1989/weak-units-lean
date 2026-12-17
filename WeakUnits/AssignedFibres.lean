module
public import WeakUnits.ParallelFaces

@[expose] public section

/-! # Cells with a specified boundary before and after taking components -/
namespace WeakUnits.Theta
open Site Collapse
open Pasting (SimpIso Map Truncated)
variable {C : Cat} {S : Support C} {d : Height S} {x z w : C.Obj}
    {K : SetPre C} {X : Pre C}

noncomputable def Height.base (d : Height S) (a : Transform K.const X) (w) :
    Map ((d.fixed a).obj w) (Pasting.discrete (Label (d.sk w) K)) :=
  (d.skeleton a).val w

namespace Rim
variable (r : Rim d z w) (a : Transform K.const X) (b : Label (d.sk w) K)

theorem match_iff {n} (t : (X.obj w).obj n) :
    ((d.unit X).val w).app t = ((d.map a).val w).app (m := n) b ↔
      ∀ e, (X.act (r.face e)).app t = (X.obj z).constant (((r.pair b).image a).side e) n := by
  constructor
  · intro h e
    exact (Label.at_eq h _ (r.inSk e)).trans ((r.pair b).degenerate a e n).symm
  intro h
  apply r.pair_one (K := X.level n)
  exact ParallelPair.ext fun e => (h e).trans ((r.pair b).degenerate a e n)

noncomputable def identify :
    SimpIso ((d.base a w).fibre b) (r.fibre X ((r.pair b).image a)) where
  to :=
    { app := fun t => ⟨Pair.left t.val,(r.match_iff a b _).mp
        ((Pair.agree t.val).trans (congrArg ((d.map a).val w).app t.property))⟩
      natural := fun _ _ => Subtype.ext rfl }
  inv :=
    { app := fun t => ⟨⟨t.val,b,(r.match_iff a b _).mpr t.property⟩,rfl⟩
      natural := fun _ _ => Subtype.ext (Pair.ext rfl rfl) }
  left t := Subtype.ext (Pair.ext rfl t.property.symm)
  right _ := Subtype.ext rfl

noncomputable def atPair (p : ParallelPair S z K) :
    SimpIso ((d.base a w).fibre (r.bound p)) (r.fibre X (p.image a)) := by
  have i := r.identify a (r.bound p)
  rw [r.pair_bound p] at i
  exact i

include r in
theorem top_truncated (k : r.ZeroFibres X) : Truncated ((d.fixed a).obj w) :=
  (d.base a w).truncated_of_fibres fun b => (r.identify a b).truncated (k _)

/-- The two actual faces in the discrete lower nerve, recovered from
a component of the assigned object. -/
noncomputable def sides (t : (d.fixed a).pi.obj w) : ParallelPair S z K :=
  r.pair ((d.base a w).descend t)

theorem sides_at {n} (t : ((d.fixed a).obj w).obj n) :
    r.sides a (((d.fixed a).toPi.val w).app t) = r.pair (Pair.right t) :=
  congrArg r.pair ((d.base a w).descend_eq t)

def Cells (r : Rim d z w) (a : Transform K.const X) (p : ParallelPair S z K) :=
  {t : (d.fixed a).pi.obj w // r.sides a t = p}

noncomputable def fromFibre (p : ParallelPair S z K)
    (c : (r.fibre X (p.image a)).components) : r.Cells a p :=
  ⟨((d.base a w).embed (r.bound p)).components ((r.atPair a p).inv.components c),
    (congrArg r.pair ((d.base a w).over _ _)).trans (r.pair_bound p)⟩

theorem cells (p : ParallelPair S z K) :
    Function.Injective (r.fromFibre a p) ∧ ∀ t, ∃ c, r.fromFibre a p c = t := by
  let g := d.base a w
  let i := r.atPair a p
  constructor
  · intro c c' e
    exact i.symm.components_one (g.embed_inj _ (congrArg Subtype.val e))
  intro t
  have h : g.descend t.val = r.bound p := r.pair_one (t.property.trans (r.pair_bound p).symm)
  obtain ⟨b,u⟩ := g.embed_onto _ _ h
  exact ⟨i.to.components b,Subtype.ext
    ((congrArg (g.embed _).components (i.components_left b)).trans u)⟩

end Rim
end WeakUnits.Theta
