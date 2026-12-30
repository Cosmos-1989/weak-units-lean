module
public import WeakUnits.PositionedRootMoves

@[expose] public section

/-! # Exhausting nontrivial shapes by actual binary cuts -/
namespace WeakUnits.Cells.Native.RootGraph
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
open Theta.Positive Theta.Positive.Rect Theta.Collapse
open Family.Mark Native.String
variable {B T : Type} {n d : Nat} {S : Signature B d}
    {i j : Fin 4} {a b c : B} {A : Layer S} {E : T → T → Type}
noncomputable section

namespace Frame
variable {P Q : Profile n} {N : System A.next (site n)} {h : d < 4}
    {u v w z : A.X a} {e : A.Ends} (F : Frame (grow h N) E)

theorem inherited (v : Cut (headLayer (grow h N))) :
    ∃ w : Cut (headLayer N), F.place w = F.point v := by
  rcases v with ⟨i,a,b,c,p,x,y⟩
  obtain ⟨s,t,r,rfl⟩ := as_bead (N := N) (x := (topGlobe n).obj) x
  obtain ⟨u,v,w,rfl⟩ := as_bead (N := N) (x := (topGlobe n).obj) y
  exact ⟨root (low p s t u v) r w,F.placed_low p r w⟩

theorem split_outer {R : Profile (n+1)} (k : R.large) (l : 1 < R.outer.len)
    (x : ((grow h N).atShape R.shape).X a) :
    ∃ w : Cut (headLayer N), Nonempty (E (F.place w) (F.draw R k x)) := by
  obtain ⟨f,p,t⟩ := R.binary l
  let y := ((grow h N).pull f p).val a x
  have e : E (F.draw (Profile.disk n).two (Profile.disk n).pair y) (F.draw R k x) :=
    F.refine (Profile.disk n).pair k _ p t x
  obtain ⟨u,v,w,s,r,q⟩ := as_bin (N := N) (x := (topGlobe n).obj) y
  refine ⟨root (high h u v w) s r,?_⟩
  erw [F.placed_high,pair,q]
  exact ⟨e⟩

theorem cover_inside (z : T) :
    (∃ v, Nonempty (E (F.place v) z)) ∨
    ∃ (P : Profile n) (k : P.large) (a : A.Ends) (x : (N.atShape P.shape).X a),
      Nonempty (E (F.draw P.one (Profile.single k) (bead (N := N) x)) z) := by
  rcases F.cover z with ⟨v,e⟩|⟨R,k,a,x,⟨e⟩⟩
  · obtain ⟨w,b⟩ := F.inherited v
    exact .inl ⟨w,b.symm ▸ e⟩
  by_cases l : R.outer.len ≤ 1
  · obtain ⟨Y,rfl⟩ := Profile.short l
    obtain ⟨u,v,s,rfl⟩ := as_bead (N := N) (x := Y.shape) x
    exact .inr ⟨Y,Profile.unone k,_,s,⟨e⟩⟩
  obtain ⟨w,⟨g⟩⟩ := F.split_outer k (Nat.lt_of_not_ge l) x
  exact .inl ⟨w,⟨F.chain g e⟩⟩

def inner : Frame N E where
  chain := F.chain
  read := F.insideTotal
  same g := congrArg (peel N (topGlobe n).obj) (F.same g)
  point := F.place
  binary := F.total_place
  joint := F.inner_joint
  draw P k {_} x := F.draw P.one (Profile.single k) (bead (N := N) x)
  value _ k {_} x := F.total_one k x
  refine := fun {_ _} r q f p k {_} x => F.suspended r q f p k x
  lower := fun {_} k {_ _ _ _} p x y => F.lower_inside k p x y
  cover := F.cover_inside

end Frame
end
end WeakUnits.Cells.Native.RootGraph
