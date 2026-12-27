module
public import Geometry.PrismPatch

@[expose] public section

/-! # Gluing the new tile over its intersection with the partial cylinder -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open Tamsamani (Delta)
open Large (simplex delta encode decode)
open Rezk.Kan.MG.Tile (Above Left divide tickAt code time_code row_code)
open Rezk.Kan.MG.Repeat (dup)
open Alternating (cut cut_comp cut_id cut_map cut_face)
namespace Prism
variable {k l r : ℕ} {t : Delta k 1} {s : Delta k m} {j : Fin (m+1)}

namespace Cell
variable {a : Patch X m (j.val+1)} (w : Cell j a)

open Classical in
def put (w : Cell j a) (t : Delta k 1) (s : Delta k m) :=
  if e : Region (j.val+1) t s then a.app _ _ e else cut X (code t s) w.val

theorem prior (h : Region (j.val+1) t s) :
    w.put t s = a.app t s h := by rw [put,dite_eq_left h]

theorem same (d : Delta k (m+1)) (h : Region (j.val+1) t s)
    (u : d.comp (tickAt j) = t) (v : d.comp (dup j) = s) :
    cut X d w.val = a.app _ _ h := by
  subst t s
  exact w.old d h

theorem here (h : Above j.val t s) (u : Left j t s) :
    w.put t s = cut X (code t s) w.val := by
  unfold put
  split
  · rename_i k
    exact (w.same _ k (time_code h u) (row_code h u)).symm
  rfl

def join : Patch X m j.val where
  app t s _ := w.put t s
  nat d t s h := by
    rcases Region.split (j := j) h with u|⟨u,v⟩
    · rw [w.prior u,w.prior (u.pull d),a.nat]
    rw [w.here u v,w.here (u.move d) (v.move d),cut_comp]
    rfl
end Cell

def Extends (a : Patch X m r) (b : Patch X m l) :=
  ∀ {k} (t : Delta k 1) (s : Delta k m) (e : Region r t s) (h : Region l t s),
    a.app t s e = b.app t s h

theorem Extends.trans {a : Patch X m r} {b : Patch X m (l+1)} {c : Patch X m l}
    (h : Extends a b) (u : Extends b c) (hl : l+1 ≤ r) : Extends a c := by
  intro k t s e f
  have p : Region (l+1) t s :=
    e.imp_right fun v j w => hl.trans (v j w)
  exact (h _ _ e p).trans (u _ _ p f)

theorem Cell.extends_old {a : Patch X m (j.val+1)} (w : Cell j a) :
    Extends a w.join := fun _ _ h _ => (w.prior h).symm

theorem before_zero [X.Quasicategory] (a : Patch X m (m+1)) {r : ℕ}
    (h : 1 ≤ r) (w : r ≤ m+1) : ∃ b : Patch X m r, Extends a b := by
  induction w using Nat.decreasingInduction with
  | self => exact ⟨a,fun _ _ _ _ => rfl⟩
  | of_succ r e ih =>
    obtain ⟨b,t⟩ := ih (by omega)
    obtain ⟨c⟩ := inner (j := ⟨r,by omega⟩) h b
    exact ⟨c.join, t.trans c.extends_old e⟩

end Prism
end
end WeakUnits.Geometry.Joyal
