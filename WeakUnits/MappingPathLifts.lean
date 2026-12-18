module
public import WeakUnits.MappingPath

@[expose] public section

/-! # Both projections are trivial fibrations for an equivalence of Kan objects -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingPath
open PathObject Track
variable {f : Map X Y} {g : Map A B} {r : Map C D}

def join (a : PartialMap V X) (t : PartialMap (Track.line V) Y)
    (e : along t 0 = a.post f) : PartialMap V (obj f) where
  val x h := ⟨a.val x h,(pack t).val x h,
    (val_eq e x h).symm.trans (val_eq (congrArg (fun p => along p 0) (trace_pack t).symm) x h)⟩
  natural u x h := Datum.ext (a.natural u x h) ((pack t).natural u x h)

theorem restrict_join (a : PartialMap V X) (t : PartialMap (Track.line V) Y) (e : along t 0 = a.post f)
    (u : Below U V) (s : PartialMap U (obj f)) (b : a.restr u = s.post (first f))
    (c : t.restr (mono u) = trace (s.post (route f))) : (join a t e).restr u = s :=
  PartialMap.ext fun x h => Datum.ext (val_eq b x h)
    (val_eq (trace_inj (s := (pack t).restr u) (t := s.post (route f)) ((congrArg (fun r => r.restr (mono u)) (trace_pack t)).trans c)) x h)

theorem start (s : PartialMap U (obj f)) :
    along (trace (s.post (route f))) 0 = (s.post (first f)).post f :=
  PartialMap.ext fun t h => (s.val t h).eq.symm

theorem trivial (f : Map X Y) (k : KanObject Y) : TrivialFibration (first f) := by
  intro K U V i s a e
  obtain ⟨t,c,g⟩ := Track.extend k i (trace (s.post (route f))) (a.post f)
    ((start s).trans (congrArg (fun b => b.post f) e))
  exact ⟨join a t g,restrict_join _ _ _ _ _ e.symm c,rfl⟩

theorem fibration (f : Map X Y) (l : KanObject X) (k : KanObject Y) : KanFibration (last f) := by
  intro K U V i w s b e
  obtain ⟨a,g⟩ := l i w (s.post (first f))
  obtain ⟨t,c,v,h⟩ := extend_both k i w (trace (s.post (route f))) (a.post f) b
    ((start s).trans (congrArg (fun q => q.post f) g.symm)) e
  exact ⟨join a t v,restrict_join _ _ _ _ _ g c,
    (congrArg (fun p => along p 1) (trace_pack t)).trans h⟩

theorem end_trivial (l : KanObject X) (k : KanObject Y) (e : HEquiv f) :
    TrivialFibration (last f) := by
  have a : HEquiv (sectionMap f) := HEquiv.cancel_right (.of_trivial (trivial f k))
    (show HEquiv (identity X) from ⟨identity X,.refl (identity X),.refl _⟩)
  apply (KanFibration.trivial_iff (fibration f l k)).mpr
  apply HEquiv.cancel_left a
  rw [factored]
  exact e

end MappingPath
end WeakUnits.Pasting
