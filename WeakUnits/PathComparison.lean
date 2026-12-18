module
public import WeakUnits.RelativeMappingPath
public import WeakUnits.TwoEndedLift

@[expose] public section

/-! # Relative acyclicity for a square of equivalent Kan fibrations -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingPath
open PathObject Track
variable {f : Map X Y} {g : Map A B} {r : Map C D}

variable (a : Map X A) (b : Map Y B)
    (h : ∀ {n} (x : X.obj n), b.app (f.app x) = g.app (a.app x))

theorem final_lift (l : KanFibration a) (k : KanFibration b) :
    KanFibration (finalMap a b h) := by
  intro K U V i t s z w
  let p := z.post (Fork.first b (last g))
  let q := z.post (Fork.last b (last g))
  have u : s.post (last f) = p.restr i :=
    PartialMap.ext fun x d => congrArg Fork.Pair.fst (val_eq w x d)
  have v : p.post b = q.post (last g) := PartialMap.ext fun x d => (z.val x d).meet
  have r : s.post (induced a b h) = q.restr i :=
    PartialMap.ext fun x d => congrArg Fork.Pair.snd (val_eq w x d)
  obtain ⟨m,j,o⟩ := l i t (s.post (first f)) (q.post (first g))
    (congrArg (fun d => PartialMap.post d (first g)) r)
  obtain ⟨w,c,y,d,e⟩ := Track.lift_both k i t (trace (s.post (route f))) (m.post f) p
    (trace (q.post (route g))) ((start s).trans (congrArg (fun d => d.post f) j.symm)) u
    (congrArg (fun d => trace (PartialMap.post d (route g))) r)
    (PartialMap.ext fun x l => (h _).trans
      ((congrArg g.app (val_eq o x l)).trans (q.val x l).eq)) v
  have end_eq : (join m w y).post (last f) = p :=
    (congrArg (fun t => along t 1) (trace_pack w)).trans d
  exact ⟨join m w y,restrict_join _ _ _ _ _ j c,PartialMap.ext fun x t =>
    Fork.Pair.ext (val_eq end_eq x t) (val_eq (lift_join a b h m w y q o e) x t)⟩

theorem final_trivial (l : KanFibration a) (k : KanFibration b)
    (u : KanObject A) (v : KanObject B) (e : HEquiv f) (d : HEquiv g) :
    TrivialFibration (finalMap a b h) := by
  apply (KanFibration.trivial_iff (final_lift a b h l k)).mpr
  have z : HEquiv (Fork.first b (last g)) := .of_trivial (Fork.first_trivial (end_trivial u v d))
  exact HEquiv.cancel_right z (.of_trivial (end_trivial (l.domain u) (k.domain v) e))

end MappingPath
end WeakUnits.Pasting
