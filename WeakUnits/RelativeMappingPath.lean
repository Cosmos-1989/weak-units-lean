module
public import WeakUnits.SimplicialPullback

@[expose] public section

/-! # Path lifting with a prescribed source and a prescribed path downstairs -/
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

def initial : Map (obj f) (Fork.obj a (first g)) :=
  Fork.pair (first f) (induced a b h) (fun _ => rfl)

def finalMap : Map (obj f) (Fork.obj b (last g)) :=
  Fork.pair (last f) (induced a b h) (fun _ => rfl)

theorem lift_join (p : PartialMap V X) (t : PartialMap (Track.line V) Y)
    (e : along t 0 = p.post f) (q : PartialMap V (obj g))
    (v : p.post a = q.post (first g)) (w : t.post b = trace (q.post (route g))) :
    (join p t e).post (induced a b h) = q := by
  have u : ((join p t e).post (induced a b h)).post (route g) = q.post (route g) := by
    apply trace_inj
    exact (congrArg (fun z => PartialMap.post z b) (trace_pack t)).trans w
  exact PartialMap.ext fun x l => Datum.ext (val_eq v x l) (val_eq u x l)

theorem init_lift (k : KanFibration b) : TrivialFibration (initial a b h) := by
  intro K U V i s z w
  let p := z.post (Fork.first a (first g))
  let q := z.post (Fork.last a (first g))
  have u : p.restr i = s.post (first f) :=
    PartialMap.ext fun x l => congrArg Fork.Pair.fst (val_eq w x l).symm
  have v : p.post a = q.post (first g) := PartialMap.ext fun x l => (z.val x l).meet
  have r : (s.post (induced a b h)) = q.restr i :=
    PartialMap.ext fun x l => congrArg Fork.Pair.snd (val_eq w x l)
  obtain ⟨t,c,y,d⟩ := Track.lift k i 0 (trace (s.post (route f))) (p.post f)
    (trace (q.post (route g))) ((start s).trans (congrArg (fun z => z.post f) u.symm))
    (congrArg (fun z => trace (PartialMap.post z (route g))) r)
    (PartialMap.ext fun x l => (h _).trans
      ((congrArg g.app (val_eq v x l)).trans (q.val x l).eq))
  exact ⟨join p t y,restrict_join _ _ _ _ _ u c,PartialMap.ext fun x l =>
    Fork.Pair.ext rfl (val_eq (lift_join a b h p t y q v d) x l)⟩

end MappingPath
end WeakUnits.Pasting
