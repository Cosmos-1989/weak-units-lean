module
public import WeakUnits.PathSpanObject

@[expose] public section

/-! # The universal cone with two specified endpoints -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
def cone (a : Transform T X) (b : Transform T Y) (w : Transform T (paths Z))
    (l : a.thenMap f = w.thenMap (endAt Z 0)) (r : b.thenMap g = w.thenMap (endAt Z 1)) :
    Transform T (obj f g) where
  val x :=
    { app t := ⟨(b.val x).app t,
        ⟨(a.val x).app t,(w.val x).app t,congrArg (fun h => (Transform.val h x).app t) l⟩,
        congrArg (fun h => (Transform.val h x).app t) r⟩
      natural u t := Fork.Pair.ext ((b.val _).natural u t)
        (MappingPath.Datum.ext ((a.val _).natural u t) ((w.val _).natural u t)) }
  natural u t := Fork.Pair.ext (b.natural u t)
    (MappingPath.Datum.ext (a.natural u t) (w.natural u t))

theorem ext {a b : Transform T (obj f g)}
    (p : a.thenMap (left f g) = b.thenMap (left f g))
    (q : a.thenMap (right f g) = b.thenMap (right f g))
    (r : a.thenMap (line f g) = b.thenMap (line f g)) : a = b :=
  Transform.ext fun x _ t => Fork.Pair.ext (congrArg (fun h => (Transform.val h x).app t) q)
    (MappingPath.Datum.ext (congrArg (fun h => (Transform.val h x).app t) p)
      (congrArg (fun h => (Transform.val h x).app t) r))

theorem cone_start (u : Transform T (obj f g)) :
    (u.thenMap (left f g)).thenMap f = (u.thenMap (line f g)).thenMap (endAt Z 0) :=
  congrArg u.thenMap (start f g)

theorem cone_finish (u : Transform T (obj f g)) :
    (u.thenMap (right f g)).thenMap g = (u.thenMap (line f g)).thenMap (endAt Z 1) :=
  congrArg u.thenMap (finish f g)

end
end WeakUnits.Theta.Positive.CommonSpan
