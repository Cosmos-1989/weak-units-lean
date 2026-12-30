module
public import WeakUnits.LabelPathObject
public import WeakUnits.SimplicialPullback
public import WeakUnits.MappingPathLifts

@[expose] public section

/-! # The presheaf of two points joined by a path over the apex -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
variable (f g)

def obj : Pre C where
  obj x := Fork.obj (g.val x) (MappingPath.last (f.val x))
  act u :=
    { app t := ⟨(Y.act u).app t.fst,
        (MappingPath.induced (f := f.val _) (g := f.val _) (X.act u) (Z.act u)
          (fun v => (f.natural u v).symm)).app t.snd,
        (g.natural u _).trans (congrArg (Z.act u).app t.meet)⟩
      natural a t := Fork.Pair.ext ((Y.act u).natural a t.fst)
        (MappingPath.Datum.ext ((X.act u).natural a t.snd.source) rfl) }
  ident _ := Fork.Pair.ext (Y.ident _) (MappingPath.Datum.ext (X.ident _)
    (Map.ext fun _ => Z.ident _))
  comp u v _ := Fork.Pair.ext (Y.comp u v _) (MappingPath.Datum.ext (X.comp u v _)
    (Map.ext fun _ => Z.comp u v _))

def left : Transform (obj f g) X where
  val _ := ⟨fun t => t.snd.source,fun _ _ => rfl⟩
  natural _ _ := rfl

def right : Transform (obj f g) Y where
  val _ := Fork.first _ _
  natural _ _ := rfl

def line : Transform (obj f g) (paths Z) where
  val _ := ⟨fun t => t.snd.line,fun _ _ => rfl⟩
  natural _ _ := rfl

theorem start : (left f g).thenMap f = (line f g).thenMap (endAt Z 0) :=
  Transform.ext fun _ _ t => t.snd.eq

theorem finish : (right f g).thenMap g = (line f g).thenMap (endAt Z 1) :=
  Transform.ext fun _ _ t => t.meet

end
end WeakUnits.Theta.Positive.CommonSpan
