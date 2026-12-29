module
public import WeakUnits.GluedSections

@[expose] public section

/-! # Reassembling a partial lift on the glued family -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
open PathObject MappingPath
open Fillers (inc)
variable {U R : Sub T}
namespace Linking
variable (g : Linking D u p q)

variable {b : PartialMap (full T) B} {a : PartialMap U g.space}
  {y : PartialMap (full T) Y} {x : PartialMap (region D b) (Fork.obj u p)}

theorem hits (f : Arrow m n) (t : T.obj n) (h : D.has (B.act f (b.val t trivial))) :
    (region D b).has (T.act f t) := Eq.mpr (congrArg D.has (b.natural f t trivial)) h

def build (o : b = y.post q) (d : x.post (Fork.first u p) = inside D b)
    (e : x.post g.send = y.restr (inc (region D b))) (t : T.obj n) : Piece g n where
  base := b.val t trivial
  outer := y.val t trivial
  over := val_eq o t trivial
  inner f h := (x.val (T.act f t) (hits f t h)).snd
  natural f j h l := by
    refine Eq.trans ?_ (congrArg Fork.Pair.snd (x.natural f _ (hits j t l)))
    exact congrArg Fork.Pair.snd (x.val_eq _ _ (T.comp f j t).symm)
  meet f h := by
    refine Eq.trans ?_ (x.val (T.act f t) (hits f t h)).meet
    exact congrArg u.app ((Subtype.ext (b.natural f t trivial).symm).trans
      (val_eq d _ _).symm)
  agree f h := by
    refine Eq.trans ?_ ((val_eq e _ (hits f t h)).trans (y.natural f t trivial))
    apply congrArg g.send.app
    exact Fork.Pair.ext ((Subtype.ext (b.natural f t trivial).symm).trans (val_eq d _ _).symm) rfl

def assemble (o : b = y.post q) (d : x.post (Fork.first u p) = inside D b)
    (e : x.post g.send = y.restr (inc (region D b))) : PartialMap (full T) g.space where
  val t _ := g.build o d e t
  natural f t _ :=
    Piece.ext (b.natural f t trivial) (y.natural f t trivial) fun j _ _ =>
      congrArg Fork.Pair.snd (x.val_eq _ _ (T.comp j f t))

theorem restrict_assemble (o : b = y.post q) (d : x.post (Fork.first u p) = inside D b)
    (e : x.post g.send = y.restr (inc (region D b))) (r : a.post g.projection = b.restr (inc U))
    (s : y.restr (inc U) = a.post g.outside)
    (l : x.restr (show Below (overlap U (region D b)) (region D b) from fun _ h => h.2) = g.slice r) :
    (g.assemble o d e).restr (inc U) = a := by
  apply PartialMap.ext
  intro n t h
  refine Piece.ext (val_eq r t h).symm (val_eq s t h) ?_
  intro m f k v
  have j := U.stable f h
  have w := hits (D := D) (b := b) f t k
  have b' := val_eq r (T.act f t) j
  have u' : D.has (a.val _ j).base := Eq.mpr (congrArg D.has b') w
  refine Eq.trans (congrArg Fork.Pair.snd (val_eq l _ ⟨j,w⟩)) ?_
  have z : D.has (B.act f (a.val t h).base) := v
  exact Piece.here_eq (a.natural f t h) u' z

end Linking
end
end WeakUnits.Pasting.Horn.Classifier
