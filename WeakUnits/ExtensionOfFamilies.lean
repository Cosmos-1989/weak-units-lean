module
public import WeakUnits.PureRaisedLabels
public import WeakUnits.ExtensionSquareTransfer
public import WeakUnits.PartUnion

@[expose] public section

/-! # A comparison of all subdomains of the same mapping problem -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Site.PathRestriction
variable {C D E : Cat} {V : Pre C} {T : Pre D} {R : Pre E}
    {X : SetPre C} {Y : SetPre D} {Z : SetPre E}
    {A B : Part X}

structure Domains (X : SetPre C) (V : Pre C) (Y : SetPre D) (T : Pre D) where
  part : Part X → Part Y
  full : part (Site.full X) = Site.full Y
  union : ∀ a b, part (a.union b) = (part a).union (part b)
  mono : ∀ {a b}, Below a b → Below (part a) (part b)
  reflect : ∀ {a b}, Below (part a) (part b) → Below a b
  compare : ∀ a, Pasting.SimpIso (space a V) (space (part a) T)
  square : ∀ {a b} (i : Below a b), (select V i).thenMap (compare a).to =
    (compare b).to.thenMap (select T (mono i))

def one {n} (X : SetPre (siteCat n)) (e : EmptyEnd X) (Y : Pre (siteCat (n+1))) :
    Domains X (Lower.restrict Y) (extend X) Y where
  part := raise
  full := all X
  union a b := by
    apply Part.ext
    rintro _ ⟨x,t⟩
    exact Iff.rfl
  mono i := below i
  reflect i := (below_iff e).mp i
  compare a := iso e a Y
  square _ := by
    apply Pasting.Map.ext
    intro k t
    apply Label.ext
    rintro _ ⟨x,u⟩ h
    rfl

namespace Domains
variable (I : Domains X V Y T) (J : Domains Y T Z R)

def seq : Domains X V Z R where
  part a := J.part (I.part a)
  full := by rw [I.full,J.full]
  union a b := by rw [I.union,J.union]
  mono i := J.mono (I.mono i)
  reflect i := I.reflect (J.reflect i)
  compare a := (I.compare a).seq (J.compare _)
  square := by
    intro a b i
    apply Pasting.Map.ext
    intro k t
    have x := congrArg (fun f => Pasting.Map.app f t) (I.square i)
    have y := congrArg (fun f => Pasting.Map.app f ((I.compare b).to.app t)) (J.square (I.mono i))
    exact (congrArg (J.compare _).to.app x).trans y

end Domains

end
end WeakUnits.Theta.Positive.PureSite.Extension
