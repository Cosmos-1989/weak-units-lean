module
public import WeakUnits.WeightedContraction
public import WeakUnits.LiftThroughResolution

@[expose] public section

/-! # Comparing labels on the replacement and on the ordinary presheaf -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

def labels (B : Part P) (T : Pre C) :
    Pasting.SimpIso (B.asPre.const.maps T) (space B T) where
  to :=
    { app := fun q =>
        { val := fun s h => (q.val _).app (⟨s,h⟩,Arrow.ident _)
          natural := fun f s h => q.natural f (⟨s,h⟩,Arrow.ident _) }
      natural := fun u q => Label.ext fun s h => (q.val _).natural u (⟨s,h⟩,Arrow.ident _) }
  inv :=
    { app := fun q =>
        { val := fun x => ⟨fun t => (T.obj x).act t.2 (q.val t.1.val t.1.property),
            fun u t => ((T.obj x).comp u t.2 _).symm⟩
          natural := fun f t => (congrArg ((T.obj _).act t.2) (q.natural f t.1.val t.1.property)).trans
            ((T.act f).natural t.2 _).symm }
      natural := fun v _ => Transform.ext fun x _ t => (T.obj x).comp t.2 v _ }
  left q := Transform.ext fun x _ t => ((q.val x).natural t.2 (t.1,Arrow.ident _)).symm
  right _ := Label.ext fun _ _ => (T.obj _).ident _

def fullLabels (P : SetPre C) (T : Pre C) :
    Pasting.SimpIso (P.const.maps T) (space (full P) T) where
  to :=
    { app := fun q =>
        { val := fun s _ => (q.val _).app (s,Arrow.ident _)
          natural := fun f s _ => q.natural f (s,Arrow.ident _) }
      natural := fun u q => Label.ext fun s _ => (q.val _).natural u (s,Arrow.ident _) }
  inv :=
    { app := fun q =>
        { val := fun x => ⟨fun t => (T.obj x).act t.2 (q.val t.1 trivial),
            fun u t => ((T.obj x).comp u t.2 _).symm⟩
          natural := fun f t => (congrArg ((T.obj _).act t.2) (q.natural f t.1 trivial)).trans
            ((T.act f).natural t.2 _).symm }
      natural := fun v _ => Transform.ext fun x _ t => (T.obj x).comp t.2 v _ }
  left q := Transform.ext fun x _ t => ((q.val x).natural t.2 (t.1,Arrow.ident _)).symm
  right _ := Label.ext fun _ _ => (T.obj _).ident _

def resolve (D : Part P) (T : Pre C) : Map (space (full P) T) ((resolution D).maps T) :=
  (fullLabels P T).inv.thenMap ((project D).into T)

def previousMap (i : Below B D) (T : Pre C) : Map ((resolution D).maps T) (space B T) :=
  ((previous i).into T).thenMap (labels B T).to

theorem previous_kan (i : Below B D) (h : InjectiveFibrant T) :
    KanFibration (previousMap i T) :=
  Diagram.NatMap.kan_seq (Positive.Entire.kan (previous_mono i) h)
    (Pasting.TrivialFibration.kan (labels B T).trivial)

theorem resolve_equiv (D : Part P) (h : InjectiveFibrant T) : HEquiv (resolve D T) :=
  (HEquiv.of_iso (fullLabels P T).symm).comp (into_equiv D h)

theorem previous_resolve (i : Below B D) (q : (space (full P) T).obj n) :
    (previousMap i T).app ((resolve D T).app q) = (select T (top B)).app q :=
  Label.ext fun _ _ => (T.obj _).ident _

end WeakUnits.Theta.Attachment
