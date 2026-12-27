module
public import WeakUnits.PathGeneratorStep
public import WeakUnits.PlaneGeneratorStep
public import WeakUnits.VolumeGeneratorStep

@[expose] public section

/-! # The object diagram of all triples and the tautological path -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
open Pasting.Arc (atEnd)
open Pasting.Fillers (terminate)
noncomputable section
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}
variable {L M N : Source J C} {T R S : Target J C} {X : SetPre C} {A : Part X} {Y : Pre C}
open Positive Positive.PureSite
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Cells.Native.Levels View CellLevel
variable {R : Target J (siteCat 4)}
namespace Stage₀
variable (B : Sides R)

abbrev spaceAt (a : J.Obj) := (R.at₀.obj a).obj (peak 0)

abbrev value (a : J.Obj) (j : Fin 2) (x : (B.obj j a).O) : (spaceAt (R := R) a).obj 0 :=
  ((B.labelled j).stage₀.val a).app (x := peak 0) x

structure Triple (B : Sides R) (a : J.Obj) where
  obj : ∀ j, (B.obj j a).O
  edge : (spaceAt (R := R) a).obj 1
  ends : ∀ j, atEnd edge j = value B a j (obj j)

theorem Triple.ext {B : Sides R} {s t : Triple B a} (p : ∀ j, s.obj j = t.obj j)
    (q : s.edge = t.edge) : s = t := by
  cases s
  cases t
  cases funext p
  cases q
  rfl

def send (f : J.Hom a b) (t : Triple B b) : Triple B a where
  obj j := ((B.side j).res f).obj (t.obj j)
  edge := ((R.at₀.res f).val _).app t.edge
  ends j := (Pasting.Arc.natural _ _ _).symm.trans
    ((congrArg ((R.at₀.res f).val _).app (t.ends j)).trans
      ((B.labelled j).stage₀.natural f (x := peak 0) (t.obj j)).symm)

abbrev category (a : J.Obj) := onObjectsOnly (Triple B a)

def action : StrictAction (category B) where
  res f := ⟨send B f,Bundle.void _ _,Bundle.void _ _,Bundle.void _ _,Bundle.void _ _⟩
  one a := Short.ext₀ (funext fun t => Triple.ext (fun j =>
    congrArg (fun u => StrictMap.obj u (t.obj j)) ((B.side j).one a)) (R.at₀.one _))
  mul f g := Short.ext₀ (funext fun t => Triple.ext (fun j =>
    congrArg (fun u => StrictMap.obj u (t.obj j)) ((B.side j).mul f g)) (R.at₀.mul f g _).symm)

def span : Span B (action B) where
  leg j :=
    { val := fun _ => ⟨fun t => t.obj j,Bundle.void _ _,Bundle.void _ _,Bundle.void _ _,Bundle.void _ _⟩
      natural := fun _ => Short.ext₀ rfl }

def start : (maps (height₀.source (action B)) R.at₀).obj 1 where
  val a :=
    { app := by
        rintro (_|⟨⟨⟩,_⟩) t
        · cases t
        exact Triple.edge t
      natural := by
        rintro (_|⟨⟨⟩,_⟩) (_|⟨⟨⟩,_⟩) f t
        · cases t
        · cases f
        · cases t
        exact ((R.at₀.obj a).ident (x := peak 0) (Triple.edge t)).symm }
  natural := by
    rintro a b (_|⟨⟨⟩,_⟩) f t
    · cases t
    rfl

theorem ends (j) : atEnd (start B) j = (span B).ends₀ j := by
  apply Section.ext
  intro a
  apply Site.NatMap.ext
  rintro (_|⟨⟨⟩,_⟩) t
  · cases t
  exact (Triple.ends t j).trans ((B.labelled j).on₀_pull ((span B).leg j) (x := peak 0) t).symm

abbrev next := (span B).next₁ (start B) (ends B)

end Stage₀

end
end WeakUnits.Theta.Indexed
