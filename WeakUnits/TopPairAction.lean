module
public import WeakUnits.TopPairTransport

@[expose] public section

/-! # The strict natural span on four-dimensional objects -/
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
open Cells.Native.Levels View
open Bundle (Total move)
variable {D : J.Obj → Four.{0}} {R : Target J (siteCat 4)} {B : Sides R}
    {F : StrictAction D} {P : Span B F} {L : CellLevel n} {T : Target J (siteCat (n+1))}
open CellLevel
namespace TopPairs
variable (P : Span B F)
variable {P} (h : LowerPath at₄ P R) {w : (D a).three.Ends}
variable (K : ∀ a, SegalFibrant (system 4) (R.obj a))

theorem ext {s t : Total (layer h K a)} (e : s.1 = t.1)
    (p : ∀ j, move (project h K j a) s = move (project h K j a) t) : s = t := by
  rcases s with ⟨u,s⟩
  rcases t with ⟨v,t⟩
  change u = v at e
  subst v
  exact congrArg (Sigma.mk u) (Subtype.ext (funext fun j => eq_of_heq (Sigma.mk.inj (p j)).2))

theorem identity (a : J.Obj) : (across h K (J.one a)).pack = (Step.ident (layer h K a)).pack := by
  refine Bundle.packed (F.id_wall at₄ a) ?_
  intro s
  refine ext h K (congrArg (fun p => FaceMap.map p s.1) (F.id_wall at₄ a)) ?_
  intro j
  exact (square _ j h K s).trans ((B.side j).id_move at₄ _)

theorem composition (f : J.Hom a b) (g : J.Hom b c) :
    (across h K (J.mul f g)).pack = ((across h K g).seq (across h K f)).pack := by
  refine Bundle.packed (F.mul_wall at₄ f g) ?_
  intro s
  refine ext h K (congrArg (fun p => FaceMap.map p s.1) (F.mul_wall at₄ f g)) ?_
  intro j
  exact (square _ j h K s).trans (((B.side j).mul_move at₄ f g _).trans
    ((congrArg (move ((B.side j).res f).four) (square g j h K s).symm).trans
      (square f j h K (move (across h K g) s)).symm))

def action : StrictAction (obj h K) where
  res f := ⟨(F.res f).obj,(F.res f).one,(F.res f).two,(F.res f).three,across h K f⟩
  one a := StrictMap.ext (congrArg (fun m => m.obj) (F.one a))
    (congrArg (fun m => m.one.pack) (F.one a))
    (congrArg (fun m => m.two.pack) (F.one a))
    (congrArg (fun m => m.three.pack) (F.one a)) (identity h K a)
  mul f g := StrictMap.ext (congrArg (fun m => m.obj) (F.mul f g))
    (congrArg (fun m => m.one.pack) (F.mul f g))
    (congrArg (fun m => m.two.pack) (F.mul f g))
    (congrArg (fun m => m.three.pack) (F.mul f g)) (composition h K f g)

def span : Span B (action h K) where
  leg j :=
    { val := leg h K j
      natural := fun f => StrictMap.ext (congrArg (fun m => m.obj) ((P.leg j).natural f))
        (congrArg (fun m => m.one.pack) ((P.leg j).natural f))
        (congrArg (fun m => m.two.pack) ((P.leg j).natural f))
        (congrArg (fun m => m.three.pack) ((P.leg j).natural f)) (square_map f j h K) }

end TopPairs

end
end WeakUnits.Theta.Indexed
