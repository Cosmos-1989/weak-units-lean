module
public import WeakUnits.TruncatedMapExt

@[expose] public section

/-! # Adjoining all paired generators in dimension two -/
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
variable {R : Target J (siteCat 4)} {B : Sides R}
    {O : J.Obj → Type} {E : ∀ a, (objects (O a)).Ends → Type}
    {M : StrictAction (J := J) (fun a => free₁ (E a))} {P : Span B M}
namespace Stage₂
variable (h : LowerPath at₂ P R.at₂)

abbrev category (a : J.Obj) := free₂ (h.Generator a)

def action : StrictAction (category h) where
  res f := ⟨(M.res f).obj,(M.res f).one,h.across f,Bundle.void _ _,Bundle.void _ _⟩
  one a :=
    Short.ext₂ (congrArg (fun m => m.obj) (M.one a))
      (congrArg (fun m => m.one.pack) (M.one a))
      (h.identity a)
  mul f g :=
    Short.ext₂ (congrArg (fun m => m.obj) (M.mul f g))
      (congrArg (fun m => m.one.pack) (M.mul f g))
      (h.composition f g)

def span : Span B (action h) where
  leg j :=
    { val := fun a => ⟨((P.leg j).val a).obj,((P.leg j).val a).one,h.projectAt j a,Bundle.void _ _,Bundle.void _ _⟩
      natural := fun f =>
        Short.ext₂ (congrArg (fun m => m.obj) ((P.leg j).natural f))
          (congrArg (fun m => m.one.pack) ((P.leg j).natural f))
          (h.square f j) }

abbrev gen (s : h.Triple a) := (letters₂ (h.Generator a)).letter s

theorem gen_disk (s : h.Triple a) :
    gen h s = cell₂ (category h a) (h.includeAll s) := rfl

theorem gen_map (f : J.Hom a b) (s : h.Triple b) :
    (on₂ ((action h).res f)).app (gen h s) = gen h (h.send f s) :=
  disk₂ ((action h).res f) (h.includeAll s)

theorem gen_proj (a) (j) (s : h.Triple a) :
    (on₂ (((span h).leg j).val a)).app (gen h s) =
      cell₂ (B.obj j a) (s.2.entry j) :=
  disk₂ (((span h).leg j).val a) (h.includeAll s)

theorem preserves : Preserves₂ (action h) :=
  fun f s => ⟨h.send f s,gen_map h f s⟩

end Stage₂

end
end WeakUnits.Theta.Indexed
