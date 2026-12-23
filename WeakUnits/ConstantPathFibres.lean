module
public import WeakUnits.ConnectedConstants

@[expose] public section

/-! # A fibre test for the space of paths from a constant cone -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n k m : Nat}

namespace Diagram.Base
open Pasting.Fillers
variable {X Y Z : Simp} {P : Diagram J}

/-- Paths in the target, with a chosen starting point and a common moving endpoint. -/
def tracks (J : Category.{0,0}) (x : Z.obj 0) : Base (fixedBase J (head x)) Z :=
  ⟨fun _ => finish x,fun _ _ => rfl⟩

def constantTracks (J : Category.{0,0}) (x : Z.obj 0) :
    Map (head x) (tracks J x).limit.space where
  app t := ⟨(finish x).app t,(uniform J _).app t,fun _ v => (finish x).natural v t⟩
  natural u t := Section.ext ((finish x).natural u t) ((uniform J _).natural u t)

theorem tracks_equiv (x : Z.obj 0) (k : KanObject Z)
    (e : ∀ y, HEquiv (uniform J (between x y))) :
    HEquiv (constantTracks J x) := by
  let A := tracks J x
  apply MappingPath.by_fibres (finish x) A.limit.proj
    (f := constantTracks J x) (g := identity Z) (fun _ => rfl) (finish_kan k x)
    (A.kan fun _ => finish_kan k x) k k ⟨identity _,.refl _,.refl _⟩
  intro y
  apply HEquiv.cancel_right (.of_iso (A.fibreLimit y))
  exact e y

/-- A Kan complex is a 1-type when its path spaces are 0-types. -/
def OneType (Z : Simp) := ∀ x y : Z.obj 0, Truncated (between x y)

theorem tracks_acyclic (k : KanObject Z) (x : Z.obj 0)
    (e : ∀ y, HEquiv (uniform J (between x y))) : Acyclic (tracks J x).limit.space :=
  Acyclic.transfer (head_acyclic k x)
    (KanFibration.domain ((tracks J x).kan fun _ => finish_kan k x) k)
    (tracks_equiv x k e)

theorem tracks_connected (h : Obstruction.Connected J.Hom a)
    (k : KanObject Z) (d : OneType Z) (x : Z.obj 0) :
    Acyclic (tracks J x).limit.space :=
  tracks_acyclic k x (fun y => uniform_truncated h (d x y))
end Diagram.Base
end WeakUnits.Bar
