module
public import WeakUnits.TerminalSlide
public import WeakUnits.SimplicialHomotopy

@[expose] public section

/-! # The simplicial mapping cylinder and its two inclusions -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace MappingCylinder
variable {f : Map X Y} {g : Map A B} {h : Map C D}

abbrev Piece (X Y : Simp) (n : Nat) := Sum (Y.obj n) (X.obj n × Arrow n 1)

inductive Join (f : Map X Y) (n : Nat) : Piece X Y n → Piece X Y n → Prop
  | cap (x : X.obj n) : Join f n (.inr (x,const 1 n)) (.inl (f.app x))

abbrev At (f : Map X Y) (n) := Quot (Join f n)

def cap (f : Map X Y) (y : Y.obj n) : At f n := Quot.mk _ (.inl y)
def tube (f : Map X Y) (x : X.obj n) (t : Arrow n 1) : At f n := Quot.mk _ (.inr (x,t))

theorem roof (x : X.obj n) : tube f x (const 1 n) = cap f (f.app x) := Quot.sound (.cap x)

def elim (f : Map X Y) (a : Y.obj n → α) (b : X.obj n → Arrow n 1 → α)
    (e : ∀ x, b x (const 1 n) = a (f.app x)) : At f n → α :=
  Quot.lift (Sum.elim a (fun p => b p.1 p.2)) (by rintro _ _ ⟨x⟩; exact e x)

def pull (u : Arrow m n) : At f n → At f m :=
  elim f (fun y => cap f (Y.act u y)) (fun x t => tube f (X.act u x) (u.comp t))
    (fun x => (roof _).trans (congrArg (cap f) (f.natural u x)))

def cylinder (f : Map X Y) : Simp where
  obj n := At f n
  act u := pull u
  ident := by
    rintro n ⟨x|⟨x,t⟩⟩
    · exact congrArg (cap f) (Y.ident x)
    exact congrArg (fun z => tube f z t) (X.ident x)
  comp := by
    rintro k m n u v ⟨x|⟨x,t⟩⟩
    · exact congrArg (cap f) (Y.comp u v x)
    exact congrArg (fun z => tube f z ((u.comp v).comp t)) (X.comp u v x)

def start (f : Map X Y) : Map X (cylinder f) := ⟨fun x => tube f x (const 0 _),fun _ _ => rfl⟩
def endMap (f : Map X Y) : Map Y (cylinder f) := ⟨cap f,fun _ _ => rfl⟩

def project (f : Map X Y) : Map (cylinder f) Y where
  app := elim f id (fun x _ => f.app x) (fun _ => rfl)
  natural := by
    rintro _ _ u ⟨y|⟨x,_⟩⟩
    · rfl
    exact f.natural u x

theorem one_end (f : Map X Y) (n) : Function.Injective (@(endMap f).app n) :=
  fun {_ _} e => congrArg (project f).app e

theorem one_start (f : Map X Y) (n) : Function.Injective (@(start f).app n) := by
  classical
  let decode : At f n → Option (X.obj n) :=
    elim f (fun _ => none) (fun x t => if t = const 1 n then none else some x)
      (fun _ => ite_eq_left rfl)
  have eq (x : X.obj n) : decode ((start f).app x) = some x := ite_eq_right (Track.disjoint n)
  exact fun {x y} h => Option.some.inj ((eq x).symm.trans ((congrArg decode h).trans (eq y)))

end MappingCylinder
end WeakUnits.Pasting
