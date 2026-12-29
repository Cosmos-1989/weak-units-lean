module
public import WeakUnits.PackLabelledSystems

@[expose] public section

/-! # Composition of natural transformations over changing labels -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

variable {D : Values X} {E : Values Y} {F : Values Z}
  {d d' : Transform X Y} {e : Transform Y Z}

def Natural.id (D : Values X) : Natural (Transform.id X) D D :=
  ⟨fun _ => identity _,fun _ _ => rfl⟩

def Natural.comp (f : Natural d D E) (g : Natural e E F) : Natural (d.thenMap e) D F where
  val x := (f.val x).thenMap (g.val _)
  natural u t := (congrArg (g.val _).app (f.natural u t)).trans (g.natural _ _)

def Natural.along (f : Natural d D E) (h : d = d') : Natural d' D E :=
  h ▸ f

def applySum (f : Natural d D E) (i : C.Obj) (n : Nat) : Map (sum D i n) (sum E i n) where
  app t := ⟨(d.val i).app t.1,(f.val ⟨i,n,t.1⟩).app t.2⟩
  natural u t := congrArg (Sigma.mk ((d.val i).app t.1)) ((f.val ⟨i,n,t.1⟩).natural u t.2)

theorem apply_along (f : Natural d D E) (h : d = d') (i : C.Obj) (n : Nat) :
    applySum (f.along h) i n = applySum f i n := by
  cases h
  rfl

theorem apply_move (f : Natural d D E) (a : C.hom i j) (u : Arrow m n)
    {l} (t : (sum D j n).obj l) :
    (applySum f i m).app ((move D a u).app t) = (move E a u).app ((applySum f j n).app t) := by
  let g : Edge (X := X) ⟨i,m,pull X a u t.1⟩ ⟨j,n,t.1⟩ := ⟨a,u,rfl⟩
  exact (congrArg (Sigma.mk ((d.val i).app (pull X a u t.1))) (f.natural g t.2)).trans
    (move_to E a u ((change d).map g).over ((f.val ⟨j,n,t.1⟩).app t.2)).symm

theorem applySum_injective {f g : Natural d D E}
    (h : ∀ i n, applySum f i n = applySum g i n) : f = g := by
  apply Natural.ext
  rintro ⟨i,m,x⟩
  apply Map.ext
  intro n t
  have k := congrArg (fun p => Map.app p (m := n) (⟨x,t⟩ : (sum D i m).obj n)) (h i m)
  exact eq_of_heq (Sigma.mk.inj k).2

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
