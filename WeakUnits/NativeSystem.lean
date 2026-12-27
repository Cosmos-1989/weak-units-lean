module
public import WeakUnits.NativeFunctoriality

@[expose] public section

/-! # Compatibility with lower products and the positive nerve step -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

variable {N : System A.next W} {M : System A'.next W} {h : d < directions}

namespace String
variable {l m u : Nat}

variable (h : d < directions) (p : S.P i a b c) (r : String N a X) (s : String N b X)

theorem entry_mul (k : Fin X.len) (e : {f : J.hom x (X.slot k) // W.has f}) :
    (mul p r s).entry k e = (N.atShape x).op (low p _ _ _ _) (r.entry k e) (s.entry k e) :=
  (N.pull e.val e.property).mult (low p _ _ _ _) (r.cell k) (s.cell k)

theorem read_mul (t : l < u) (w : u ≤ X.len) (e : Pick W X x l u) :
    (mul p r s).read h l u t w e = (N.atShape x).op (low p _ _ _ _)
      (r.read h l u t w e) (s.read h l u t w e) := by
  induction t with
  | refl => rw [singleton,singleton,singleton,entry_mul]
  | @step j z ih =>
    rw [snoc _ _ z,snoc _ _ z,snoc _ _ z,entry_mul,ih]
    exact ((N.atShape x).laws.2 (j := ⟨d,h⟩) (S.below p)
      (high h _ _ _) (high h _ _ _) (low p _ _ _ _) (low p _ _ _ _) (low p _ _ _ _)
      (high h _ _ _) _ _ _ _).symm

def pull (N : System A.next W) (g : Theta.Hom X Y) (q : W.step.has g) :
    Step (FaceMap.ident S) (layer N Y) (layer N X) where
  val _ := along h g q
  mult := by
    intro i a b c p r s
    refine ext (fun _ _ => rfl) ?_
    exact fun j => heq_of_eq (read_mul h p r s (q.1.step j) (g.outer.bound _ j.isLt) (picked g q j))

end String

def extend (h : d < directions) (N : System A.next W) : System S W.step where
  atShape := String.layer N
  pull g q := String.pull h N g q
  unit r := String.along_unit h r
  comp f g q p r := String.along_comp h g p r f q

namespace FourNerve
variable (U : Four.{0})

def last := constant U.four (site 0)
def third : System U.two.next (site 1) := extend (by decide) (last U)
def second : System U.one.next (site 2) := extend (by decide) (third U)
def first : System (objects U.O).next (site 3) := extend (by decide) (second U)
def all : System initial (site 4) := extend (by decide) (first U)
def nerve := (all U).space PUnit.unit

end FourNerve

end Native
end
end WeakUnits.Cells
