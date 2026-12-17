module
public import WeakUnits.TensorAdjunction

@[expose] public section

/-! # Function complexes and composition in either variable -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

def functions (X Y : Simp) : Simp where
  obj n := Map (times X (simplex n)) Y
  act u p :=
    { app := fun t => p.app (t.1,t.2.comp u)
      natural := fun v t => p.natural v (t.1,t.2.comp u) }
  ident _ := rfl
  comp _ _ _ := rfl

namespace Functions

def change (a : Map X Y) (b : Map A B) : Map (functions Y A) (functions X B) where
  app t :=
    { app := fun x => b.app (t.app (a.app x.1,x.2))
      natural := fun u x =>
        (congrArg (fun y => b.app (t.app (y,u.comp x.2))) (a.natural u x.1)).trans
          ((congrArg b.app (t.natural u (a.app x.1,x.2))).trans (b.natural u _)) }
  natural _ _ := rfl

def pre (a : Map X Y) (A) := change a (identity A)
def post (X) (b : Map A B) := change (identity X) b

theorem change_id (t : (functions X Y).obj n) :
    (change (identity X) (identity Y)).app t = t := rfl

theorem compose (a : Map X Y) (b : Map Y Z) (c : Map A B) (d : Map B C) :
    (change b c).thenMap (change a d) = change (a.thenMap b) (c.thenMap d) := rfl

def decode (a : PartialMap U (functions X Y)) : Map (times X U.toSimp) Y where
  app t := (a.val t.2.val t.2.property).app (t.1,Arrow.ident _)
  natural := by
    intro m n u t
    exact (congrArg (fun z : (functions X Y).obj m => z.app (m := m) (X.act u t.1,Arrow.ident m))
      (a.natural u t.2.val t.2.property)).trans
        ((a.val t.2.val t.2.property).natural u (t.1,Arrow.ident n))

def encode (p : Map (times X U.toSimp) Y) : PartialMap U (functions X Y) where
  val t h :=
    { app := fun x => p.app (x.1,⟨_,U.stable x.2 h⟩)
      natural := fun u x => (congrArg (fun z => p.app (X.act u x.1,z))
        (Subtype.ext (K.comp u x.2 t).symm)).trans (p.natural u (x.1,⟨_,U.stable x.2 h⟩)) }
  natural u t _ := Map.ext fun x => congrArg (fun z => p.app (x.1,z)) (Subtype.ext (K.comp x.2 u t))

theorem decode_encode (p : Map (times X U.toSimp) Y) : decode (encode p) = p :=
  Map.ext fun x => congrArg (fun z => p.app (x.1,z)) (Subtype.ext (K.ident x.2.val))

theorem encode_decode (a : PartialMap U (functions X Y)) : encode (decode a) = a :=
  PartialMap.ext fun t h => Map.ext fun {m} x =>
    congrArg (fun z : (functions X Y).obj m => z.app (m := m) (x.1,Arrow.ident m)) (a.natural x.2 t h)

end Functions
end WeakUnits.Pasting
