module
public import WeakUnits.StrictMaps

@[expose] public section

/-! # Parallel boundaries and restriction to one boundary -/

namespace WeakUnits.Cells.Native
variable {B C : Type} {d directions : Nat} {S : Signature B d directions}
    {i : Fin directions} {a b c : B} {A : Layer S}
abbrev bd (u v : A.X a) : A.Ends := ⟨a,u,v⟩

abbrev low (p : S.P i a b c) (r s : A.X a) (t u : A.X b) :
    A.next.P i (bd r s) (bd t u) (bd (A.op p r t) (A.op p s u)) :=
  Layer.Join.low p r s t u

abbrev high (h : d < directions) (p q r : A.X a) :
    A.next.P ⟨d,h⟩ (bd p q) (bd q r) (bd p r) :=
  Layer.Join.top (A := A) (i := ⟨d,h⟩) rfl p q r
namespace Slice
def signature (d : Nat) : Signature Unit d directions where
  P _ _ _ _ := False
  below h := False.elim h
  unique h := False.elim h
  triple h := False.elim h
  rect _ h := False.elim h

def atWall (S : Signature B d directions) (a : B) : FaceMap (signature (directions := directions) d) S :=
  ⟨fun _ => a,fun h => False.elim h⟩
end Slice
end WeakUnits.Cells.Native
