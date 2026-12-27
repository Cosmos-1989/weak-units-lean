module
public import WeakUnits.NativeFlagProducts

@[expose] public section

/-! # Compatibility with the first mark and the product induction -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Native.String (bead bead_mul as_bead)
open Disks (globes)

theorem marked_identity (m : UnitMarking U) (x : A.X a) (p : Cells.Hom (atoms N) x x) :
    (U a).has (0 : Fin (n+1)) (bead (N := N) (x := (theta n).pt) p) ↔
      IsIdentity U a x p := by
  refine ⟨fun s => ?_,fun k => (m a _).mpr ⟨x,p,k,rfl⟩⟩
  obtain ⟨y,q,r,l⟩ := (m a _).mp s
  have e := congrArg (String.readBead N (theta n).pt) l
  change (Sigma.mk (bd y y) q : Σ j, (atoms N).X j) = Sigma.mk (bd x x) p at e
  cases e
  exact r

theorem atom_pairs (m : UnitMarking U) (w : ProductMarks U) :
    CompatibleUnits (atoms N) ⟨d,h⟩ rfl (ClassOf (down U)) := by
  intro i a b c p x y f g l r
  apply (marked_identity m (A.op p x y) _).mp
  have s := w p (0 : Fin (n+1)) _ _ ((marked_identity m x f).mpr l) ((marked_identity m y g).mpr r)
  exact (congrArg ((U c).has (0 : Fin (n+1))) (bead_mul (N := N) p f g)).mp s

theorem up_products (m : UnitMarking U) (w : ProductMarks (down U))
    (g : CompatibleUnits (atoms N) ⟨d,h⟩ rfl (ClassOf (down U))) : ProductMarks U := by
  intro i a b c p j
  refine Fin.cases ?_ (fun j => ?_) j
  · intro f u l r
    obtain ⟨x,v,l',rfl⟩ := (m a f).mp l
    obtain ⟨y,t,r',rfl⟩ := (m b u).mp r
    exact (m c _).mpr ⟨A.op p x y,_,g p x y v t l' r',(bead_mul (N := N) p v t).symm⟩
  · intro f u l r
    obtain ⟨x,x',v,rfl⟩ := as_bead (N := N) (a := a) (x := (globes n).upper j) f
    obtain ⟨y,y',t,rfl⟩ := as_bead (N := N) (a := b) (x := (globes n).upper j) u
    exact (low_marks p j v t).mp (w (low p x x' y y') j v t l r)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
