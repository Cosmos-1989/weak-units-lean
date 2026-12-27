module
public import WeakUnits.NativeRows

@[expose] public section

/-! # Binary preservation of the inner marks suffices for every interval cut -/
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
    {R H : (theta n).Obj} {k : Nat}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

variable (h : d < directions)

variable (D : FamilyOf N)

def Closed (h : d < directions) (D : FamilyOf N) (a : B) : Prop :=
  ∀ (i : Fin n) {x y z : A.X a}
    (p : (N.atShape ((globes n).upper i)).X (bd x y))
    (q : (N.atShape ((globes n).upper i)).X (bd y z)),
    (D (bd x y)).has i p → (D (bd y z)).has i q →
    (D (bd x z)).has i ((N.atShape _).op (high h x y z) p q)

abbrev tag (D : FamilyOf N) (w : Names (A.X a) m) := flags D (pairAt A a) w

variable {D} (d₀ : Closed h D a) {w : Names (A.X a) m} {i : Fin n}
  {v : Content N w ((globes n).upper i)}

include d₀ in
theorem collapse (e : (tag D w).has i v) (p : l < g) (b : g ≤ m)
    (f : String.Pick (site n) (block m ((globes n).upper i)) ((globes n).upper i) l g)
    (k : ∀ j s t, (f j s t).val = (theta n).unit _) :
    (D _).has i ((pack w v).read h l g p b f) := by
  have o (j : Fin m) (q : {f : (theta n).hom ((globes n).upper i) ((globes n).upper i) //
      (site n).has f}) (h : q.val = (theta n).unit _) : (D _).has i ((pack w v).entry j q) := by
    obtain ⟨q,q'⟩ := q
    change q = _ at h
    subst q
    exact (congrArg ((D _).has i) (N.unit (v j)).symm).mp (e j)
  induction p with
  | refl =>
    erw [String.singleton]
    exact o ⟨l,b⟩ _ (k ⟨l,b⟩ (Nat.le_refl _) (Nat.lt_succ_self _))
  | @step j p ih =>
    erw [String.snoc _ _ p]
    exact d₀ _ _ _ (ih _ _ (fun _ _ _ => k _ _ _)) (o ⟨j,b⟩ _ (k ⟨j,b⟩ (Nat.le_of_lt p) (Nat.lt_succ_self _)))

def cut (d₀ : Closed h D a) (u : Face l m) (w : Names (A.X a) m) :
    Marking.Hom (tag D w) (tag D (sub w u)) where
  map := part h u w
  keep := by
    intro i v e j
    change Fin n at i
    exact collapse h d₀ (i := i) (w := w) (v := v) e (u.property.step j)
      (u.val.bound _ j.isLt) (String.picked _ (admissible u ((site n).unit _)) j) (fun _ _ _ => rfl)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
