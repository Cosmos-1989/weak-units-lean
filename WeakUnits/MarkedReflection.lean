module
public import WeakUnits.RowLift

@[expose] public section

/-! # The universal subdivision at a marked cut, including the one-row input -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.String
open Band
namespace Panel
variable {G : U.Ends → Type} {X Y Z : Profile 2} {P : Profile 1} {l m u : Nat}

open Interval
variable {Q : Profile 1} {s : Strip G P.shape} {t : Strip G Q.shape}

namespace Division
variable {x : Tile G} {a b c : Division x}

open Focus
variable {W : Weight G} {d : Bool}

def visible (k : Nat) (a : Division x) := Shows k a.labels

structure Universal (k : Nat) (s : Strip G P.shape) (x : Tile G) where
  obj : Division x
  shows : visible k obj
  arrow : Refines P obj.shape s obj.labels
  factor : ∀ y : Division x, visible k y → Refines P y.shape s y.labels → le obj y

theorem width {k : Nat} (p : 0 < k) (q : k < area (result P s)) (h : Shows k s) : long P := by
  obtain ⟨j,w,v⟩ := h
  have a : 0 < j := reflect_level s (a := Nat.zero_le _) (Nat.lt_of_lt_of_eq p v.symm)
  have e : j < P.outer.len :=
    reflect_level s (Nat.lt_of_le_of_lt (Nat.le_of_eq v) (Nat.lt_of_lt_of_eq q (end_level s).symm))
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt a e)

theorem universal (h : inside W d x) (e : result P s = x) :
    Nonempty (Universal (P := P) (index W d x) s x) := by
  subst x
  by_cases k : Shows (index W d (result P s)) s
  · let y : Division (result P s) := ⟨P,width h.2.1 h.2.2 k,s,rfl⟩
    exact ⟨⟨y,k,Classical.choice (refl y),fun _ _ f => ⟨f⟩⟩⟩
  obtain ⟨i,v,l,r⟩ := Insert.exists_insert W d h k
  subst s
  let f := Insert.expand i v
  let y : Division (result P (Insert.erase i v)) :=
    ⟨longer P,Nat.succ_lt_succ P.positive,v,f.total.symm⟩
  refine ⟨⟨y,⟨_,_,r⟩,f,?_⟩⟩
  intro z q g
  exact Insert.lift h.1 r g (r.symm ▸ (show Shows _ z.labels from q))

end Division

end Panel

end
end WeakUnits.Cells.Plane
