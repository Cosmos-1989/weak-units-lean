module
public import WeakUnits.PositiveStrings

@[expose] public section

/-! # Strict decrease of length under every proper pure subinterval -/
namespace WeakUnits.Interval.Length
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term
noncomputable section
variable {C : Type} {A : Category C} (L : Length A) {m n : Nat}

abbrev weight (p : Cell L.pureNerve) : Nat := L.rank p.val.total

theorem wordRank : Ranked (P := L.pureNerve) (L.weight) := by
  intro q p r
  cases r with
  | @part a b u v s f e =>
    cases a with
    | none => exact (u trivial).elim
    | some a =>
      cases b with
      | none => exact (v trivial).elim
      | some b =>
        unfold weight
        rw [total_value u,total_value v]
        have k := (L.top.subinterval s.property (Hom.outer f.val)).strict (fun h =>
          e ((OrdinalShape.active_iff f.val).mpr h))
        simp only [Weight.lt,Length.top] at k
        change L.rank (s.val.res (Hom.outer f.val)).total < L.rank s.val.total
        omega

variable {L} {p q : Cell L.pureNerve}

def column (i : Presentation p) : Column A p.val.total := by
  rcases i with ⟨a,u,_,s,e⟩
  cases a with
  | none => exact (u trivial).elim
  | some a => exact ⟨Shape.len a.val,s.val,(total_value (L := L) u s).symm.trans
      (congrArg (fun z : Cell L.pureNerve => z.val.total) e),s.property⟩

theorem two_slots (i : Presentation p) : 1 < (column i).n := by
  rcases i with ⟨a,u,v,s,e⟩
  cases a with
  | none => exact (u trivial).elim
  | some a =>
    change 1 < Shape.len a.val
    exact Nat.lt_of_not_ge fun h => v ⟨h,fun _ => trivial⟩

theorem nonempty (p : Cell L.pureNerve) : ¬ A.Idle p.val.total := p.property (0 : Fin 1)

theorem long (i : Presentation p) : 1 < L.weight p :=
  Nat.lt_of_lt_of_le (two_slots i) ((column i).size L)

theorem short : AtomicFamily (P := L.pureNerve) (fun t => L.weight t ≤ 1) :=
  fun _ h i => Nat.not_lt_of_ge h (long i)

def ofColumn (c : Column A p.val.total) (t : 1 < c.n) : Presentation p where
  src := onLine c.n
  high := high c.n (by omega)
  nonglobe := nonglobe _ t
  label := ⟨c.path,c.pos⟩
  value := Subtype.ext (Chain.single_ext ((total_value (L := L)
    (a := ⟨OrdinalShape.std c.n,Rect.pure_block (n := 0) (t := ()) ⟨0,fun _ h => h⟩ c.n⟩)
    _ _).trans c.total))

end
end WeakUnits.Interval.Length
