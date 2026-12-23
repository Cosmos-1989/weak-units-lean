module
public import WeakUnits.PureStringRank

@[expose] public section

/-! # Active refinements and the finest positive string -/
namespace WeakUnits.Interval.Length
open Theta Theta.Site Theta.Collapse Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term
noncomputable section
variable {C : Type} {A : Category C} (L : Length A) {m n : Nat}

variable {L} {p q : Cell L.pureNerve}

theorem strictly_increasing {s : Chain A n} {f : Pasting.Arrow m n}
    (h : (s.res f).Positive) : Increasing f := by
  apply Increasing.of_hits
  intro i
  have e : ¬ Wreath.Joint f i := fun g => h i (s.constant g)
  have l := Nat.lt_of_le_of_ne (f.mono _ _ (Nat.le_of_lt i.isLt) i.isLt (Nat.le_succ _)) e
  exact ⟨⟨_,Nat.lt_of_lt_of_le l (f.bound _ i.isLt)⟩,Nat.le_refl _,l⟩

theorem rigid (i j : Presentation p) (f g : (presentations p).Hom i j) : f = g := by
  rcases i with ⟨a,u,v,s,e⟩
  rcases j with ⟨b,k,w,t,d⟩
  cases a with
  | none => exact (u trivial).elim
  | some a =>
    cases b with
    | none => exact (k trivial).elim
    | some b =>
      apply Subtype.ext
      apply Subtype.ext
      apply OrdinalShape.ext
      exact L.active_unique t.property f.property.1.1 g.property.1.1
        (congrArg Subtype.val (f.property.2.trans g.property.2.symm))

theorem refine_to (i : Presentation p) (c : Column A p.val.total) (t : 1 < c.n)
    (e : (column i).Refines c) : Nonempty ((presentations p).Hom i (ofColumn c t)) := by
  rcases i with ⟨a,u,v,s,m⟩
  cases a with
  | none => exact (u trivial).elim
  | some a =>
    obtain ⟨f,h,g⟩ := e
    have j : (c.path.res f).Positive := g.symm ▸ (column (⟨some a,u,v,s,m⟩ : Presentation p)).pos
    exact ⟨⟨⟨OrdinalShape.map a.val (OrdinalShape.std c.n) f,strictly_increasing j,
      fun _ _ _ => trivial⟩,(OrdinalShape.active_iff _).mpr h,Subtype.ext g⟩⟩

theorem terminal (r : L.Rigid) (t : L.Nested) (h : ¬ A.Atom p.val.total) :
    ∃ v : (presentations p).Obj, ∀ i, Nonempty ((presentations p).Hom i v) := by
  obtain ⟨c,a,e⟩ := Column.terminal r t p.val.total
  have m := c.positive (nonempty p)
  have k : 1 < c.n := by
    apply Classical.byContradiction
    intro l
    have eq : c.n = 1 := by omega
    let i : Fin c.n := ⟨0,m⟩
    exact h ((c.only eq i) ▸ a i)
  exact ⟨ofColumn c k,fun i => refine_to i _ _ (e _)⟩

theorem contracts (r : L.Rigid) (t : L.Nested) (h : ¬ A.Atom p.val.total) :
    Nonempty (Bar.Contracts (presentations p)) := by
  obtain ⟨v,g⟩ := terminal r t (p := p) h
  let a : Bar.Change (Bar.ident (presentations p)) (Bar.fix (presentations p) v) :=
    ⟨fun i => Classical.choice (g i),fun _ => rigid _ _ _ _⟩
  exact ⟨⟨v,.step a.path⟩⟩

end
end WeakUnits.Interval.Length
