module
public import WeakUnits.ThreeOrder
public import WeakUnits.FactorChains

@[expose] public section

/-! # Actual factors of a three-arrow in the top direction -/
namespace WeakUnits.Rewriting
open Words Orders Factorizations

variable {P : Rules} {Z : Three P} {l k : Steps3 Z} {i : Nat} {a b : Cell3 Z}

theorem Adjacent.shift_three (h : Adjacent Swap i l k) : Shift l k := by
  cases h with
  | swap p q g => exact Shift.after p (.first q g)

theorem Shift.local_pair (h : Shift l k) : ∃ i, Adjacent Swap i l k := by
  induction h with
  | first _ g => exact ⟨1,.swap [] _ g⟩
  | later a _ ih =>
    obtain ⟨_,f⟩ := ih
    exact ⟨_,f.after [a]⟩

theorem Exchange3.locked (h : Exchange3 l k) : Locked Swap [] l k := by
  induction h with
  | refl => exact .refl _
  | step f _ ih =>
    obtain ⟨_,r⟩ := f.local_pair
    exact (Locked.one r List.not_mem_nil).trans ih

def model3 (Z : Three P) : Model (Action Z) (Cell3 Z) where
  presents := Cell3.Presents
  rule := Swap
  unique := by
    rintro l a b pos ⟨⟨x,y,_,r⟩,rfl,rfl⟩ ⟨⟨x',y',_,f⟩,rfl,e⟩
    dsimp at e
    subst_vars
    cases r with
    | nil => contradiction
    | cons e _ => exact Cell3.eq.mpr ⟨e.trans (Run3.cons_iff.mp f).1.symm,.refl _⟩
  split := by
    rintro l k a ⟨⟨x,y,t,g⟩,rfl,e⟩
    change t = l ++ k at e
    subst t
    obtain ⟨z,p,q⟩ := g.split
    exact ⟨_,_,⟨⟨_,_,_,p⟩,rfl,rfl⟩,⟨_,_,_,q⟩,rfl,rfl⟩
  changes := by
    rintro a l k i ⟨p,rfl,rfl⟩ h
    exact Cell3.presents_iff.mpr (.one (Adjacent.shift_three h))
  same := by
    rintro a l k ⟨p,rfl,rfl⟩ g
    exact (Cell3.presents_iff.mp g).locked

namespace Marked
variable {E : Type} {s : Script Z E}

theorem lift_at (h : Adjacent Swap i (plain s) k) :
    ∃ p q a b t, labels s = p ++ a::b::q ∧ i = p.length+1 ∧
      Move s t ∧ plain t = k ∧ labels t = p ++ b::a::q := by
  generalize e : plain s = l at h
  cases h with
  | @swap p q a b c d g =>
    obtain ⟨u,v,rfl,f,eq⟩ : ∃ u v, s = u ++ v ∧ plain u = p ∧ plain v = a::b::q := by
      have ex {l k} (h : plain s = l ++ k) : ∃ u v, s = u ++ v ∧ plain u = l ∧ plain v = k := by
        clear e
        induction l generalizing s with
        | nil => exact ⟨[],s,rfl,rfl,h⟩
        | cons x l ih =>
          rcases s with _|⟨y,s⟩
          · cases h
          obtain ⟨rfl,z⟩ := List.cons.inj h
          obtain ⟨u,v,rfl,rfl,rfl⟩ := ih z
          exact ⟨y::u,v,rfl,rfl,rfl⟩
      exact ex e
    rcases v with _|⟨⟨i,m⟩,_|⟨⟨j,n⟩,v⟩⟩
    · cases eq
    · cases eq
    obtain ⟨rfl,t⟩ := List.cons.inj eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj t
    subst p
    exact ⟨labels u,labels v,i,j,_,by simp,by simp [labels,plain],
      Move.after u (.first i j v g),by simp [plain],by simp⟩

theorem swap_at {p q : List E} {a b : E} {t : Script Z E}
    (nd : (labels s).Nodup) (r : Move s t)
    (e : labels s = p ++ a::b::q) (g : labels t = p ++ b::a::q) :
    Adjacent Swap (p.length+1) (plain s) (plain t) := by
  obtain ⟨u,v,m,n,rfl,rfl,rfl⟩ := expose e
  obtain ⟨_,_,rfl,k⟩ := r.at_pair nd g
  have l : (labels u).length = (plain u).length := by simp [labels,plain]
  rw [l,plain_append,plain_append]
  exact .swap (plain u) (plain v) k

def events (p : Path3 Z) : Events (model3 Z) (Cell3.ofPath p) (Fin p.steps.length) where
  base := List.finRange _
  nodup := List.nodup_finRange _
  all := List.mem_finRange
  rel := precedes p.steps
  irr := (strict_order p.steps).1
  trans := (strict_order p.steps).2
  start := by
    have h := (system (nd_number p.steps)).extends_order (start (number p.steps))
    rw [show order (start (number p.steps)) = List.finRange _ from labels_number _] at h
    exact h
  run w l := Graph p.steps l w
  schedule perm ext := by
    obtain ⟨_,h,_⟩ := (linearization p.steps _).mp ⟨perm,ext⟩
    exact ⟨_,h⟩
  valid := by
    intro l
    rw [show (model3 Z).presents (Cell3.ofPath p) l = (Cell3.ofPath p).Presents l from rfl,
      Cell3.presents_iff,intrinsic]
    exact ⟨fun ⟨w,h,_⟩ => ⟨w,h⟩,fun ⟨w,h⟩ =>
      ⟨w,h,by
        rintro _ ⟨_,r,e,rfl⟩
        obtain ⟨_,t,u,rfl⟩ := h
        exact congrArg labels (forget_unique (nd_number _) r t (e.trans u.symm))⟩⟩
  orders := by
    rintro _ _ ⟨s,r,rfl,rfl⟩
    have t := (system (nd_number p.steps)).extends_order ⟨s,r⟩
    exact ⟨by simpa using r.perm,t⟩
  size := by rintro _ _ ⟨s,_,rfl,rfl⟩; simp [labels,plain]
  named := by
    rintro _ _ _ ⟨s,r,rfl,rfl⟩ ⟨t,g,e,rfl⟩
    exact congrArg labels (forget_unique (nd_number _) r g e.symm)
  actual := by
    rintro _ _ _ ⟨s,r,rfl,rfl⟩ ⟨t,g,rfl,e⟩
    obtain ⟨_,u⟩ := r.symm.trans g
    exact congrArg plain (rigidity u (r.perm.nodup (nd_number _)) e.symm)
  lift := by
    rintro _ _ _ _ ⟨s,r,rfl,rfl⟩ h
    obtain ⟨_,_,_,_,_,a,b,m,u,v⟩ := lift_at h
    exact ⟨_,_,_,_,a,b,_,r.trans (.step m),u,v⟩
  exchange := by
    rintro p' q a b _ ⟨s,r,rfl,e⟩ h k
    have f : Flip a b (labels s) (p' ++ b::a::q) := e.symm ▸ Flip.after _ _ _ _
    obtain ⟨u,m,t⟩ := (execute r f).mpr ⟨h,k⟩
    exact ⟨_,⟨_,r.trans (.step m),rfl,t⟩,swap_at (r.perm.nodup (nd_number _)) m e t⟩

end Marked
end WeakUnits.Rewriting
