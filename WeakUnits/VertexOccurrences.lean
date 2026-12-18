module
public import WeakUnits.ClosedSlots
public import WeakUnits.CoreAssembly
public import WeakUnits.SuspendedOccurrences

@[expose] public section

/-! # Connectedness of the globes whose active images meet a given cell -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse.Wreath Strings
open Pasting (Arrow)
open Support (wreathSystem)
variable {X Y Z : Shape C} {m n : Nat}


variable {f : Hom X Y}

theorem connected_vertex (h : (wreathSystem S).active f)
    (c : ConstantOn S) (l : Collapse.Cells S) (i hi) :
    Connected (wreathSystem S) f (vertex Y i hi) := by
  intro D a r
  let v (j hj e) : Occurs (wreathSystem S) f (vertex Y i hi) :=
    ⟨_,vertex X j hj,pt_globe S,vertex_inert S _ _,(in_point S f i hi j hj).mpr e⟩
  let b (j : Fin X.len) (k : Span f.outer j i) {x} (t : C.hom x (X.slot j)) (g : S.globe x)
      (u : S.inert t) : Occurs (wreathSystem S) f (vertex Y i hi) :=
    ⟨_,edge j t,edge_globe g,edge_inert u,(in_slot S f i hi j t).mpr k⟩
  let q (j : Fin X.len) (k : Span f.outer j i) : Core S (X.slot j) (discrete C D) :=
    { val := fun t g u => a (b j k t g u)
      res := by
        intro x y t m g n u w e d
        refine r _ _ ⟨up e,?_⟩
        exact (up_edge e j m).trans (congrArg (edge j) d) }
  let z (j k) := Core.constant c (q j k)
  let p : AtLevel f.outer i D :=
    { point := fun j hj e => a (v j hj e)
      slot := fun j k => (z j k).choose
      start := by
        intro j k e
        obtain ⟨x,t,g,u⟩ := l.point (X.slot j)
        exact (r (v _ _ e) (b j k t g u) ⟨source x,edge_left j t⟩).trans ((z j k).choose_spec t g u)
      stop := by
        intro j k e
        obtain ⟨x,t,g,u⟩ := l.point (X.slot j)
        exact (r (v _ _ e) (b j k t g u) ⟨target x,edge_right j t⟩).trans ((z j k).choose_spec t g u) }
  obtain ⟨d,hp,hs⟩ := p.same h.1 hi
  refine ⟨d,?_⟩
  rintro ⟨R,t,g,u,m⟩
  rcases globe_cases R g with rfl|⟨x,g',rfl⟩
  · obtain ⟨j,hj,rfl⟩ : ∃ j hj, t = vertex X j hj := ⟨_,_,point_repr t⟩
    exact hp j hj ((in_point S f i hi j hj).mp m)
  obtain ⟨j,e,w,rfl⟩ := inert_single S u
  have k := (in_slot S f i hi j e).mp m
  exact ((z j k).choose_spec e g' w).trans (hs j k)

theorem theta_connected (n : Nat) {x y g : (theta n).Obj} {f : (theta n).hom x y}
    {j : (theta n).hom g y} (a : (Support.thetaSystem n).active f)
    (h : (Support.thetaSystem n).globe g) (t : (Support.thetaSystem n).inert j) :
    Connected (Support.thetaSystem n) f j := by
  induction n with
  | zero =>
    intro D p r
    let b : Occurs (Support.thetaSystem 0) f j :=
      ⟨x,(theta 0).unit _,trivial,trivial,active (by rw [(theta 0).left]; exact a) j⟩
    exact ⟨p b,fun v => r _ _ ⟨v.cell,(theta 0).right _⟩⟩
  | succ n ih =>
    rcases globe_cases (S := Support.thetaSystem n) g h with rfl|⟨z,u,rfl⟩
    · obtain ⟨i,hi,rfl⟩ : ∃ i hi, j = vertex y i hi := ⟨_,_,point_repr j⟩
      exact connected_vertex a (theta_constant n) (Collapse.thetaCells n) i hi
    obtain ⟨l,w,k,rfl⟩ := inert_single (Support.thetaSystem n) t
    obtain ⟨i,v⟩ := Support.Ordinal.onto a.1 l
    exact connected_above k v (ih (a.2 i l v) u k)
end Expansion
end WeakUnits.Theta
