module
public import WeakUnits.LinkExtension

@[expose] public section

/-! # Both relative endpoint lifting properties for the groupoid of subsets -/
namespace WeakUnits.Join
open CutMaps CutMaps.Nerve Relative Relative.Terminal
namespace Covering
variable {D : Type} {l m n : Nat}

variable {Y : Space} {A : Part Y} {e : Bool}

namespace Motion
variable (M : Motion Y A e D) {y : Y.obj n}

theorem across (p : A.holds y) (t : Simplex interval n) (i j : Fin (n+1)) (a b : D) :
    (M.block p).meet _ upper ((graph t).app i) ((graph t).app j) a b ↔
      (M.run y p t).atPair i j a b := by
  have h := (M.block p).at_map _ upper (graph t) i j a b
  rw [M.block_graph] at h
  exact h

theorem agrees (y : Y.obj n) (p : A.holds y) (t : Simplex interval n) :
    M.extend y t = M.run y p t := by
  let F := M.block p
  apply Links.ext
  intro i j a b
  have q := M.across p (endpoint n e) i j
  rw [M.start] at q
  rw [← M.across p]
  constructor
  · rintro ⟨x,z,h,v,k⟩
    exact F.meet_trans _ upper (F.meet_trans _ upper ((M.vert p _ _ _ _).mp h) ((q _ _).mpr v))
      (F.meet_symm _ upper ((M.vert p _ _ _ _).mp k))
  intro h
  obtain ⟨x,u⟩ := F.transport _ upper _ ((graph (endpoint n e)).app i) (F.meet_src _ upper h)
  obtain ⟨z,v⟩ := F.transport _ upper _ ((graph (endpoint n e)).app j)
    (F.meet_src _ upper (F.meet_symm _ upper h))
  exact ⟨x,z,(M.vert p _ _ _ _).mpr u,
    (q _ _).mp (F.meet_trans _ upper (F.meet_symm _ upper u) (F.meet_trans _ upper h v)),
    (M.vert p _ _ _ _).mpr v⟩

end Motion

theorem Links.kan (D : Type) : Kan (groupoid D) := by
  intro e Y A f h hf hh he
  let M : Motion Y A e D := ⟨f,h,hf,hh,he⟩
  exact ⟨M.extend,M.natural,M.agrees,M.starts⟩
end Covering
end WeakUnits.Join
