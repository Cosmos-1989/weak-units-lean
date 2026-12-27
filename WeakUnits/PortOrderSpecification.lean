module
public import WeakUnits.PortClassification

@[expose] public section

/-! # Incidence-only statement of the order and rigidity theorem -/
namespace WeakUnits.Rewriting
namespace Connections
variable {P : Rules} {E : Type} {x y : Word P} {l : History P} {p : List E}
  {i j k : Nat} {e a b : E} {s : Step P}
/-- A scheduled reading with the specified labels, ordered boundary
and all individual output-to-input connections. -/
def Recorded (x y : Word P) (l : History P) (p : List E) (name : E → P.Box)
    (q : List E) (m : History P) :=
  p.Perm q ∧ Run x m y ∧ m.map Step.rule = q.map name ∧ Same x.length p l q m

/-- The order is defined directly by port reachability. The two
relations in the rigidity assertion fix all external input positions
and preserve each port number. -/
theorem port_history {x y : Word P} {l : History P} (h : Run x l y) :
    let p := List.finRange l.length
    let R := Relation.TransGen (Feeds p l)
    ∃ name : Fin l.length → P.Box,
      l.map Step.rule = p.map name ∧ (∀ a, ¬ R a a) ∧
      (∀ a b c, R a b → R b c → R a c) ∧
      (∀ q, p.Perm q ∧ Orders.Extends R q ↔
        ∃ m, Recorded x y l p name q m ∧ ∀ n, Recorded x y l p name q n → n = m) ∧
      (∀ m, Exchange l m ↔
        ∃ q, Recorded x y l p name q m ∧ ∀ r, Recorded x y l p name r m → r = q) ∧
      ∀ σ : Fin l.length → Fin l.length,
        (∀ a i j, Follow p l i (some a) j → Follow p l i (some (σ a)) j) →
        (∀ a b i j, Leads p l a i (some b) j → Leads p l (σ a) i (some (σ b)) j) →
        σ = id := by
  obtain ⟨C,e,f⟩ := coordinates_boundary h
  let D : Board P := ⟨_,C.tile,C.input,C.output,List.finRange _,l,
    List.nodup_finRange _,List.mem_finRange,C.plotted⟩
  subst x
  subst y
  let name (i) := (C.tile i).rule
  have z := classify D
  have eq (q : List (Fin l.length)) (m : History P) :
      Recorded D.path.src D.path.dst l D.order name q m ↔ Reading D q m :=
    ⟨fun ⟨p,r,a,v⟩ => ⟨p,r,a,v⟩,fun a => ⟨a.perm,a.run,a.rules,a.wires⟩⟩
  refine ⟨name,labels C.plotted,z.order.1,z.order.2,?_,?_,z.rigidity⟩
  · intro q
    exact (z.extensions q).trans ⟨fun ⟨m,w,u⟩ =>
      ⟨m,(eq _ _).mpr w,fun _ t => u _ ((eq _ _).mp t)⟩,
      fun ⟨m,w,u⟩ => ⟨m,(eq _ _).mp w,fun _ t => u _ ((eq _ _).mpr t)⟩⟩
  intro m
  exact (z.histories m).trans ⟨fun ⟨q,w,u⟩ =>
    ⟨q,(eq _ _).mpr w,fun _ t => u _ ((eq _ _).mp t)⟩,
    fun ⟨q,w,u⟩ => ⟨q,(eq _ _).mp w,fun _ t => u _ ((eq _ _).mpr t)⟩⟩

end Connections
end WeakUnits.Rewriting
