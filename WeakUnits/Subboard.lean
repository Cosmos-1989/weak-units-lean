module
public import WeakUnits.Flatten

@[expose] public section

/-!
# Restricting an occurrence schedule to a subdrawing

The two selected occurrences need not be adjacent. Projection can
delete intervening events and change the internal order of each
block. A second restriction recovers the required internal orders.
-/
namespace WeakUnits.Rewriting
open Orders
variable {I J : Type} {R : I → I → Prop} {S : J → J → Prop}

theorem project_route {p q : List I} (r : Route R p q) (f : I → Option J)
    (h : ∀ a b i j, f a = some i → f b = some j → S i j → R a b) :
    Route S (p.filterMap f) (q.filterMap f) := by
  induction r with
  | refl => exact .refl _
  | trans _ _ ih jh => exact ih.trans jh
  | swap u v a b t g =>
    cases m : f a <;> cases n : f b <;>
      simp only [List.filterMap_append,List.filterMap_cons,m,n] <;> try exact .refl _
    exact .swap _ _ _ _ (fun z => t (h _ _ _ _ m n z)) (fun z => g (h _ _ _ _ n m z))

theorem route_within {p q : List I} (r : Route R p q) (u v : List I) :
    Route R (u ++ p ++ v) (u ++ q ++ v) := by
  induction r with
  | refl => exact .refl _
  | trans _ _ ih jh => exact ih.trans jh
  | swap l k a b h g =>
    simpa only [List.append_assoc,List.cons_append] using
      Route.swap (R := R) (u ++ l) (k ++ v) a b h g

structure Subboard {P : Rules} (A D : Board P) where
  inc : A.Event → D.Event
  inj : Function.Injective inc
  restrict : D.order.filterMap (preimage inc) = A.order
  meets : ∀ i j, overlap A.tile i j → overlap D.tile (inc i) (inc j)

variable {P : Rules} {A D : Board P}
namespace Subboard
variable (B : Subboard A D)

theorem projection {q : List D.Event} (r : Route (overlap D.tile) D.order q) :
    Route (overlap A.tile) A.order (q.filterMap (preimage B.inc)) := by
  rw [← B.restrict]
  apply project_route r
  intro a b i j e k
  rw [(preimage_iff B.inj).mp e,(preimage_iff B.inj).mp k]
  exact B.meets _ _

theorem retained (p : List D.Event) (i : A.Event) :
    i ∈ p.filterMap (preimage B.inc) ↔ B.inc i ∈ p := by
  rw [List.mem_filterMap]
  exact ⟨fun ⟨a,h,e⟩ => (preimage_iff B.inj).mp e ▸ h,
    fun h => ⟨_,h,(preimage_iff B.inj).mpr rfl⟩⟩

theorem restore {u v p : List A.Event} {a : Block A.tile}
    (r : Route (overlap A.tile) A.order (u ++ p ++ v)) (t : a.occurs A.order)
    (m : ∀ i, i ∈ p ↔ i ∈ a.code) :
    Route (overlap A.tile) A.order (u ++ a.code ++ v) := by
  obtain ⟨l,k,g⟩ := t
  exact r.trans (route_within (internal ((route_rev r).trans g)
    (r.perm.nodup A.nodup) m) u v)

theorem earlier {a b : Block A.tile} {x y : Block D.tile}
    (ga : a.occurs A.order) (gb : b.occurs A.order)
    (sa : ∀ i, B.inc i ∈ x.code ↔ i ∈ a.code)
    (sb : ∀ i, B.inc i ∈ y.code ↔ i ∈ b.code)
    (h : Earlier D.order x y) : Earlier A.order a b := by
  obtain ⟨u,v,w,r⟩ := h
  have g := B.projection r
  simp only [List.filterMap_append,List.append_assoc] at g
  rw [← List.append_assoc] at g
  have t := restore g ga (fun i => (B.retained _ i).trans (sa i))
  rw [← List.append_assoc,← List.append_assoc] at t
  exact ⟨_,_,_,restore t gb (fun i => (B.retained _ i).trans (sb i))⟩

theorem together {a b : Block A.tile} {x y : Block D.tile}
    (ga : a.occurs A.order) (gb : b.occurs A.order)
    (sa : ∀ i, B.inc i ∈ x.code ↔ i ∈ a.code)
    (sb : ∀ i, B.inc i ∈ y.code ↔ i ∈ b.code)
    (h : Together D.order x y) : Together A.order a b :=
  h.imp (B.earlier ga gb sa sb) (B.earlier gb ga sb sa)

end Subboard
end WeakUnits.Rewriting
