module
public import WeakUnits.FiltrationPaths
public import WeakUnits.PartAsObject

@[expose] public section

/-! # Change of source for spaces of relative paths -/
namespace WeakUnits.Theta.Site.PathRestriction
open Pasting (Map Simp Arrow KanFibration)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)

variable {X Y Z D : Simp} {p : Map X Y} {q : Map Z D}

def translate (i : Map X Z) (j : Map Y D)
    (c : ∀ {m} (x : X.obj m), q.app (i.app x) = j.app (p.app x))
    (e : Fin 2 → X.obj 0) (g : Y.obj 1) :
    Map (Indexed.Extensions p e g)
      (Indexed.Extensions q (fun t => i.app (e t)) (j.app g)) where
  app s := ⟨s.val.thenMap i,fun u v =>
    ⟨fun h => (congrArg i.app ((s.property u v).1 h)).trans
      (Pasting.val_eq (Indexed.endpoints i e) u h),
      (c _).trans ((congrArg j.app (s.property u v).2).trans (j.natural u g))⟩⟩
  natural _ _ := rfl

variable {C : Cat} {P : SetPre C} {A B : Part P} {T : Pre C}

/-- Work on the presheaf represented by the larger subobject. -/
def subpart (_h : Below A B) : Part B.asPre where
  has s := A.has s.val
  stable f _ k := A.stable f k

def asFull (B : Part P) (T : Pre C) : Map (space B T) (space (full B.asPre) T) where
  app t := ⟨fun s _ => t.val s.val s.property,fun f s _ => t.natural f s.val s.property⟩
  natural _ _ := rfl

def asOld (h : Below A B) (T : Pre C) : Map (space A T) (space (subpart h) T) where
  app t := ⟨fun s k => t.val s.val k,fun f s k => t.natural f s.val k⟩
  natural _ _ := rfl

def fromFull (B : Part P) (T : Pre C) : Map (space (full B.asPre) T) (space B T) where
  app t := ⟨fun s k => t.val ⟨s,k⟩ trivial,fun f s k => t.natural f ⟨s,k⟩ trivial⟩
  natural _ _ := rfl

def fromOld (h : Below A B) (T : Pre C) : Map (space (subpart h) T) (space A T) where
  app t := ⟨fun s k => t.val ⟨s,h s k⟩ k,fun f s k => t.natural f ⟨s,h s k⟩ k⟩
  natural _ _ := rfl

theorem on_part (h : Below A B) (e : Fin 2 → (space B T).obj 0)
    (a : All (select T (top (subpart h))) (fun k => (asFull B T).app (e k))) :
    All (select T h) e := by
  intro g u L W
  have v (k) : (select T (top (subpart h))).app ((asFull B T).app (e k)) =
      atEnd ((asOld h T).app g) k := congrArg (asOld h T).app (u k)
  exact Acyclic.retract (a _ v)
    (translate (asFull B T) (asOld h T) (fun _ => rfl) e g)
    (translate (q := select T h) (fromFull B T) (fromOld h T) (fun _ => rfl)
      (fun k => (asFull B T).app (e k)) ((asOld h T).app g)) (fun _ => rfl) W

end WeakUnits.Theta.Site.PathRestriction
