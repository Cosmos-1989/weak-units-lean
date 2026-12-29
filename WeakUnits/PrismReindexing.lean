module
public import WeakUnits.NerveTests

@[expose] public section

/-! # Naturality of the weak-transformation prism for changes of target -/
namespace WeakUnits.Rezk
open Ordinary (Relative RelFun)
open CutMaps
noncomputable section
universe u v w z
variable {C : Relative.{u,v}} {D : Relative.{w,z}} {J K : Thin}
  {A B : Grid C J K}

def transformGrid (F : RelFun C D) (p : Transformation A.val B.val) :
    Transformation (send F A).val (send F B).val where
  atPos s i := F.map (p.atPos s i)
  weak s i := F.weak _ (p.weak s i)
  natural h k := (F.mul _ _).symm.trans ((congrArg F.map (p.natural h k)).trans (F.mul _ _))

private theorem cross_map (F : RelFun C D) (p : Transformation A.val B.val)
    {s t i j} (h : J.le s t) (k : K.le i j) (b c : Bool) (l : b = true → c = true) :
    NerveTest.pack (C := D) (F.map (cross p h k b c l)) =
      NerveTest.pack (C := D) (cross (transformGrid (A := A) (B := B) F p) h k b c l) := by
  cases b <;> cases c
  · rfl
  · exact congrArg (NerveTest.pack (C := D)) (F.mul _ _)
  · contradiction
  · rfl

theorem send_prism (F : RelFun C D) (hc : WeakLaws C) (hd : WeakLaws D)
    (p : Transformation A.val B.val) (t : Map J Nerve.interval) :
    send F (prism (A := A) (B := B) hc p (same J) t) =
      prism (A := send F A) (B := send F B) hd
        (transformGrid (A := A) (B := B) F p) (same J) t := by
  apply NerveTest.grid_ext
  · intro s i
    change F.obj (endAt A.val B.val s i (t.app s)) =
      endAt (send F A).val (send F B).val s i (t.app s)
    cases t.app s <;> rfl
  intro s u i j h k
  exact cross_map (A := A) (B := B) F p h k _ _ (t.mono h)

end
end WeakUnits.Rezk
