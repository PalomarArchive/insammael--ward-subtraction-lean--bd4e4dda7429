module

public import WS2Full.MainTheorem

@[expose] public section
namespace WS2Full.Paper

def NearestEven (e d δ : Nat) : Prop :=
  (∃ z : Int, ((e : Int) - 2*z*d).natAbs = δ) ∧
    ∀ z : Int, δ ≤ ((e : Int) - 2*z*d).natAbs

private theorem lower {e d δ : Nat} (r : Int) (h : 0 ≤ (d : Int))
    (hlo : r*d + δ ≤ (e : Int)) (hhi : (e : Int) + δ ≤ (r+2)*d)
    (hr : r % 2 = 0) : ∀ z : Int, δ ≤ ((e : Int) - 2*z*d).natAbs := by
  intro z
  by_cases hz : 2*z ≤ r
  · have := Int.mul_le_mul_of_nonneg_right hz h
    omega
  · have := Int.mul_le_mul_of_nonneg_right (show r+2 ≤ 2*z by omega) h
    omega

private theorem nearest (e d k h : Nat) (hd : 0 < d) (hp : 0 < k)
    (hh : 1 ≤ h ∧ h ≤ d) (eq : (k-1)*d+h = e) :
    NearestEven e d (if k%2=1 then h else d-h) := by
  have eq' : ((k : Int)-1)*d + h = e := by
    have g := congrArg (fun n : Nat => (n : Int)) eq
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub hp, Int.natCast_one] at g
    exact g
  have rel : (k : Int)*d + h = e + (d : Int) := by
    rw [Int.sub_mul,Int.one_mul] at eq'
    omega
  split
  · constructor
    · refine ⟨((k : Int)-1)/2,?_⟩
      rw [show 2*(((k : Int)-1)/2)=(k : Int)-1 by omega]
      omega
    · apply lower ((k : Int)-1) (by omega) (by omega) _ (by omega)
      rw [Int.add_mul,Int.sub_mul,Int.one_mul]
      omega
  · constructor
    · refine ⟨(k : Int)/2,?_⟩
      rw [show 2*((k : Int)/2)=(k : Int) by omega]
      omega
    · apply lower ((k : Int)-2) (by omega) _ _ (by omega)
      · rw [Int.sub_mul]
        omega
      · rw [show (k : Int)-2+2 = k by omega]
        omega

theorem ws2_distance (a p : Nat) (hd : 0 < mainDist a p) (he : 0 < mainE a p) :
    1 ≤ mainH a p ∧ mainH a p ≤ mainDist a p ∧
    NearestEven (mainE a p) (mainDist a p) (mainDelta a p) := by
  let e := mainE a p
  let d := mainDist a p
  let k := mainKappa a p
  change 0 < e at he
  change 0 < d at hd
  have kp : 0 < k := Nat.div_pos (by omega : d ≤ e+d-1) hd
  have sum := Nat.div_add_mod (e+d-1) d
  have rem := Nat.mod_lt (e+d-1) hd
  change d*k + _ = _ at sum
  rw [Nat.mul_comm d] at sum
  have step : (k-1)*d+d = k*d := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  have hh : mainH a p = e-(k-1)*d := rfl
  exact ⟨by omega,by omega,nearest e d k (mainH a p) hd kp (by omega) (by omega)⟩

end WS2Full.Paper
