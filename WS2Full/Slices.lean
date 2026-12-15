module

public import WS2Full.Hand.Main
public import WS2Full.Spectrum
public import WS2Full.Bounds

@[expose] public section

namespace WS2Full.Paper

def SlicesAll : Prop :=
  ∀ a, 2 ≤ a →
    let gm := grundy (S a (3 * a - 1))
    let gp := grundy (S a (3 * a + 1))
    4 * (a - 1) * (2 * a - 1) = 8 * a * a - 12 * a + 4 ∧
    IsLeastPreperiod gm (4 * (a - 1) * (2 * a - 1)) ∧
    IsLeastPreperiod gp (8 * a * a - 7 * a - 3) ∧
    (a % 2 = 0 → IsLeastEventualPeriod gm (3 * a - 1) ∧ IsLeastEventualPeriod gp (3 * a + 1)) ∧
    (a % 2 = 1 →
      IsLeastEventualPeriod gm 2 ∧ IsLeastEventualPeriod gp 2 ∧
      (∀ n, 8 * a * a - 12 * a + 4 ≤ n → gm n = n % 2) ∧
      (∀ n, 8 * a * a - 7 * a - 3 ≤ n → gp n = n % 2))

theorem ws2_slices : SlicesAll := by
  intro a ha
  by_cases h : 3 ≤ a
  · exact Hand.d1_slices_unified a h
  have h2 : a = 2 := by omega
  subst a
  have minus := (ws2_main_theorem 2 5 (by decide) (by decide)).1 (by decide) (by decide)
  have plus := (ws2_main_theorem 2 7 (by decide) (by decide)).1 (by decide) (by decide)
  exact ⟨rfl, minus.1, plus.1, fun _ => ⟨minus.2.1,plus.2.1⟩, fun hodd => by contradiction⟩

def edgeP (plus : Bool) (n : Nat) : Nat :=
  if plus then 3 * (n+2) + 1 else 3 * (n+2) - 1

theorem ws2_edge_limit (plus : Bool) :
    Near (values (fun n => n+2) (edgeP plus)) (constQ (8/25)) := by
  have path : Path (fun n => n+2) (edgeP plus) := by
    constructor
    · intro n
      unfold Valid edgeP
      dsimp only; split <;> constructor <;> omega
    · intro k
      refine ⟨k,fun n hn => ?_⟩
      unfold largest edgeP
      dsimp only; split <;> omega
  have h := (path_limits approx path).2 1 (by decide)
  have eq : level 1 = 8 / 25 := by simp [level, Rat.mul_one]
  rw [← eq,h]
  refine ⟨0,fun n _ => ?_⟩
  unfold distances uD dist3 edgeP
  dsimp only
  split <;> omega

/-- Optimality even with coprimality, a positive preperiod and a lower bound on c. -/
theorem optimal (b : Rat) (hb : b < 8 / 25) (K : Nat) :
    ∃ a p, Valid a p ∧ Nat.gcd a p = 1 ∧ 0 < onset a p ∧
      K ≤ largest a p ∧ b < ratio a p := by
  obtain ⟨a,p,hv,hg,h⟩ := attain_level approx 1 true
  have he : level 1 = 8 / 25 := by simp [level, Rat.mul_one]
  rw [he] at h
  obtain ⟨M,H⟩ := h (8 / 25 - b) (by grind)
  obtain ⟨m,G⟩ := hv.2 K
  let i := max m M
  have hi : m ≤ i := Nat.le_max_left _ _
  have hi' : M ≤ i := Nat.le_max_right _ _
  have h1 := (H i hi').2
  refine ⟨a i,p i,hv.1 i,(hg rfl i).1,(hg rfl i).2,G i hi,?_⟩
  unfold constQ values at h1
  grind

end WS2Full.Paper
