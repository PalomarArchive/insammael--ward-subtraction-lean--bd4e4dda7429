module

public import WS2Full.Hand.Capture

@[expose] public section
namespace WS2Full.Hand
open WS2Full

/-- v0.5 Lemma 2.3 (3): one nonempty proper cyclic run of twos in a period forces the least period `p`.
Every translation period of a `p`-periodic word whose twos are exactly one nonempty proper run
`{x : (x - b) mod p < δ}` is a multiple of `p`. -/
theorem run_period_dvd (P : Int → Nat) (p : Nat) (hp : 0 < p) (hper : ∀ x, P (x + p) = P x)
    (b : Int) (δ : Nat) (hδ : 0 < δ) (hδp : δ < p)
    (hrun : ∀ x : Int, P x = 2 ↔ (x - b) % (p : Int) < (δ : Int))
    (t : Nat) (ht : IsTransPeriod P t) : p ∣ t := by
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast hp
  have hiff : ∀ x : Int, (x - b) % (p : Int) < (δ : Int) ↔ (x + t - b) % (p : Int) < (δ : Int) := by
    intro x
    rw [← hrun x, ← hrun (x + t), ht.2 x]
  have h1 := (hiff (b - t)).mpr (by
    have : b - (t : Int) + t - b = 0 := by omega
    rw [this]; simp; exact_mod_cast hδ)
  have h2 : ¬ ((b - (t : Int) - 1 - b) % (p : Int) < (δ : Int)) := by
    intro h
    have := (hiff (b - t - 1)).mp h
    have e2 : b - (t : Int) - 1 + t - b = (p - 1 : Int) + (p : Int) * (-1) := by omega
    rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  have hk := Int.mul_ediv_add_emod (b - (t : Int) - b) (p : Int)
  generalize hy : (b - (t : Int) - b) % (p : Int) = y at *
  generalize hq : (b - (t : Int) - b) / (p : Int) = k at *
  have hy0 : 0 ≤ y := by rw [← hy]; exact Int.emod_nonneg _ (by omega)
  have hyp : y < p := by rw [← hy]; exact Int.emod_lt_of_pos _ hpI
  have hy1 : y = 0 := by
    by_cases h : y = 0
    · exact h
    · exfalso
      apply h2
      have e : b - (t : Int) - 1 - b = (y - 1) + (p : Int) * k := by omega
      rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have : (t : Int) = (p : Int) * (-k) := by
    rw [Int.mul_neg]; omega
  exact Int.natCast_dvd_natCast.mp ⟨-k, this⟩


private theorem period_gcd (P : Int → Nat) :
    ∀ s t : Nat, (∀ x, P (x + s) = P x) → (∀ x, P (x + t) = P x) →
      ∀ x, P (x + (Nat.gcd s t : Nat)) = P x := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro t hs ht
    by_cases h0 : s = 0
    · subst h0; simpa using ht
    · have hlt : t % s < s := Nat.mod_lt _ (by omega)
      have hm : ∀ x, P (x + ((t % s : Nat) : Int)) = P x := by
        intro x
        have hd := Nat.div_add_mod t s
        have e : x + ((t % s : Nat) : Int) = (x + t) + (s : Int) * (-((t / s : Nat) : Int)) := by
          rw [Int.mul_neg]
          have : ((s * (t / s) + t % s : Nat) : Int) = (t : Int) := by rw [hd]
          push_cast at this
          omega
        rw [e, period_mul_of hs, ht]
      have := ih (t % s) hlt s hm hs
      rw [Nat.gcd_rec]
      exact this

theorem binary_paired_alternates (a p : Nat) (P : Int → Nat) (hP : Paired a p P)
    (hbin : ∀ x, P x ≤ 1) (hcop : Nat.gcd a p = 1) (ha : 0 < a) (hp : 0 < p) :
    ∀ x : Int, P (x + 1) + P x = 1 := by
  have hS : ∀ x : Int, P (x + a) + P x = 1 := by
    intro x
    have hb := hbin x
    by_cases h0 : P x = 0
    · have := (hP.zero_nbr h0).1; omega
    · have h1 : P x = 1 := by omega
      have := (hP.one_nbr h1).2
      have := hbin (x + a)
      omega
  have h2a' : ∀ x : Int, P (x + ((2 * a : Nat) : Int)) = P x := by
    intro x
    have e : x + ((2 * a : Nat) : Int) = (x + a) + a := by push_cast; omega
    have := hS x
    have := hS (x + a)
    rw [e]; omega
  have hg := period_gcd P (2 * a) p h2a' hP.period
  have hgp : Nat.gcd (2 * a) p ∣ p := Nat.gcd_dvd_right _ _
  have hg2a : Nat.gcd (2 * a) p ∣ 2 * a := Nat.gcd_dvd_left _ _
  have hcg : Nat.Coprime (Nat.gcd (2 * a) p) a := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcop]
    exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_left _ _) hgp)
  have hg2 : Nat.gcd (2 * a) p ∣ 2 := hcg.dvd_of_dvd_mul_right hg2a
  have h2 : ∀ x : Int, P (x + 2) = P x := by
    intro x
    obtain ⟨c, hc⟩ := hg2
    have e : x + 2 = x + ((Nat.gcd (2 * a) p : Nat) : Int) * (c : Int) := by
      have : (2 : Int) = ((Nat.gcd (2 * a) p : Nat) : Int) * (c : Int) := by exact_mod_cast hc
      omega
    rw [e, period_mul_of hg]
  have h2m : ∀ (m : Int) x, P (x + 2 * m) = P x := by
    intro m x
    have := period_mul_of (p := 2) (P := P) (by intro y; simpa using h2 y) x m
    simpa using this
  intro x
  obtain ⟨m, hm | hm⟩ : ∃ m : Int, (a : Int) = 2 * m ∨ (a : Int) = 2 * m + 1 :=
    ⟨(a : Int) / 2, by omega⟩
  · exfalso
    have e : x + (a : Int) = x + 2 * m := by omega
    have h := hS x
    rw [e, h2m] at h
    omega
  · have e : x + (a : Int) = (x + 1) + 2 * m := by omega
    have h := hS x
    rw [e, h2m] at h
    exact h
end WS2Full.Hand
