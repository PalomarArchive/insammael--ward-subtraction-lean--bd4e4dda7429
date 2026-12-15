module

public import WS2Full.Hand.Capture

@[expose] public section

/-!
# U7a: first-hit formula for paired words (v0.5 §5, proof of Theorem 1.1, last paragraph)

Manuscript (`sections/consequences.tex`, "Assembly of the main result"): for a paired word whose twos
form a run of `δ > 0` consecutive residues with `q = gcd(a,p) ∣ δ`, the run meets every orbit of the
addition by `a` modulo `p`; the minimum `τ(n)` of (eq. `eq:first-hit`) exists; the successor of a two
is zero; later binary letters alternate until the next two; counting forward from the first two met
when stepping backwards gives the letter.

Lean statements (one per step):
* `bezout_nat`       — `gcd m n = m x + n y` over `ℤ` (core Lean has no Bézout lemma);
* `orbit_hit`        — `gcd(a,p) ∣ w ⇒ ∃ t, t a ≡ w (mod p)` (the orbits of `+a` are the classes mod `q`);
* `run_meets_orbit`  — `q ∣ δ, δ > 0 ⇒` a run of `δ` residues meets every orbit (`τ` exists);
* `exists_least`     — the least `t` (well-ordering);
* `two_succ_zero`    — "the successor of a two under addition by `a` is zero" (`Paired.two_nbr`);
* `alt_after_two`    — binary letters alternate until the next two;
* `first_hit_paired` — eq. `eq:first-hit` for the periodic word.
-/

namespace WS2Full.Hand

open WS2Full

/-- The run predicate `(x - b) mod p < δ` (least nonnegative residue). -/
def InRun (p : Nat) (b : Int) (δ : Nat) (x : Int) : Prop := (x - b) % (p : Int) < (δ : Int)

theorem bezout_nat (m n : Nat) : ∃ x y : Int, (Nat.gcd m n : Int) = (m : Int) * x + (n : Int) * y := by
  induction m, n using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n hm ih =>
    obtain ⟨x, y, h⟩ := ih
    refine ⟨y - ((n / m : Nat) : Int) * x, x, ?_⟩
    rw [Nat.gcd_rec, h]
    have e : ((n % m : Nat) : Int) = (n : Int) - (m : Int) * ((n / m : Nat) : Int) := by
      have := Nat.div_add_mod n m
      have h2 : ((m * (n / m) + n % m : Nat) : Int) = (n : Int) := by rw [this]
      push_cast at h2
      omega
    rw [e, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm (((n / m : Nat) : Int)) x]
    omega

/-- The orbits of `t ↦ t a (mod p)` are the classes modulo `q = gcd(a,p)`. -/
theorem orbit_hit (a p : Nat) (hp : 0 < p) (w : Int) (hw : (Nat.gcd a p : Int) ∣ w) :
    ∃ t : Nat, ((t : Int) * (a : Int)) % (p : Int) = w % (p : Int) := by
  obtain ⟨x, y, hb⟩ := bezout_nat a p
  obtain ⟨m, hm⟩ := hw
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast hp
  refine ⟨((m * x) % (p : Int)).toNat, ?_⟩
  have hnn : 0 ≤ (m * x) % (p : Int) := Int.emod_nonneg _ (Int.ne_of_gt hpI)
  rw [Int.toNat_of_nonneg hnn]
  -- t ≡ m x (mod p)  ⇒  t a ≡ m x a = m (q - p y) = w - m y p ≡ w
  have h1 : (((m * x) % (p : Int)) * (a : Int)) % (p : Int) = ((m * x) * (a : Int)) % (p : Int) := by
    rw [Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]
  rw [h1]
  have h2 : (m * x) * (a : Int) = w + (p : Int) * (-(m * y)) := by
    have : (a : Int) * x = (Nat.gcd a p : Int) - (p : Int) * y := by omega
    have e : (m * x) * (a : Int) = m * ((a : Int) * x) := by
      rw [Int.mul_assoc, Int.mul_comm x (a : Int)]
    rw [e, this, hm, Int.mul_sub, Int.mul_comm m (Nat.gcd a p : Int)]
    have e2 : m * ((p : Int) * y) = (p : Int) * (m * y) := by
      rw [← Int.mul_assoc, Int.mul_comm m (p : Int), Int.mul_assoc]
    rw [e2, Int.mul_neg]
    omega
  rw [h2, Int.add_mul_emod_self_left]

/-- Well-ordering: the least `t` with a (decidable-free) property. -/
theorem exists_least (Q : Nat → Prop) (h : ∃ t, Q t) : ∃ τ, Q τ ∧ ∀ t, t < τ → ¬ Q t := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | _ t ih =>
    by_cases hc : ∃ s, s < t ∧ Q s
    · obtain ⟨s, hs, hqs⟩ := hc
      exact ih s hs hqs
    · exact ⟨t, ht, fun s hs hq => hc ⟨s, hs, hq⟩⟩

/-- A run of `δ > 0` consecutive residues, `gcd(a,p) ∣ δ`, meets every `+a`-orbit: for every `x`
there is `t` with `(x - b - t a) mod p < δ` (manuscript: "the minimum `τ(n)` exists"). -/
theorem run_meets_orbit_aux (a p δ : Nat) (hp : 0 < p) (hδ : 0 < δ) (hq : Nat.gcd a p ∣ δ)
    (b x : Int) : ∃ t : Nat, ((x - b - (t : Int) * (a : Int)) % (p : Int)) < (δ : Int) := by
  have hqpos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_right _ hp
  have hqδ : Nat.gcd a p ≤ δ := Nat.le_of_dvd hδ hq
  have hqp : Nat.gcd a p ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_right a p)
  have hqI : (0 : Int) < (Nat.gcd a p : Int) := by exact_mod_cast hqpos
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast hp
  -- z = (x - b) mod q
  have hz0 : 0 ≤ (x - b) % (Nat.gcd a p : Int) := Int.emod_nonneg _ (Int.ne_of_gt hqI)
  have hz1 : (x - b) % (Nat.gcd a p : Int) < (Nat.gcd a p : Int) := Int.emod_lt_of_pos _ hqI
  have hdv : (Nat.gcd a p : Int) ∣ (x - b) - (x - b) % (Nat.gcd a p : Int) := by
    have := Int.mul_ediv_add_emod (x - b) (Nat.gcd a p : Int)
    exact ⟨(x - b) / (Nat.gcd a p : Int), by omega⟩
  obtain ⟨t, ht⟩ := orbit_hit a p hp _ hdv
  refine ⟨t, ?_⟩
  have hzI : ((Nat.gcd a p : Nat) : Int) ≤ (δ : Int) := by exact_mod_cast hqδ
  have hpq : ((Nat.gcd a p : Nat) : Int) ≤ (p : Int) := by exact_mod_cast hqp
  -- (x - b - t a) ≡ z (mod p)
  have hc : ((t : Int) * a) % (p : Int) = ((x - b) - (x - b) % (Nat.gcd a p : Int)) % (p : Int) := ht
  have hz : (x - b - (t : Int) * a) % (p : Int) = (x - b) % (Nat.gcd a p : Int) := by
    have e1 : (((x - b) - (x - b) % (Nat.gcd a p : Int)) - (t : Int) * a) % (p : Int) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc.symm
    obtain ⟨c, hcc⟩ := Int.dvd_of_emod_eq_zero e1
    have e2 : x - b - (t : Int) * a = (x - b) % (Nat.gcd a p : Int) + (p : Int) * c := by omega
    rw [e2, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hz0 (by omega)
  rw [hz]; omega


/-- The orbit of `+a` modulo `p` has `p / q` elements: `t` may be taken `< p / gcd(a,p)`
(manuscript: "`τ(n)` ... is at most `p/q - 1`"). -/
theorem run_meets_orbit (a p δ : Nat) (hp : 0 < p) (hδ : 0 < δ) (hq : Nat.gcd a p ∣ δ)
    (b x : Int) : ∃ t : Nat, t < p / Nat.gcd a p ∧
      ((x - b - (t : Int) * (a : Int)) % (p : Int)) < (δ : Int) := by
  obtain ⟨t, ht⟩ := run_meets_orbit_aux a p δ hp hδ hq b x
  have hqpos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_right _ hp
  obtain ⟨a0, ha0⟩ := Nat.gcd_dvd_left a p
  obtain ⟨p0, hp0⟩ := Nat.gcd_dvd_right a p
  generalize hqg : Nat.gcd a p = q at *
  have hpq : p / q = p0 := by
    rw [hp0, Nat.mul_div_cancel_left _ hqpos]
  have hp0pos : 0 < p0 := by
    rcases Nat.eq_zero_or_pos p0 with h | h
    · rw [h, Nat.mul_zero] at hp0; omega
    · exact h
  refine ⟨t % p0, by rw [hpq]; exact Nat.mod_lt _ hp0pos, ?_⟩
  have hdm := Nat.div_add_mod t p0
  have hI : (t : Int) = (p0 : Int) * ((t / p0 : Nat) : Int) + ((t % p0 : Nat) : Int) := by
    have : ((p0 * (t / p0) + t % p0 : Nat) : Int) = (t : Int) := by rw [hdm]
    push_cast at this; omega
  have hpa : (p0 : Int) * (a : Int) = (p : Int) * (a0 : Int) := by
    have e1 : (a : Int) = (q : Int) * (a0 : Int) := by exact_mod_cast ha0
    have e2 : (p : Int) = (q : Int) * (p0 : Int) := by exact_mod_cast hp0
    rw [e1, e2]
    simp only [Int.mul_comm, Int.mul_left_comm]
  have key : x - b - ((t % p0 : Nat) : Int) * (a : Int) =
      (x - b - (t : Int) * (a : Int)) + (p : Int) * (((t / p0 : Nat) : Int) * (a0 : Int)) := by
    have e3 : (t : Int) * (a : Int) =
        ((p0 : Int) * (a : Int)) * ((t / p0 : Nat) : Int) + ((t % p0 : Nat) : Int) * (a : Int) := by
      rw [hI, Int.add_mul, Int.mul_assoc, Int.mul_comm ((t / p0 : Nat) : Int) (a : Int),
        ← Int.mul_assoc]
    rw [e3, hpa]
    simp only [Int.mul_assoc, Int.mul_comm]
    omega
  rw [key, Int.add_mul_emod_self_left]
  exact ht

/-- "In the periodic word the successor of a two under addition by `a` is zero." -/
theorem two_succ_zero {a p : Nat} {P : Int → Nat} (h : Paired a p P) {y : Int} (hy : P y = 2) :
    P (y + a) = 0 := (h.two_nbr hy).2

/-- "Subsequent binary letters alternate until the next two": if `P y = 2` and none of
`y + a, …, y + j a` is a two, then `P (y + j a) = (j - 1) mod 2` for `j ≥ 1`. -/
theorem alt_after_two {a p : Nat} {P : Int → Nat} (h : Paired a p P) {y : Int} (hy : P y = 2) :
    ∀ j : Nat, 1 ≤ j → (∀ i : Nat, 1 ≤ i → i ≤ j → P (y + (i : Int) * a) ≠ 2) →
      P (y + (j : Int) * a) = (j - 1) % 2 := by
  intro j
  induction j with
  | zero => intro h1; omega
  | succ j ih =>
    intro _ hne
    by_cases hj : j = 0
    · subst hj
      have := two_succ_zero h hy
      simp only [Nat.zero_add, Int.natCast_one, Int.one_mul]
      rw [this]
    · have hj1 : 1 ≤ j := by omega
      have ih' := ih hj1 (fun i hi hij => hne i hi (by omega))
      have hn2 := hne (j + 1) (by omega) (Nat.le_refl _)
      have e : y + ((j + 1 : Nat) : Int) * a = (y + (j : Int) * a) + a := by
        push_cast; rw [Int.add_mul, Int.one_mul]; omega
      rw [e] at hn2 ⊢
      have hle := h.le_two (y + (j : Int) * a + a)
      rcases Nat.mod_two_eq_zero_or_one (j - 1) with h0 | h1
      · rw [h0] at ih'
        have := (h.zero_nbr ih').1
        rw [this]; omega
      · rw [h1] at ih'
        have hnb := (h.one_nbr ih').2
        have : P (y + (j : Int) * a + a) = 0 := by omega
        rw [this]; omega

/-- **Equation `eq:first-hit` for a periodic paired word**: if the twos of `P` are exactly the run
`(x - b) mod p < δ` with `δ > 0`, `gcd(a,p) ∣ δ`, then for every `x` the least `τ` with
`(x - b - τ a) mod p < δ` exists and `P x = 2` (`τ = 0`), `(τ - 1) mod 2` (`τ > 0`). -/
theorem first_hit_paired {a p δ : Nat} {P : Int → Nat} (hP : Paired a p P) (hp : 0 < p) (hδ : 0 < δ)
    (hq : Nat.gcd a p ∣ δ) (b : Int) (hb : ∀ x, P x = 2 ↔ InRun p b δ x) (x : Int) :
    ∃ τ : Nat, τ < p / Nat.gcd a p ∧ InRun p b δ (x - (τ : Int) * a) ∧
      (∀ t : Nat, t < τ → ¬ InRun p b δ (x - (t : Int) * a)) ∧
      P x = (if τ = 0 then 2 else (τ - 1) % 2) := by
  obtain ⟨t0, ht0b, ht0⟩ := run_meets_orbit a p δ hp hδ hq b x
  have hex : ∃ t : Nat, InRun p b δ (x - (t : Int) * a) := by
    refine ⟨t0, ?_⟩
    unfold InRun
    have : x - (t0 : Int) * a - b = x - b - (t0 : Int) * a := by omega
    rw [this]; exact ht0
  obtain ⟨τ, hτ, hmin⟩ := exists_least _ hex
  have hQ0 : InRun p b δ (x - (t0 : Int) * a) := by
    unfold InRun
    have : x - (t0 : Int) * a - b = x - b - (t0 : Int) * a := by omega
    rw [this]; exact ht0
  have hτle : τ ≤ t0 := by
    by_cases hc : t0 < τ
    · exact absurd hQ0 (hmin t0 hc)
    · omega
  have hτb : τ < p / Nat.gcd a p := by omega
  refine ⟨τ, hτb, hτ, hmin, ?_⟩
  have hy : P (x - (τ : Int) * a) = 2 := (hb _).mpr hτ
  by_cases h0 : τ = 0
  · subst h0
    have e0 : x - ((0 : Nat) : Int) * a = x := by omega
    rw [e0] at hy
    simp [hy]
  · rw [if_neg h0]
    have key := alt_after_two hP hy τ (by omega) (by
      intro i hi hiτ hPi
      have hi2 := (hb _).mp hPi
      have hlt : τ - i < τ := by omega
      apply hmin (τ - i) hlt
      have e : x - ((τ - i : Nat) : Int) * a = x - (τ : Int) * a + (i : Int) * a := by
        have : ((τ - i : Nat) : Int) = (τ : Int) - (i : Int) := by omega
        rw [this, Int.sub_mul]; omega
      rw [e]; exact hi2)
    have e : x - (τ : Int) * a + (τ : Int) * a = x := by omega
    rw [e] at key
    exact key

/-! ### Runs modulo `p` -/

/-- A run whose start differs by a multiple of `p` is the same run. -/
theorem InRun_shift (p : Nat) (b : Int) (δ : Nat) (c : Int) (x : Int) :
    InRun p (b + (p : Int) * c) δ x ↔ InRun p b δ x := by
  unfold InRun
  have e : x - (b + (p : Int) * c) = (x - b) + (p : Int) * (-c) := by
    rw [Int.mul_neg]; omega
  rw [e, Int.add_mul_emod_self_left]

/-- A run that does not wrap (`s + δ ≤ p`): membership in terms of the residue `x mod p`. -/
theorem InRun_nonwrap (p s δ : Nat) (hp : 0 < p) (hs : s + δ ≤ p) (x : Int) :
    InRun p (s : Int) δ x ↔ (s : Int) ≤ x % (p : Int) ∧ x % (p : Int) < (s : Int) + δ := by
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast hp
  have h1 := Int.emod_nonneg x (Int.ne_of_gt hpI)
  have h2 := Int.emod_lt_of_pos x hpI
  have hx := Int.mul_ediv_add_emod x (p : Int)
  have hsI : (s : Int) + δ ≤ (p : Int) := by exact_mod_cast hs
  unfold InRun
  have e : x - (s : Int) = (x % (p : Int) - s) + (p : Int) * (x / (p : Int)) := by omega
  rw [e, Int.add_mul_emod_self_left]
  by_cases hc : (s : Int) ≤ x % (p : Int)
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    constructor
    · intro h; exact ⟨hc, by omega⟩
    · intro h; omega
  · have e2 : (x % (p : Int) - s) = ((x % (p : Int) - s) + (p : Int)) + (p : Int) * (-1) := by
      rw [Int.mul_neg, Int.mul_one]; omega
    rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    constructor
    · intro h; omega
    · intro h; omega

/-- The captured-word step: if `g = P` from `N` and the twos of `P` are the run `[b, b+δ)` modulo `p`
(`δ > 0`, `gcd(a,p) ∣ δ`), then for `n ≥ N`: `g n = 2 ↔ n` in the run, and the first-hit formula. -/
theorem tail_clause {a p δ N : Nat} {P : Int → Nat} {g : Nat → Nat} (hP : Paired a p P) (hp : 0 < p)
    (hδ : 0 < δ) (hq : Nat.gcd a p ∣ δ) (b : Int) (hb : ∀ x, P x = 2 ↔ InRun p b δ x)
    (hcap : ∀ n, N ≤ n → g n = P (n : Int)) :
    (∀ n, N ≤ n → (g n = 2 ↔ ((n : Int) - b) % (p : Int) < (δ : Int))) ∧
    (∀ n, N ≤ n → ∃ τ : Nat, τ < p / Nat.gcd a p ∧
      ((n : Int) - b - (τ : Int) * (a : Int)) % (p : Int) < (δ : Int) ∧
      (∀ t : Nat, t < τ → ¬ (((n : Int) - b - (t : Int) * (a : Int)) % (p : Int) < (δ : Int))) ∧
      g n = (if τ = 0 then 2 else (τ - 1) % 2)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [hcap n hn]; exact hb _
  · obtain ⟨τ, hτb, h1, h2, h3⟩ := first_hit_paired hP hp hδ hq b hb (n : Int)
    refine ⟨τ, hτb, ?_, ?_, ?_⟩
    · unfold InRun at h1
      have e : (n : Int) - (τ : Int) * a - b = (n : Int) - b - (τ : Int) * a := by omega
      rw [e] at h1; exact h1
    · intro t ht
      have := h2 t ht
      unfold InRun at this
      have e : (n : Int) - (t : Int) * a - b = (n : Int) - b - (t : Int) * a := by omega
      rw [e] at this; exact this
    · rw [hcap n hn]; exact h3

end WS2Full.Hand
