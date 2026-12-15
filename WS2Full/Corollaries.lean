module

public import WS2Full.Spec
public import WS2Full.Basic

@[expose] public section

/-!
# Corollary-level statements (Proposition 1.3, Corollaries 1.4, 1.5, 1.6, reparametrization)
-/

namespace WS2Full

/-! ## Trichotomy -/

theorem cor_gcd_three (a : Nat) : Nat.gcd a (3 * a) = a := by
  have := Nat.gcd_mul_right 1 a 3
  rw [Nat.one_mul] at this
  rw [this]; simp

theorem trichotomy_proof : TrichotomyStatement := by
  intro a p ha h2 hg
  unfold OutBandCond InBandCond dist3
  have key : p = 3 * a → a = 1 := by
    intro hp
    subst hp
    rw [cor_gcd_three] at hg
    exact hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hp : p = 3 * a
    · exact Or.inr (Or.inr ⟨key hp, by have := key hp; omega⟩)
    · omega
  · omega
  · omega
  · omega

/-! ## Reparametrization -/

theorem cor_gcd_d (a d p : Nat) (hg : Nat.gcd a p = 1)
    (hp : p = 3 * a - d ∨ p = 3 * a + d) (hd : d ≤ 3 * a) : Nat.gcd a d = 1 := by
  have h1 : Nat.gcd a d ∣ a := Nat.gcd_dvd_left a d
  have h2 : Nat.gcd a d ∣ d := Nat.gcd_dvd_right a d
  have h3 : Nat.gcd a d ∣ 3 * a := Nat.dvd_mul_left_of_dvd h1 3
  have h4 : Nat.gcd a d ∣ p := by
    rcases hp with hp | hp
    · rw [hp]; exact Nat.dvd_sub h3 h2
    · rw [hp]; exact Nat.dvd_add h3 h2
  have h5 : Nat.gcd a d ∣ Nat.gcd a p := Nat.dvd_gcd h1 h4
  rw [hg] at h5
  exact Nat.dvd_one.mp h5

theorem inband_reparam_proof : InbandReparamStatement := by
  intro a p ha h2 hg
  unfold InBandCond dist3
  constructor
  · intro h
    refine ⟨Int.natAbs ((p : Int) - 3 * (a : Int)), ⟨⟨by omega, by omega, ?_⟩, by omega⟩⟩
    have hp : p = 3 * a - Int.natAbs ((p : Int) - 3 * (a : Int)) ∨
        p = 3 * a + Int.natAbs ((p : Int) - 3 * (a : Int)) := by omega
    exact cor_gcd_d a _ p hg hp (by omega)
  · rintro ⟨d, ⟨hd0, hd2, _⟩, hp | hp⟩ <;> omega


/-! ## Additive point -/

theorem cor_mex_of (xs : List Nat) (v : Nat) (h1 : v ∉ xs) (h2 : ∀ k, k < v → k ∈ xs) :
    mex xs = v := by
  rcases Nat.lt_trichotomy (mex xs) v with h | h | h
  · exact absurd (h2 _ h) (mex_not_mem xs)
  · exact h
  · exact absurd (mem_of_lt_mex xs h) h1

def cor_F (n : Nat) : Nat := wordGet [0, 1, 0, 1, 2, 3, 2, 3] (n % 8)

theorem cor_w_key (r : Nat) (hr : r < 8) :
    wordGet [0, 1, 0, 1, 2, 3, 2, 3] r =
      mex [wordGet [0, 1, 0, 1, 2, 3, 2, 3] ((r + 7) % 8),
           wordGet [0, 1, 0, 1, 2, 3, 2, 3] ((r + 4) % 8),
           wordGet [0, 1, 0, 1, 2, 3, 2, 3] ((r + 3) % 8)] := by
  have h8 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h <;> subst h
  all_goals
    symm
    apply cor_mex_of
    · simp [wordGet]
    · intro k hk
      revert k
      simp only [wordGet]
      decide

theorem cor_F_rec (n : Nat) (hn : 5 ≤ n) :
    cor_F n = mex [cor_F (n - 1), cor_F (n - 4), cor_F (n - 5)] := by
  have e1 : (n - 1) % 8 = (n % 8 + 7) % 8 := by omega
  have e4 : (n - 4) % 8 = (n % 8 + 4) % 8 := by omega
  have e5 : (n - 5) % 8 = (n % 8 + 3) % 8 := by omega
  simp only [cor_F, e1, e4, e5]
  exact cor_w_key (n % 8) (by omega)

theorem cor_F0 : cor_F 0 = 0 := by decide
theorem cor_F1 : cor_F 1 = 1 := by decide
theorem cor_F2 : cor_F 2 = 0 := by decide
theorem cor_F3 : cor_F 3 = 1 := by decide
theorem cor_F4 : cor_F 4 = 2 := by decide

theorem cor_F_ok (n : Nat) : LocalOK3 1 3 cor_F n := by
  right
  by_cases hn : 5 ≤ n
  · have := cor_F_rec n hn
    rw [this]
    unfold opts3
    have e1 : (1 ≤ n) = True := by simp; omega
    have e2 : (1 + 3 ≤ n) = True := by simp; omega
    have e3 : (2 * 3 - 1 ≤ n) = True := by simp; omega
    simp only [e1, e2, e3, if_true]
    have e4 : 1 + 3 = 4 := rfl
    have e5 : 2 * 3 - 1 = 5 := rfl
    simp only [e4, e5]
    rfl
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h
    · symm; apply cor_mex_of <;> simp [opts3, cor_F, wordGet]
    all_goals
      symm
      apply cor_mex_of
      · simp [opts3, cor_F0, cor_F1, cor_F2, cor_F3, cor_F4]
      · intro k hk
        simp [opts3, cor_F0, cor_F1, cor_F2, cor_F3, cor_F4] at hk ⊢
        try omega


theorem cor_g13 : ∀ n, grundy (S 1 3) n = cor_F n :=
  fun n => (eq_grundy_S_all 1 3 (by omega) (by omega) cor_F cor_F_ok n).symm

theorem cor_F_add8 (n : Nat) : cor_F (n + 8) = cor_F n := by
  have : (n + 8) % 8 = n % 8 := by omega
  simp only [cor_F, this]

theorem additive_point_proof : AdditivePointStatement := by
  have hfun : grundy (S 1 3) = cor_F := funext cor_g13
  refine ⟨by simp [S], ?_, ?_, ?_⟩
  · intro n
    rw [cor_g13 n]
    simp [prefixPeriodic, cor_F]
  · rw [hfun]
    refine ⟨⟨0, by omega, fun n _ => cor_F_add8 n⟩, ?_⟩
    intro t N ⟨ht, h⟩
    by_cases h8 : 8 ≤ t
    · exact h8
    · exfalso
      have hv : ∀ n, ∀ c1 c2, (n + t) % 8 = c1 → n % 8 = c2 →
          cor_F (n + t) = wordGet [0, 1, 0, 1, 2, 3, 2, 3] c1 ∧
            cor_F n = wordGet [0, 1, 0, 1, 2, 3, 2, 3] c2 := by
        intro n c1 c2 e1 e2
        constructor
        · simp only [cor_F, e1]
        · simp only [cor_F, e2]
      have ht' : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := h (8 * N) (by omega)
        have ⟨a, b⟩ := hv (8 * N) 1 0 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
      · have := h (8 * N + 2) (by omega)
        have ⟨a, b⟩ := hv (8 * N + 2) 4 2 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
      · have := h (8 * N) (by omega)
        have ⟨a, b⟩ := hv (8 * N) 3 0 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
      · have := h (8 * N) (by omega)
        have ⟨a, b⟩ := hv (8 * N) 4 0 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
      · have := h (8 * N) (by omega)
        have ⟨a, b⟩ := hv (8 * N) 5 0 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
      · have := h (8 * N) (by omega)
        have ⟨a, b⟩ := hv (8 * N) 6 0 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
      · have := h (8 * N) (by omega)
        have ⟨a, b⟩ := hv (8 * N) 7 0 (by omega) (by omega)
        rw [a, b] at this; revert this; decide
  · rw [hfun]
    exact ⟨⟨8, by omega, fun n _ => cor_F_add8 n⟩, fun M t _ => Nat.zero_le _⟩


/-! ## Divisor scaling -/

theorem cor_S_scale (e a0 p0 : Nat) (h : a0 ≤ 2 * p0) :
    S (e * a0) (e * p0) = (S a0 p0).map (e * ·) := by
  have h1 : 2 * (e * p0) - e * a0 = e * (2 * p0 - a0) := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm 2 e, Nat.mul_assoc]
  simp only [S, List.map, h1, Nat.mul_add]

theorem cor_pos_S (a0 p0 : Nat) (h1 : 0 < a0) (h2 : 2 * a0 < p0) : ∀ s ∈ S a0 p0, 0 < s := by
  intro s hs
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hs
  omega

theorem divisor_scaling_proof : ScalingStatement := by
  intro a p ha h2
  have hepos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨a0, ha0⟩ := Nat.gcd_dvd_left a p
  obtain ⟨p0, hp0⟩ := Nat.gcd_dvd_right a p
  dsimp only
  generalize Nat.gcd a p = e at *
  subst ha0 hp0
  rw [Nat.mul_div_cancel_left _ hepos, Nat.mul_div_cancel_left _ hepos]
  have h0 : 0 < a0 := by
    rcases Nat.eq_zero_or_pos a0 with h | h
    · subst h; simp at ha
    · exact h
  have h3 : 2 * a0 < p0 := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    rw [← Nat.mul_assoc, Nat.mul_comm e 2, Nat.mul_assoc]
    exact h2
  have hS := cor_S_scale e a0 p0 (by omega)
  have hpos := cor_pos_S a0 p0 h0 h3
  have hne : S a0 p0 ≠ [] := by simp [S]
  have hsc := scale_least (S a0 p0) e hepos hpos hne
  rw [hS]
  refine ⟨fun n => grundy_scale _ e hepos hpos n, hsc.1, hsc.2⟩


/-! ## d = 1 slices -/

theorem cor_inK1 (a : Nat) : inK a 1 = a - 1 := by simp [inK]

theorem cor_inH1 (a : Nat) (ha : 1 ≤ a) : inH a 1 = 1 := by
  simp [inH, cor_inK1]; omega

theorem cor_inDelta1 (a : Nat) (ha : 1 ≤ a) :
    inDelta a 1 = if (a - 1) % 2 = 1 then 1 else 0 := by
  unfold inDelta
  rw [cor_inK1, cor_inH1 a ha]

theorem cor_poly1 (b : Nat) :
    4 * (b + 3 - 1) * (2 * (b + 3) - 1) = 8 * (b + 3) * (b + 3) - 12 * (b + 3) + 4 := by
  have e1 : b + 3 - 1 = b + 2 := by omega
  have e2 : 2 * (b + 3) - 1 = 2 * b + 5 := by omega
  have e3 : 8 * (b + 3) * (b + 3) = 8 * (b * b) + 48 * b + 72 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
  have k : b * (2 * b) = 2 * (b * b) := Nat.mul_left_comm b 2 b
  have e4 : 4 * (b + 2) * (2 * b + 5) = 8 * (b * b) + 36 * b + 40 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
  rw [e1, e2, e3, e4]; omega


theorem cor_Nminus1 (a : Nat) (h : 3 ≤ a) : inNminus a 1 = 4 * (a - 1) * (2 * a - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  unfold inNminus
  rw [cor_inK1, cor_inH1 _ (by omega)]
  have e1 : b + 3 - 1 = b + 2 := by omega
  have e2 : 2 * (b + 2) - 1 = 2 * b + 3 := by omega
  have e3 : 4 * (b + 3) - 1 = 4 * b + 11 := by omega
  have e4 : 2 * (b + 3) - 1 = 2 * b + 5 := by omega
  rw [e1, e2, e3, e4]
  have k : b * (2 * b) = 2 * (b * b) := Nat.mul_left_comm b 2 b
  have k2 : b * (4 * b) = 4 * (b * b) := Nat.mul_left_comm b 4 b
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem cor_Nplus1 (a : Nat) (h : 3 ≤ a) : inNplus a 1 = 8 * a * a - 7 * a - 3 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  unfold inNplus
  rw [cor_inK1]
  have e1 : b + 3 - 1 = b + 2 := by omega
  have e2 : 2 * (b + 2) - 1 = 2 * b + 3 := by omega
  rw [e1, e2]
  have k : b * (2 * b) = 2 * (b * b) := Nat.mul_left_comm b 2 b
  have k2 : b * (4 * b) = 4 * (b * b) := Nat.mul_left_comm b 4 b
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  omega

theorem cor_poly2 (a : Nat) (h : 3 ≤ a) :
    4 * (a - 1) * (2 * a - 1) = 8 * a * a - 12 * a + 4 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 3 := ⟨a - 3, by omega⟩
  exact cor_poly1 b

theorem d1_slices_of (h : InbandStatement) : D1SlicesStatement := by
  intro a ha
  have hyp : InbandHyp a 1 := ⟨by omega, by omega, Nat.gcd_one_right a⟩
  obtain ⟨_, hm, hp⟩ := h a 1 hyp
  obtain ⟨hm1, hm2, hm3⟩ := hm
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have nm := cor_Nminus1 a ha
  have np := cor_Nplus1 a ha
  rw [nm] at hm1 hm3
  rw [np] at hp1 hp3
  rw [cor_inDelta1 a (by omega)] at hm2 hm3 hp2 hp3
  refine ⟨cor_poly2 a ha, hm1, hp1, ?_, ?_⟩
  · intro hev
    have : (a - 1) % 2 = 1 := by omega
    simp only [this, if_true, show 0 < 1 from Nat.one_pos] at hm2 hp2
    exact ⟨hm2, hp2⟩
  · intro hodd
    have : ¬ (a - 1) % 2 = 1 := by omega
    simp only [this, if_false, show ¬ (0 < 0) from Nat.lt_irrefl 0] at hm2 hp2 hm3 hp3
    have h3m := hm3 trivial
    have h3p := hp3 trivial
    refine ⟨hm2, hp2, ?_, ?_⟩
    · rw [← cor_poly2 a ha]; exact h3m.2.2.2.2
    · exact h3p.2.2.2.2


/-! ## Ward Case II -/

theorem cor_period_primitive (h1 : OutbandStatement) (h2 : InbandStatement) (a0 p0 : Nat)
    (ha : 1 ≤ a0) (hp : 2 * a0 < p0) (hg : Nat.gcd a0 p0 = 1) (hne : p0 ≠ 3 * a0) :
    ∃ P0, IsLeastEventualPeriod (grundy (S a0 p0)) P0 ∧
      (P0 = p0 ∨ (P0 = 2 ∧ p0 % 2 = 0)) := by
  obtain ⟨hout | hin | ⟨hb1, hb2⟩, _, _, _⟩ := trichotomy_proof a0 p0 ha hp hg
  · have hc := h1 a0 p0 ⟨ha, hp, hg, hout⟩
    unfold OutbandConclusion at hc
    obtain ⟨_, _, _, _, hpos, hzero⟩ := hc
    rcases Nat.eq_zero_or_pos (p0 % (2 * a0)) with hr | hr
    · obtain ⟨_, hev, _, hper, _⟩ := hzero hr
      exact ⟨2, hper, Or.inr ⟨rfl, hev⟩⟩
    · exact ⟨p0, (hpos hr).1, Or.inl rfl⟩
  · obtain ⟨d, hd, hpd⟩ := (inband_reparam_proof a0 p0 ha hp hg).1 hin
    obtain ⟨_, hm, hpl⟩ := h2 a0 d hd
    have hd1 := hd
    obtain ⟨hd0, hd2, _⟩ := hd1
    rcases hpd with hpd | hpd
    · obtain ⟨_, hper, hz⟩ := hm
      rw [← hpd] at hper
      by_cases hdel : 0 < inDelta a0 d
      · rw [if_pos hdel] at hper
        exact ⟨p0, hper, Or.inl rfl⟩
      · rw [if_neg hdel] at hper
        have hdz : inDelta a0 d = 0 := by omega
        obtain ⟨hd1', _, _, hodd, _⟩ := hz hdz
        refine ⟨2, hper, Or.inr ⟨rfl, ?_⟩⟩
        omega
    · obtain ⟨_, hper, hz⟩ := hpl
      rw [← hpd] at hper
      by_cases hdel : 0 < inDelta a0 d
      · rw [if_pos hdel] at hper
        exact ⟨p0, hper, Or.inl rfl⟩
      · rw [if_neg hdel] at hper
        have hdz : inDelta a0 d = 0 := by omega
        obtain ⟨hd1', _, _, hodd, _⟩ := hz hdz
        refine ⟨2, hper, Or.inr ⟨rfl, ?_⟩⟩
        omega
  · exact absurd (by subst hb1; subst hb2; rfl) hne


theorem cor_pairSums (a p : Nat) (h : a ≤ 2 * p) :
    pairSums a p = [2 * a + p, 2 * p, 3 * p] := by
  unfold pairSums
  have e0 : a + (a + p) = 2 * a + p := by omega
  have e1 : a + (2 * p - a) = 2 * p := by omega
  have e2 : a + p + (2 * p - a) = 3 * p := by omega
  rw [e0, e1, e2]

theorem cor_gcd_2p_3p (p : Nat) : Nat.gcd (2 * p) (3 * p) = p := by
  have := Nat.gcd_mul_right 2 p 3
  rw [this]
  have : Nat.gcd 2 3 = 1 := by decide
  rw [this, Nat.one_mul]

theorem cor_gcdA (a p : Nat) (ha : 0 < a) (h : 2 * a < p) :
    p = gcdList ((pairSums a p).filter fun u => decide (p ∣ u)) := by
  rw [cor_pairSums a p (by omega)]
  have hn : ¬ p ∣ 2 * a + p := by
    intro hd
    have h1 : p ∣ 2 * a + p - p := Nat.dvd_sub hd (Nat.dvd_refl p)
    have h2 : 2 * a + p - p = 2 * a := by omega
    rw [h2] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  have e1 : decide (p ∣ 2 * a + p) = false := decide_eq_false hn
  have e2 : decide (p ∣ 2 * p) = true := decide_eq_true (Nat.dvd_mul_left p 2)
  have e3 : decide (p ∣ 3 * p) = true := decide_eq_true (Nat.dvd_mul_left p 3)
  simp only [List.filter_cons, e1, e2, e3, gcdList]
  simp [cor_gcd_2p_3p]

theorem cor_gcdB (e a0 p0 : Nat) (hcop : Nat.gcd a0 p0 = 1) (hev : p0 % 2 = 0)
    (hle : e * a0 ≤ 2 * (e * p0)) :
    2 * e = gcdList ((pairSums (e * a0) (e * p0)).filter fun u => decide (2 * e ∣ u)) := by
  obtain ⟨q, hq⟩ : ∃ q, p0 = 2 * q := ⟨p0 / 2, by omega⟩
  subst hq
  have hb : 2 * e ∣ e * (2 * q) := ⟨q, by rw [Nat.mul_left_comm, ← Nat.mul_assoc]⟩
  have hx : 2 * e ∣ 2 * (e * a0) + e * (2 * q) :=
    Nat.dvd_add ⟨a0, (Nat.mul_assoc 2 e a0).symm⟩ hb
  have hy : 2 * e ∣ 2 * (e * (2 * q)) := Nat.dvd_mul_left_of_dvd hb 2
  have hz : 2 * e ∣ 3 * (e * (2 * q)) := Nat.dvd_mul_left_of_dvd hb 3
  have hq1 : Nat.gcd a0 q = 1 := by
    have h1 : Nat.gcd a0 q ∣ a0 := Nat.gcd_dvd_left a0 q
    have h2 : Nat.gcd a0 q ∣ 2 * q := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right a0 q) 2
    have h3 := Nat.dvd_gcd h1 h2
    rw [hcop] at h3
    exact Nat.dvd_one.mp h3
  rw [cor_pairSums _ _ hle]
  have d1 : decide (2 * e ∣ 2 * (e * a0) + e * (2 * q)) = true := decide_eq_true hx
  have d2 : decide (2 * e ∣ 2 * (e * (2 * q))) = true := decide_eq_true hy
  have d3 : decide (2 * e ∣ 3 * (e * (2 * q))) = true := decide_eq_true hz
  simp only [List.filter_cons, d1, d2, d3, gcdList]
  simp only [List.filter_nil, List.foldr, Nat.gcd_zero_right, if_true]
  rw [cor_gcd_2p_3p, Nat.gcd_add_self_left, Nat.mul_left_comm 2 e a0, Nat.gcd_mul_left,
    Nat.gcd_mul_left, hq1]
  omega


theorem ward_of (h1 : OutbandStatement) (h2 : InbandStatement) : WardCaseIIStatement := by
  intro a p ha h2a hp3
  have hsc := divisor_scaling_proof a p ha h2a
  obtain ⟨_, _, hper⟩ := hsc
  have hepos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_left _ ha
  have hcop : Nat.gcd (a / Nat.gcd a p) (p / Nat.gcd a p) = 1 :=
    Nat.coprime_div_gcd_div_gcd hepos
  obtain ⟨a0, ha0⟩ := Nat.gcd_dvd_left a p
  obtain ⟨p0, hp0⟩ := Nat.gcd_dvd_right a p
  generalize Nat.gcd a p = e at *
  subst ha0 hp0
  rw [Nat.mul_div_cancel_left _ hepos, Nat.mul_div_cancel_left _ hepos] at hcop hper
  have h0 : 0 < a0 := by
    rcases Nat.eq_zero_or_pos a0 with h | h
    · subst h; simp at ha
    · exact h
  have h3 : 2 * a0 < p0 := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    rw [← Nat.mul_assoc, Nat.mul_comm e 2, Nat.mul_assoc]
    exact h2a
  have hne : p0 ≠ 3 * a0 := by
    intro h
    apply hp3
    rw [h, Nat.mul_left_comm]
  obtain ⟨P0, hP0, hcase⟩ := cor_period_primitive h1 h2 a0 p0 h0 h3 hcop hne
  have hP := hper P0 hP0
  refine ⟨⟨e * P0, hP⟩, ?_⟩
  intro P hPP
  have hu := leastEventualPeriod_unique hPP hP
  subst hu
  have hle : e * a0 ≤ 2 * (e * p0) := by
    have : e * a0 ≤ e * p0 := Nat.mul_le_mul_left e (by omega)
    omega
  rcases hcase with hc | ⟨hc, hev⟩
  · subst hc
    exact cor_gcdA (e * a0) (e * P0) (Nat.mul_pos hepos h0) h2a
  · subst hc
    rw [Nat.mul_comm e 2]
    exact cor_gcdB e a0 p0 hcop hev hle

end WS2Full
