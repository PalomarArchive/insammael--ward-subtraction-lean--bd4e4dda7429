module

public import WS2Full.Slices
public import WS2Full.Distance
public import WS2Full.Choice
public import WS2Full.ZeroPositions

@[expose] public section

/-! Single entry point for the numbered Theorems and Corollaries of IJGT.
The individual propositions below contain the types, not proof placeholders. -/
namespace WS2Full.Paper
open WS2Full.Hand

def Main11 : Prop :=
  ∀ a p : Nat, 1 ≤ a → 2 * a < p →
    (0 < mainDist a p → 0 < mainE a p →
      IsLeastPreperiod (grundy (S a p)) (mainN a p) ∧
      IsLeastEventualPeriod (grundy (S a p)) (mainPmin a p) ∧
      IsLeastPreperiod (fun n => grundy (S a p) n % 2) (mainN a p - mainC a p) ∧
      (∀ t, (∃ N', PeriodicFrom (grundy (S a p)) N' t) ↔
        (∃ N', PeriodicFrom (fun n => grundy (S a p) n % 2) N' t)) ∧
      (mainDelta a p = 0 → ∀ n, mainN a p ≤ n →
        grundy (S a p) n = (n / mainQ a p) % 2) ∧
      (0 < mainDelta a p →
        (∀ n, mainN a p ≤ n → (grundy (S a p) n = 2 ↔
          ((n : Int) - (mainPhase a p : Int)) % (p : Int) < (mainDelta a p : Int))) ∧
        (∀ n, mainN a p ≤ n → ∃ τ : Nat,
          ((n : Int) - (mainPhase a p : Int) - (τ : Int) * (a : Int)) % (p : Int) <
            (mainDelta a p : Int) ∧
          (∀ t : Nat, t < τ → ¬ (((n : Int) - (mainPhase a p : Int) - (t : Int) * (a : Int)) %
            (p : Int) < (mainDelta a p : Int))) ∧
          grundy (S a p) n = (if τ = 0 then 2 else (τ - 1) % 2)))) ∧
    (mainE a p = 0 →
      (∀ n, grundy (S a p) n = prefixPeriodic [] (kWord a) n) ∧
      IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (2 * a)) ∧
    (mainDist a p = 0 →
      (∀ n, grundy (S a p) n = prefixPeriodic [] (mainPureWord a) n) ∧
      IsLeastPreperiod (grundy (S a p)) 0 ∧
      IsLeastEventualPeriod (grundy (S a p)) (8 * a))

def Choice12 : Prop :=
  ∀ (p : Nat),
  p % 2 = 0 →
    (∀ (a : Nat),
        3 ≤ a →
          2 * a < p →
            a.gcd p = 1 →
              Candidate a p 2 ∧
                Candidate a p p ∧
                  0 < onset a p ∧
                    IsLeastPreperiod (grundy (S a p)) (onset a p) ∧
                      ∀ (t : Nat), IsLeastEventualPeriod (grundy (S a p)) t ↔ t = if dist3 a p = 1 then 2 else p) ∧
      ∀ (a b : Nat),
        3 ≤ a →
          2 * a < p →
            a.gcd p = 1 →
              3 ≤ b →
                2 * b < p →
                  b.gcd p = 1 →
                    IsLeastEventualPeriod (grundy (S a p)) 2 → IsLeastEventualPeriod (grundy (S b p)) 2 → a = b

def Capture22 : Prop :=
  ∀ (S : List Nat) (a p N K Mp Mm : Nat) (P : Int → Nat),
  0 < a →
    2 * a < p →
      a ∈ S →
        (∀ (s : Nat), s ∈ S → a ≤ s) →
          (∀ (s : Nat), s ∈ S → s % p = a ∨ s % p = p - a) →
            (∀ (s : Nat), s ∈ S → s % p = a → s ≤ Mp) →
              (∀ (s : Nat), s ∈ S → s % p = p - a → s ≤ Mm) →
                Paired a p P →
                  N + a ≤ K →
                    (∀ (n : Nat), N ≤ n → n < K → grundy S n = P ↑n) →
                      (∀ (y : Nat), K - Mp ≤ y → y < N → P (↑y + ↑a) = 0 ∨ P (↑y + ↑a) = 2 → grundy S y ≠ P (↑y + ↑a)) →
                        (∀ (y : Nat), K - Mm ≤ y → y < N → ¬(grundy S y = 0 ↔ P ↑y = 0) → P (↑y - ↑a) = 1) →
                          (∀ (n : Nat), K ≤ n → P ↑n = 2 → ∃ s, s ∈ S ∧ s % p = p - a ∧ s ≤ n) →
                            ∀ (n : Nat), N ≤ n → grundy S n = P ↑n

/-- Change of variables covers the entire near range, without a gcd restriction. -/
def Coordinates41 : Prop :=
  ∀ (a d : Nat), 0 < d → d < a → ∃ k h, ParH k h d ∧ a = aOf k h d ∧
    k = (a-1)/d ∧ pOf true k h d = 3*a-d ∧ pOf false k h d = 3*a+d

theorem coordinates : Coordinates41 := by
  intro a d hd ha
  let k := (a-1)/d
  let h := (a-1)%d+1
  have hk : 0 < k := Nat.div_pos (by omega) hd
  have hm := Nat.mod_lt (a-1) hd
  have eq := Nat.div_add_mod (a-1) d
  rw [Nat.mul_comm d] at eq
  have heq : a = aOf k h d := by unfold aOf k h; omega
  refine ⟨k,h,⟨hk,by unfold h; omega,by unfold h; omega⟩,heq,rfl,?_,?_⟩
  all_goals simp only [pOf, Wof, ← heq, if_true, Bool.false_eq_true, if_false]; omega

def Recurrence41 : Prop :=
  ∀ {neg : Bool} {k h d : Nat}, ParH k h d → ∀ c : Cell, Phys neg k h d c →
    c.i ≤ 2*k+1 → phi neg k h d c = mex (optList neg k h d c)

def Prefix41 : Prop :=
  ∀ {neg : Bool} {k h d : Nat},
  ParH k h d → ∀ (n : Nat), n < (2 * k + 2) * Wof neg k h d → grundy (S (aOf k h d) (pOf neg k h d)) n = Phi neg k h d n

def Zero53 : Prop :=
  ∀ a p : Nat, 1 ≤ a → 2 * a < p →
    (0 < mainDist a p → 0 < mainE a p →
      IsLeastPreperiod (zeroInd a p) (mainN a p - a) ∧
      IsLeastEventualPeriod (zeroInd a p) (mainPmin a p)) ∧
    (mainE a p = 0 →
      IsLeastPreperiod (zeroInd a p) 0 ∧
      IsLeastEventualPeriod (zeroInd a p) (2 * a)) ∧
    (mainDist a p = 0 →
      IsLeastPreperiod (zeroInd a p) 0 ∧
      IsLeastEventualPeriod (zeroInd a p) (8 * a))

def Parity24 : Prop :=
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P →
    ∀ (x : Nat),
      M + (2 * p - a) ≤ x →
        x < M + (2 * p - a) + a →
          (grundy (S a p) x ≠ P ↑x ↔ Danger a p M P (x - (2 * p - a))) ∧
            (Danger a p M P (x - (2 * p - a)) → grundy (S a p) x = 0 ∧ P ↑x = 2)) ∧
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P → ((∀ (n : Nat), M + (2 * p - a) ≤ n → grundy (S a p) n = P ↑n) ↔ ∀ (y : Nat), ¬Danger a p M P y)) ∧
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P →
    (∀ (y : Nat), M ≤ y → y < M + a → (grundy (S a p) y = 0 ↔ P ↑y = 0)) →
      ∀ (n : Nat), M + (2 * p - a) ≤ n → grundy (S a p) n = P ↑n) ∧
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P →
    (∀ (n : Nat), M + (2 * p - a) ≤ n → grundy (S a p) n = P ↑n) → ∀ (n : Nat), M ≤ n → grundy (S a p) n % 2 = P ↑n % 2) ∧
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P →
    (∀ (n : Nat), M + (2 * p - a) ≤ n → grundy (S a p) n = P ↑n) →
      ∀ (t : Nat), (∃ N', PeriodicFrom (grundy (S a p)) N' t) ↔ ∃ N', PeriodicFrom (fun n => grundy (S a p) n % 2) N' t) ∧
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P →
    0 < M →
      grundy (S a p) (M - 1) = 1 →
        P ↑(M - 1) % 2 = 0 → grundy (S a p) (M + (2 * p - a) - 1) = 3 ∧ P ↑(M + (2 * p - a) - 1) = 1) ∧
  (∀ {a p M : Nat} {P : Int → Nat},
  ParityHyp a p M P →
    (∀ (n : Nat), M + (2 * p - a) ≤ n → grundy (S a p) n = P ↑n) →
      0 < M →
        grundy (S a p) (M - 1) = 1 →
          P ↑(M - 1) % 2 = 0 →
            IsLeastPreperiod (grundy (S a p)) (M + (2 * p - a)) ∧ IsLeastPreperiod (fun n => grundy (S a p) n % 2) M)

/-- Strict bound, optimality, complete spectrum and exact positive-limit criterion.
A zero limit is characterized too. An arbitrary real is represented by a rational
Cauchy sequence. Equality of representatives as real numbers is Near. -/
def Limits55 : Prop :=
  (∀ a p, Valid a p →
    IsLeastPreperiod (grundy (S a p)) (onset a p) ∧
    25 * onset a p < 8 * (largest a p * largest a p)) ∧
  (∀ b : Rat, b < 8 / 25 → ∀ K : Nat,
    ∃ a p, Valid a p ∧ Nat.gcd a p = 1 ∧ 0 < onset a p ∧
      K ≤ largest a p ∧ b < ratio a p) ∧
  (∀ flag L, Cauchy L → (Attained flag L ↔ Listed L)) ∧
  (∀ a p, Path a p →
    (Near (values a p) (constQ 0) ↔ Escapes (distances a p)) ∧
    (∀ j, 0 < j → (Near (values a p) (constQ (level j)) ↔
      EventuallyEq (distances a p) j)))

theorem ws2_limits : Limits55 :=
  ⟨fun a p h => ⟨onset_least a p h, sharp a p h⟩, optimal,
    spectrum approx, fun _ _ h => path_limits approx h⟩

def Distance11 : Prop :=
  ∀ a p, 0 < mainDist a p → 0 < mainE a p →
    1 ≤ mainH a p ∧ mainH a p ≤ mainDist a p ∧
    NearestEven (mainE a p) (mainDist a p) (mainDelta a p)

/-- All three Theorems and all six Corollaries. Intermediate propositions
and lemmas are not asserted as a line-by-line formalization. -/
def PaperResults : Prop :=
  Main11 ∧ Distance11 ∧ Choice12 ∧ Capture22 ∧ Parity24 ∧
  Coordinates41 ∧ Recurrence41 ∧ Prefix41 ∧ Zero53 ∧
  SlicesAll ∧ (∀ plus, Near (values (fun n => n+2) (edgeP plus)) (constQ (8/25))) ∧
  Limits55 ∧ Estimate ∧ WardCaseIIStatement

theorem ws2_paper : PaperResults :=
  ⟨ws2_main_theorem, ws2_distance, ws2_choice, congruence_capture,
    ⟨@seed_description, @parity_capture_iff, @capture_of_zero_sets, @parity_tail,
      @same_eventual_periods, @marker, @least_preperiods⟩,
    coordinates, @phi_mex, @prefix_theorem, ws2_zero_positions, ws2_slices, ws2_edge_limit,
    ws2_limits, approx, Hand.ward_case_II_unified⟩

end WS2Full.Paper
