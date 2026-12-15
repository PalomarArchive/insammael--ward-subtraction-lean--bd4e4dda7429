module

public import WS2Full.Asymptotic
public import WS2Full.Examples

@[expose] public section

namespace WS2Full.Paper

/-- A path is an arbitrary sequence of admissible games with c tending to infinity. -/
def Path (a p : Nat → Nat) : Prop :=
  (∀ n, Valid (a n) (p n)) ∧ Grows (fun n => largest (a n) (p n))

def values (a p : Nat → Nat) : Seq := fun n => ratio (a n) (p n)
def distances (a p : Nat → Nat) : Nat → Nat := fun n => uD (a n) (p n)

/-- With primitivePositive=true every term must be coprime and have positive onset. -/
def Attained (primitivePositive : Bool) (L : Seq) : Prop :=
  ∃ a p, Path a p ∧
    (primitivePositive = true → ∀ n, Nat.gcd (a n) (p n) = 1 ∧ 0 < onset (a n) (p n)) ∧
    Near (values a p) L

def Listed (L : Seq) : Prop :=
  Near L (constQ 0) ∨ ∃ j, 0 < j ∧ Near L (constQ (level j))

theorem path_limits (hB : Estimate) {a p : Nat → Nat} (h : Path a p) :
    (Near (values a p) (constQ 0) ↔ Escapes (distances a p)) ∧
    (∀ j, 0 < j → (Near (values a p) (constQ (level j)) ↔
      EventuallyEq (distances a p) j)) := by
  have hm := ratio_near hB a p h.1 h.2
  have transfer : ∀ x, Near (values a p) x ↔ Near (fun n => level (distances a p n)) x :=
    fun _ => ⟨fun H => hm.symm.trans H, fun H => hm.trans H⟩
  exact ⟨(transfer _).trans (zero_iff _),fun j hj => (transfer _).trans (fixed_iff _ j hj)⟩

theorem every_limit (hB : Estimate) {a p : Nat → Nat} (h : Path a p)
    {L : Seq} (hl : Cauchy L) (hc : Near (values a p) L) : Listed L := by
  have hm := ratio_near hB a p h.1 h.2
  have h' := hm.symm.trans hc
  rcases cauchy_cases (distances a p) (h'.cauchy hl) with he | ⟨j,hj,hfix⟩
  · exact Or.inl (h'.symm.trans (escapes_limit he))
  · exact Or.inr ⟨j,hj,h'.symm.trans ((fixed_iff _ j hj).mpr hfix)⟩

/-- Each listed value is attained along a full sequence, not just at one large game. -/
theorem attain_level (hB : Estimate) (j : Nat) (flag : Bool) :
    Attained flag (constQ (level j)) := by
  let R := fun n a p => Valid a p ∧ Nat.gcd a p = 1 ∧ 0 < onset a p ∧
    n ≤ largest a p ∧ (if j = 0 then n ≤ uD a p else uD a p = j)
  have h : ∀ n, ∃ a p, R n a p := by
    intro n
    by_cases hj : j = 0
    · simpa only [R,if_pos hj] using realizeZero n
    · simpa only [R,if_neg hj] using realize j n (by omega)
  let a n := Classical.choose (h n)
  let p n := Classical.choose (Classical.choose_spec (h n))
  have h' : ∀ n, R n (a n) (p n) :=
    fun n => Classical.choose_spec (Classical.choose_spec (h n))
  have grow : Path a p := by
    refine ⟨fun n => (h' n).1, fun k => ⟨k,fun n hn => ?_⟩⟩
    exact Nat.le_trans hn (h' n).2.2.2.1
  refine ⟨a,p,grow,fun _ n => ⟨(h' n).2.1,(h' n).2.2.1⟩,?_⟩
  by_cases hj : j = 0
  · rw [hj,level_zero,(path_limits hB grow).1]
    refine fun k => ⟨k,fun n hn => Or.inr (Nat.le_trans hn ?_)⟩
    exact (if_pos hj).mp (h' n).2.2.2.2
  · apply ((path_limits hB grow).2 j (by omega)).mpr
    exact ⟨0,fun n _ => (if_neg hj).mp (h' n).2.2.2.2⟩

theorem spectrum (hB : Estimate) (flag : Bool) (L : Seq) (hl : Cauchy L) :
    Attained flag L ↔ Listed L := by
  constructor
  · rintro ⟨a,p,h,_,hc⟩
    exact every_limit hB h hl hc
  · intro H
    have hx : ∃ j, Near L (constQ (level j)) := by
      rcases H with h | ⟨j,_,h⟩
      · exact ⟨0,by rw [level_zero]; exact h⟩
      · exact ⟨j,h⟩
    obtain ⟨j,hj⟩ := hx
    obtain ⟨a,p,hv,hg,hc⟩ := attain_level hB j flag
    exact ⟨a,p,hv,hg,hc.trans hj.symm⟩

end WS2Full.Paper
