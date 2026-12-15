module

public import WS2Full.Hand.NearRegime
public import WS2Full.In.Param

@[expose] public section

/-!
# U4i: Theorem 1.2 (interior band) from Proposition 4.4

`inband_proof_hand : InbandStatement` — the parameters `k = inK`, `h = inH` are those of
`WS2Full.In.Param` (arithmetic only); `p = pOf ±`, `N = Nof ±` are identified with
`3a ∓ d`, `N_∓` (eqs. (12)–(13)); the conclusions are `NearRegime` (Proposition 4.4).
-/

namespace WS2Full.Hand

theorem inband_sign (a d : Nat) (hyp : InbandHyp a d) (neg : Bool) (p N : Nat)
    (hp : pOf neg (inK a d) (inH a d) d = p) (hN : Nof neg (inK a d) (inH a d) d = N) :
    InbandConclusion a d p N := by
  obtain ⟨hd, had, hg⟩ := hyp
  obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
  have H : ParH (inK a d) (inH a d) d := ⟨by omega, h2, h3⟩
  have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
  have hδ : deltaOf (inK a d) (inH a d) d = inDelta a d := rfl
  obtain ⟨hcap, hpre, _⟩ := near_capture (neg := neg) H
  rw [ha, hp, hN] at hpre
  unfold InbandConclusion
  simp only
  refine ⟨hpre, ?_, ?_⟩
  · by_cases hpos : 0 < inDelta a d
    · rw [if_pos hpos]
      have := near_period_pos (neg := neg) H (by rw [hδ]; exact hpos)
      rw [ha, hp] at this; exact this
    · rw [if_neg hpos]
      have hz : deltaOf (inK a d) (inH a d) d = 0 := by rw [hδ]; omega
      have := (near_delta_zero (neg := neg) H hz (by rw [ha]; exact hg)).2.2.2.2.1
      rw [ha, hp] at this; exact this
  · intro hz0
    have hz : deltaOf (inK a d) (inH a d) d = 0 := by rw [hδ]; exact hz0
    obtain ⟨e1, e2, e3, e4, _, e6⟩ := near_delta_zero (neg := neg) H hz (by rw [ha]; exact hg)
    rw [ha] at e3 e4
    rw [ha, hp, hN] at e6
    exact ⟨e1, e2, e3, e4, e6⟩

/-- **Theorem 1.2 (interior band)**, via the new hand proof (Lemma 2.1–2.3, Theorem 2.2,
Theorem 4.1, Lemma 4.2–4.3, Proposition 4.4). -/
theorem inband_proof_hand : InbandStatement := by
  intro a d hyp
  refine ⟨WS2Full.In.inband_param_facts a d hyp, ?_, ?_⟩
  · obtain ⟨hd, had, hg⟩ := hyp
    obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
    have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
    refine inband_sign a d ⟨hd, had, hg⟩ true _ _ ?_ ?_
    · unfold pOf Wof; rw [ha]; simp only [↓reduceIte]; omega
    · unfold Nof Rof Wof inNminus; rw [ha]; simp only [↓reduceIte]
  · obtain ⟨hd, had, hg⟩ := hyp
    obtain ⟨h1, h2, h3, h4⟩ := WS2Full.In.inParam a d hd had
    have ha : aOf (inK a d) (inH a d) d = a := by unfold aOf; omega
    refine inband_sign a d ⟨hd, had, hg⟩ false _ _ ?_ ?_
    · unfold pOf Wof; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · unfold Nof Rof Wof inNplus; rw [ha]; simp only [Bool.false_eq_true, ↓reduceIte]

end WS2Full.Hand
