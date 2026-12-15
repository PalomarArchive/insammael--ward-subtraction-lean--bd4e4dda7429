module

public import WS2Full.Hand.UnifiedGen
public import WS2Full.Hand.FarMain
public import WS2Full.Hand.Inband
public import WS2Full.Corollaries

@[expose] public section

/-!
# U6: the eight statements of `Challenge.lean` through the new (hand-proof) path

Same names (in namespace `WS2Full.Hand`) and same statement types as `WS2Full/Main.lean`, but
`outband_classification` and `inband_classification` come from `outband_proof_hand` /
`inband_proof_hand`, and the corollaries use them in `d1_slices_of` / `ward_of`.
`inband_reparam_proof`, `trichotomy_proof`, `additive_point_proof`, `divisor_scaling_proof` come from
`Corollaries.lean`, which imports only `Spec` and `Basic`.
-/

namespace WS2Full.Hand

open WS2Full

theorem outband_classification : OutbandStatement := outband_proof_hand
theorem inband_classification : InbandStatement := inband_proof_hand
theorem inband_reparam : InbandReparamStatement := inband_reparam_proof
theorem trichotomy : TrichotomyStatement := trichotomy_proof
theorem additive_point : AdditivePointStatement := additive_point_proof
theorem divisor_scaling : ScalingStatement := divisor_scaling_proof
theorem d1_slices : D1SlicesStatement := d1_slices_of inband_classification
theorem ward_case_II : WardCaseIIStatement := ward_of outband_classification inband_classification

/-- Corollaries 1.5, 1.6 also follow from the unified statement alone. -/
theorem d1_slices_unified : D1SlicesStatement := d1_slices_of unified_hand_inband
theorem ward_case_II_unified : WardCaseIIStatement :=
  ward_of unified_hand_outband unified_hand_inband

end WS2Full.Hand
