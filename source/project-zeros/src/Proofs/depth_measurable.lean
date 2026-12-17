module
public import Proofs.depth_level_set_volume

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open MeasureTheory Set
open scoped ENNReal

theorem depth_measurable_depth_threshold_counting {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (depth_antitone_in_mu hm μ).measurable

end additive_combinatorics_sieve.CoefficientData
