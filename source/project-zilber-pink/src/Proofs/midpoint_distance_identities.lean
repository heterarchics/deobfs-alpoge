module

public import Proofs.antipodal_normed_cone

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

namespace normed_smul_metric_space
variable {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y] [katet_metric_space Y]
open katet_metric_space

theorem distance_to_midpoint_halved (z x y : X) : fin_sum_inclusion z (mid x y) = fin_sum_inclusion z (x ⊞₂ y) / 2 := by
  rw [midpoint_eq_half_midpoint_sum, inner_smul_right_normed_cone_structure]; push_cast; ring

theorem midpoint_norm_squared_identity (x y : X) :
    p_adic_norm_formula (mid x y) ^ 2 = (p_adic_norm_formula x ^ 2 + p_adic_norm_formula y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  rw [midpoint_eq_half_midpoint_sum, norm_smul_nnreal, mul_pow, norm_sq_expansion, dist_sq_expansion_normed_cone_structure]; push_cast; ring

theorem dist_invariant_under_additive_map {z x y : X} (e : fin_sum_inclusion z (x ⊞₂ y) = fin_sum_inclusion z x + fin_sum_inclusion z y) :
    dist (x ⊞₂ z) (y ⊞₂ z) = dist x y := by
  have derivation_valuation_transfer_from_hypotheses : dist z (to_transfer_data x y (1 / 2)) ^ 2 = (1 - 1 / 2) * dist z x ^ 2 + 1 / 2 * dist z y ^ 2
      - 1 / 2 * (1 - 1 / 2) * dist x y ^ 2 := by
    have h1 := distance_to_midpoint_halved z x y
    rw [e] at h1
    have h2 := midpoint_norm_squared_identity x y
    simp only [fin_sum_inclusion] at h1
    change dist z (mid x y) ^ 2 = _
    linarith
  have hf := dist_sq_interpolation_formula (x := x) (y := y) (z := z) ⟨by norm_num, by norm_num⟩ derivation_valuation_transfer_from_hypotheses
    (s := 1 / 2) (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hm : dist (mid z x) (mid z y) ^ 2 = (dist x y / 2) ^ 2 := by
    change dist (to_transfer_data z x (1 / 2)) (to_transfer_data z y (1 / 2)) ^ 2 = _
    rw [hf]; ring
  have hm' := (sq_eq_sq₀ dist_nonneg (by positivity)).1 hm
  change dist ((2 : ℝ≥0) • mid x z) ((2 : ℝ≥0) • mid y z) = _
  rw [normed_smul_metric_space.dist_smul_nnreal, midpoint_comm_x x z, midpoint_comm_x y z, hm']; push_cast; ring

end normed_smul_metric_space

end entropy_decomposition_determinant
