module

public import Proofs.coefficient_abs_sum_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

lemma count_monotone_decreasing_in_discriminant {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : nnreal_weighted_index) : norm_from_origin D' w ≤ norm_from_origin D w := by
  unfold norm_from_origin Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma derivation_on_polynomial_ring.complement_antitone {D D' i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {I : Prop} {g : optional_bool → nnreal_weighted_index} (H : derivation_on_polynomial_ring D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    derivation_on_polynomial_ring D' i p I g := ⟨H.poly_range_in_domain, H.sum, H.small, H.pole, H.div, fun s => (count_monotone_decreasing_in_discriminant h0 h _).trans (H.norm s)⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
