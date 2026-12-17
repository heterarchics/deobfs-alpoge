module
public import Proofs.finsupp_weight_norm

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open Fintype (card)
noncomputable section

lemma discrepancy_monotone_in_D {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : valuation_and_derivative_properties) : norm_from_origin D' w ≤ norm_from_origin D w := by
  unfold norm_from_origin
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have h_d_mul_d_inv : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma smoothness_data_structure.mono_order {D D' i : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {I : Prop} {g : optional_bool → valuation_and_derivative_properties} (H : smoothness_data_structure D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    smoothness_data_structure D' i p I g :=
  ⟨H.bounded_complexity_in_range, H.sum, H.small, H.pole, H.div, fun s => (discrepancy_monotone_in_D h0 h _).trans (H.norm s)⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding
