module
public import Proofs.box_parameter_encoding
public import Proofs.permutation_multilinear_decomp
public import Proofs.circuit_complexity_encoding_8
public import Proofs.circuit_complexity_encoding_10
import Proofs.polynomial_coloring_construction
import Proofs.state_type_consistency
import Proofs.coloring_column_constraint

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

private theorem separating_coloring_exists : close_to_complement.column_extraction_existence := by
  intro J hensel_lift_structure Kg _ _ _ σ η left_kernel_of_one_minus_eps hη
  obtain ⟨col, hf, h⟩ := galois_l_function.iterative_update_exists_gamma (J := J) (hensel_lift_structure := hensel_lift_structure) (Kg := Kg) left_kernel_of_one_minus_eps η
  exact ⟨col, galois_l_function.mono_combinatorial_witness_bounds_3 hf (galois_l_function.polynomial_bound_simplification hη), h⟩

theorem recursive_complexity_bound_instance (T η : ℕ) (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv]
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ (2 * η)) :
    decomposition_property_circuit_complexity_encoding_4 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card hensel_lift_structure + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card hensel_lift_structure + η + 1)) (product_with_bool_split (T := T) (Q := Q) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (product_with_bool_split (Q := Q × Bool × bool_vec η) (J := Fin 3 × bool_vec η) (hensel_lift_structure := Fin η) (Kv := Kv)) :=
  close_to_complement.main_complexity_bound_multilinear_valuation_construction_3 separating_coloring_exists T η Q J hensel_lift_structure Kv left_kernel_of_one_minus_eps

theorem complexity_bound_with_exponential_growth (T N : ℕ) (J hensel_lift_structure Kv : Type) [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (left_kernel_of_one_minus_eps : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card hensel_lift_structure + T) ^ 8 ≤ 2 ^ T) :
    decomposition_property_circuit_complexity_encoding_4 (100 * N * (card Kv + (card hensel_lift_structure + T) ^ 12)) (N * (card hensel_lift_structure + T) ^ 10) (100 * N * (card Kv + card hensel_lift_structure + T))
      (product_no_Q_index (T := T) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (product_with_bool_split (Q := Fin 3) (J := Fin (16 * N)) (hensel_lift_structure := Fin T) (Kv := Kv)) :=
  close_to_complement.complexity_bound_main separating_coloring_exists T N J hensel_lift_structure Kv hT left_kernel_of_one_minus_eps h1 h2

end
end entropy_decomposition_determinant.circuit_complexity_encoding
