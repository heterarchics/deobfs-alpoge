module

public import Proofs.modular_frame_parameters
public import Proofs.modular_correction_bounds
public import Proofs.frame_coefficient_transfer
public import Proofs.local_coefficient_bounds
public import Proofs.poincare_encoding_injective
public import Proofs.modular_correction_bijections
public import Proofs.triple_map_surjective

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

namespace parameter_structure_modular_frame_parameters

variable (S : parameter_structure_modular_frame_parameters)

theorem norm_recurrence (j : ℕ) : S.N j = S.P * S.scaled_N_def j :=
  submodule_matrix_relation.norm_recurrence S j

theorem S_N_recurrence (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  submodule_matrix_relation.S_N_recurrence S j hj

theorem S_N_zero_eq_omega : S.N 0 = S.Ω * S.max_power_def :=
  submodule_matrix_relation.S_N_zero_eq_omega S

end parameter_structure_modular_frame_parameters

variable {D : Type} [Fintype D] [DecidableEq D]

namespace local_data_modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} (L : local_data_modular_frame_parameters S D)

theorem mod_P_independent_of_a (j : ℕ) (a T : ℤ) : slice_function S.P j a T % S.P = T % S.P :=
  submodule_matrix_relation.mod_P_independent_of_a S j a T

theorem quotient_invariance_under_remainder (j : ℕ) (a T : ℤ) : (a + prop_to_sign j * slice_function S.P j a T) / S.P = a / S.P :=
  submodule_matrix_relation.quotient_invariance_under_remainder S j a T

theorem remainder_bounded_by_p (j : ℕ) (a T : ℤ) : |slice_function S.P j a T| < S.P :=
  submodule_matrix_relation.remainder_bounded_by_p S j a T

theorem l_t_bounded_by_omega (j : ℕ) (ω : product_finite_type) (c : D) : |L.T j ω c| ≤ S.Ω :=
  submodule_matrix_relation.l_t_bounded_by_omega L j ω c

theorem measurable_split_coordinates (j : ℕ) (hj : j ≤ S.r) :
    uniform_random_variable fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.measurable_split_coordinates L j hj

theorem delta_equals_remainder_of_x_prime (j : ℕ) (ω : product_finite_type) : reduce_mod_q S.P (L.X' j ω) = L.δ j ω :=
  submodule_matrix_relation.delta_equals_remainder_of_x_prime L j ω

theorem x_prime_ne_h_bound (j : ℕ) (hj : j < S.r) :
    probability_x (fun ω => reduce_div_mod_m S.P (S.scaled_N_def j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.x_prime_ne_h_bound L j hj

theorem h_measurable_wrt_va : measurable_wrt (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  submodule_matrix_relation.h_measurable_wrt_va L

theorem h_family_measurable : uniform_random_variable fun ω (j : Fin S.r) => L.H j ω :=
  poincare_encoding_2.h_family_measurable L

theorem exists_injective_lifting : ∃ (m : ℕ) (C : product_finite_type → Fin m),
    uniform_random_variable (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ measurable_wrt C (fun ω => (L.V ω, L.A ω)) ∧
      measurable_wrt (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  poincare_encoding_2.exists_injective_lifting L

theorem v_to_delta_bijection (j : ℕ) (hj : j < S.r) :
    measurable_wrt (fun ω => (L.lift_to_power (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  dense_data_structure.v_to_delta_bijection L j hj

theorem delta_to_v_bijection (j : ℕ) (hj : j < S.r) :
    measurable_wrt (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.lift_to_power (j + 1) ω, L.V ω, L.A ω)) :=
  dense_data_structure.delta_to_v_bijection L j hj

theorem full_measurable : uniform_random_variable fun ω => (L.lift_to_power S.r ω, L.V ω, L.A ω) :=
  approximation_data_structure_inner_product_convergence.full_measurable L

end local_data_modular_frame_parameters

end spectral_character_approximation.modular_action_structure.modular_frame_parameters
