module
public import Proofs.place_height_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

theorem real_inequality_chain_height_and_lattice_definitions {N q d t : ℕ} {S E choice_fn h_eps x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (left_kernel_of_one_minus_eps : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + quadratic_form_height_and_lattice_definitions N q d t) - scaled_offset N q t * S - d * N * offset_bound_height_and_lattice_definitions N q - d) * J ≤ choice_fn)
    (hu : scaled_offset N q t * E - scaled_offset N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * offset_bound_height_and_lattice_definitions N q * J ≤ h_eps)
    (hx : choice_fn + h_eps ≤ x) :
    ((d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + quadratic_form_height_and_lattice_definitions N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (scaled_offset N q t : ℝ) = 16 * N * offset_bound_height_and_lattice_definitions N q * ((t : ℝ) + 1) := by
    simp only [scaled_offset]; push_cast; ring
  have h_unit_valuation_2 : (1 : ℝ) ≤ offset_bound_height_and_lattice_definitions N q := by
    have : 0 < offset_bound_height_and_lattice_definitions N q := by unfold offset_bound_height_and_lattice_definitions; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (scaled_offset N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ scaled_offset N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (scaled_offset N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * offset_bound_height_and_lattice_definitions N q * d * J := by
    rw [hl]; field_simp
  have h3 : (scaled_offset N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * offset_bound_height_and_lattice_definitions N q * d * J := by
    rw [hl]; field_simp; ring
  have h_family_bound_2 : (2 : ℝ) ≤ N * offset_bound_height_and_lattice_definitions N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * offset_bound_height_and_lattice_definitions N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right h_family_bound_2 (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem base_case_bound_property_instance : base_case_bound_property := by
  intro N q d t u S E choice_fn h_eps x J hN hd left_kernel_of_one_minus_eps hvol hψ hu hx
  have v_le_bound_expr := real_inequality_chain_height_and_lattice_definitions hN hd left_kernel_of_one_minus_eps hvol hψ hu hx
  have hT : (1 : ℝ) ≤ cubic_expression N q d t := by
    have : 0 < cubic_expression N q d t := by unfold cubic_expression; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ large_bound_to_eighth N q d t u := by
    have : 0 < large_bound_to_eighth N q d t u := by unfold large_bound_to_eighth; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * quadratic_form_height_and_lattice_definitions N q d t * linear_in_d_bound N q d t + quadratic_form_height_and_lattice_definitions N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ left_kernel_of_one_minus_eps]; exact v_le_bound_expr
  have from_membership : 1 / (large_bound_to_eighth N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ cubic_expression N q d t)
  refine ⟨by simp only [recursive_real_sequence_height_and_lattice_definitions]; positivity, ?_⟩
  simp only [recursive_real_sequence_height_and_lattice_definitions, recursive_sequence_step]
  nlinarith [hm, from_membership, hT]

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
