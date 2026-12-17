module
public import Proofs.energy_function_decay
public import Proofs.quadratic_form_step
public import Proofs.log_scaled_upper_bounds
public import Proofs.matrix_entropy_bounds
public import Proofs.house_bound_determinant
public import Proofs.real_log_inequality_bounds
public import Proofs.reduction_valuation_height_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def sum_abs_finset (c : ℝ) {k : ℕ} (E : h.matrix_family_structure k) (Hp : ℕ) : ℝ :=
  c * ((E.total_rank_sum : ℝ) + 1) * (∑ v, h.rat_integral_def (E.z v) +
    ((E.total_rank_sum : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.total_rank_sum : ℝ) + 1)) + ((E.total_rank_sum : ℝ) + 1) * Real.log Hp)

theorem field_house_bound_existence : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.matrix_family_structure k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → place_type_measure_minkowski_constructions L → ℝ, ∀ j < 2 * E.total_rank_sum, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (place_type_measure_minkowski_constructions L), ∑ q ∈ s, ε j q * h.normalized_log_norm_field_ext_galois_submodule q ≤ sum_abs_finset h c E Hp) ∧
      -h.normalized_degree ((E.mk_step_function_data.support_pair ((p.1 : L), (p.2 : L))).step (E.total_rank_sum - j)) ≤ sum_abs_finset h c E Hp ∧
      ∀ (q : place_type_measure_minkowski_constructions L) (E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (h.A.res q.1.P).M k), E.matrix_family_local_compat q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        valued_lattice.D1_lt_d ((h.res q).red ((E.mk_step_function_data.support_pair ((p.1 : L), (p.2 : L))).step (E.total_rank_sum - j)))
          ((E'.mk_step_function_data.support_pair (q.1.ι p.1, q.1.ι p.2)).step (E.total_rank_sum - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := energy_function_bounds_and_decay.exists_nonneg_bound_for_energy h
  obtain ⟨c2, norm_inv_two_complex_le_one, H2⟩ := energy_function_bounds_and_decay.volume_decay_bound h
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hc3, ideal_generation_bounds⟩ := energy_function_bounds_and_decay.energy_decrease_bound h
  obtain ⟨four_element_fin_vector, h_c_sq_bound, bounded_degree_and_evaluation_matrix⟩ := energy_function_bounds_and_decay.house_map_lower_bound h
  obtain ⟨linear_bound_coefficient, h_applied_6, minimal_prime_bounds⟩ := energy_function_bounds_and_decay.bound_N_times_T_inv h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + linear_bound_coefficient, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := minimal_prime_bounds E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have e2_intertwining : j + 1 ≤ 2 * E.total_rank_sum := by omega
  obtain ⟨hε0, w_nhds_subset, h_lt_cssup⟩ := hε (j + 1) he1 e2_intertwining
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have reduce_polynomial_identity_to_S := energy_function_bounds_and_decay.field_step_map_identity E.tomatrix_step_function_data_structure hq j
  have hlb : ∀ c, sum_abs_finset h c E Hp = energy_function_bounds_and_decay.scaled_energy_function h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (w_nhds_subset s).trans (energy_function_bounds_and_decay.monotone_in_c_energy_function_bounds_and_decay h ?_ E hHp)
    linarith
  · rw [reduce_polynomial_identity_to_S, hlb]
    have g1 := H1 E (j + 1) he1 e2_intertwining
    have g2 := H2 E (j + 1) he1 e2_intertwining
    have eta2_over_eta3_cubed := ideal_generation_bounds E (j + 1) he1 e2_intertwining
    have analytic_zeta_polynomial_dependence_result := bounded_degree_and_evaluation_matrix E p Hp hp hHp hp1 hp2 (j + 1) he1 e2_intertwining
    have choice_a_n1_bound := energy_function_bounds_and_decay.monotone_in_Hp h norm_inv_two_complex_le_one E hHp
    have card_le_two_pow_T := energy_function_bounds_and_decay.monotone_in_Hp h hc3 E hHp
    have choice_2_aI1_n1_le_k0_2T := energy_function_bounds_and_decay.energy_upper_bound_energy_function_bounds_and_decay h (c := c1) E hHp
    have h_matrix_eq : (0 : ℝ) ≤ 2 * (E.total_rank_sum : ℝ) + 1 := by positivity
    have modular_existence_of_good_triple : (2 * (E.total_rank_sum : ℝ) + 1) * -h.normalized_degree (E.step_infimum_submodule (j + 1)) ≤ (2 * (E.total_rank_sum : ℝ) + 1) * energy_function_bounds_and_decay.energy_plus_log_correction h c1 E :=
      mul_le_mul_of_nonneg_left g1 h_matrix_eq
    have hsum : energy_function_bounds_and_decay.scaled_energy_function h (2 * max 1 c1) E Hp + energy_function_bounds_and_decay.scaled_energy_function h c2 E Hp + energy_function_bounds_and_decay.scaled_energy_function h matrix_divisibility_implies_subspace_preservation E Hp +
        energy_function_bounds_and_decay.scaled_energy_function h four_element_fin_vector E Hp + energy_function_bounds_and_decay.scaled_energy_function h linear_bound_coefficient E Hp =
        energy_function_bounds_and_decay.scaled_energy_function h (2 * max 1 c1 + c2 + matrix_divisibility_implies_subspace_preservation + four_element_fin_vector + linear_bound_coefficient) E Hp := by
      simp only [energy_function_bounds_and_decay.additive_in_c]
    have le_two_pow_T : 0 ≤ energy_function_bounds_and_decay.scaled_energy_function h linear_bound_coefficient E Hp := by
      rw [energy_function_bounds_and_decay.factorization_energy_function_bounds_and_decay]
      have := energy_function_bounds_and_decay.nonneg_energy_function_bounds_and_decay h E hHp
      have : (0 : ℝ) ≤ E.total_rank_sum := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have bound_applied : E'.total_rank_sum = E.total_rank_sum := by
      unfold matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum
      rw [hE.2.2]
    have h_index_bound_2 := energy_function_bounds_and_decay.field_step_map_identity E' hq' j
    rw [bound_applied] at h_index_bound_2
    rw [reduce_polynomial_identity_to_S, h_index_bound_2]
    exact h_lt_cssup q E' hE hq'

end additive_combinatorics_sieve.Field.field_error_bound_existence
