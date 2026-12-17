module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.good_point_box_construction
public import Proofs.auxiliary_integer_existence
public import Proofs.main_decay_estimate
public import Proofs.distance_bound
public import Proofs.carry_associativity
public import Proofs.key_analytic_inequality
public import Proofs.measurable_independence_transfer
public import Proofs.crt_and_log_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

def main_sieve_estimate_statement_main_sieve_estimate : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_real_value US zc : ℝ} {q₁ select_dimension q₂ : ℕ} [NeZero q₁] [NeZero select_dimension] [NeZero q₂] {R₀ : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ select_dimension → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₁ ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
      ∀ ζ₂ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc q₂ ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₂ x)) →
        Le zmod_shift_add (combine_box_elements h select_dimension R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction)) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ₂ x).toapproximation_data_field_sieve_construction)
          ((C * zmod_equidistribution_main.sieve_decay_power sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

set_option maxHeartbeats 800000 in
theorem main_sieve_estimate_proof_main_sieve_estimate : main_sieve_estimate_statement_main_sieve_estimate := by
  obtain ⟨combined_param, CA, hCA, hA⟩ := main_decay_estimate.main_decay_prop_holds
  obtain ⟨tower_height_base, box_combined_bound, hCB, hB⟩ := distance_bound_existence_2.distance_bound_holds
  obtain ⟨pi_form_sum, extend_graph_with_multiplicities, hCE, hE⟩ := key_inequality_proposition.key_inequality_prop_holds
  obtain ⟨sigma_embedding_s_component, hD⟩ := auxiliary_integer_existence.holds_auxiliary_integer_existence box_combined_bound
  refine ⟨max combined_param (max tower_height_base (max sigma_embedding_s_component pi_form_sum)), CA + 2 * box_combined_bound + extend_graph_with_multiplicities, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc q₁ select_dimension q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ h_l_zero hR₀ h_r0_upper_bound ζ hζ ζ₂ hζ₂
  have hRA := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) hR
  have h_subalgebra_le := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_of_le_right (le_max_left _ _)) hR
  have h_nm := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := main_hypothesis_bundle_main_sieve_estimate.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q₂),
      Function.Bijective fun b : canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => select_dimension) => zmod_shift_add b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod select_dimension), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [zmod_shift_add] using this
    · simp [zmod_shift_add]
  by_cases omega1_relation : Fintype.card (integral_section_main Φ β r) = 0
  · haveI : IsEmpty (integral_section_main Φ β r) := Fintype.card_eq_zero_iff.mp omega1_relation
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => zmod_shift_add (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (integral_section_main Φ β r) : ℝ) = 0 := by rw [omega1_relation]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr omega1_relation
  obtain ⟨Q₂, Q, integral_fixed_point_structure, h_q2_pos, h_log_height_nonneg_2, fixed_point_component, m1, double_poly_map, implication_chain_3, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, chart_existence, pair_descent, analytic_range_cont, card_bound_x, constraint_bound_2, valuation_four_term, h_obtained_12, h_iterated_bound, left_kernel_of_one_minus_eps⟩ :=
    hD hN h_nm hq₁ hq₂ hz₁ hz₂ h_l_zero
  haveI : NeZero Q₂ := ⟨h_q2_pos.ne'⟩
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  haveI : NeZero integral_fixed_point_structure := ⟨fixed_point_component.ne'⟩
  obtain ⟨J⟩ := left_kernel_of_one_minus_eps
  have h_witness_48 := hA hN hRA m1 double_poly_map galois_analytic_div chart_existence pair_descent constraint_bound_2 valuation_four_term h_obtained_12 transfer_integral_closure hz₂ h_iterated_bound hR₀ h_r0_upper_bound J ζ₂ hζ₂
  have h_log_le_4 := hB hN h_subalgebra_le hM1 m1 hq₁ implication_chain_3 galois_division_valuation galois_analytic_div stabilizer_axioms chart_existence pair_descent hz₁ analytic_range_cont card_bound_x h_l_zero hR₀ h_r0_upper_bound J ζ hζ
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have hn : corner_distance_structure (perturbed_element_construction 1 Prod.fst (preimage_2 (fun p : (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) ×
        (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension) => zmod_shift_add p.1 p.2)
        (height_increment_crt.chinese_remainder_crt (q := fun _ : integral_section_main Φ β r => Q) (fun _ => select_dimension))
        (combine_box_elements h Q R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))))
      (perturbed_element_construction 1 Prod.fst (preimage_2 Prod.snd prod_snd_is_valid (combine_box_elements h select_dimension R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction))))
      (box_combined_bound * zmod_equidistribution_main.sieve_decay_power sc 8 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
    intro X hX
    have h1 := h_log_le_4 (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((combine_box_elements h Q R₀ _).Y (fun o => zmod_shift_add (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (X o).1))
      ((combine_box_elements h select_dimension R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have h_log_le_u : 0 ≤ Real.log (integral_fixed_point_structure : ℝ) := Real.log_nonneg (by exact_mod_cast fixed_point_component)
  have h_set_eq : Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) = Fintype.card (integral_section_main Φ β r) * Real.log integral_fixed_point_structure := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := valuation_ordering_from_box_construction (q' := Q) hN.h_pos hN.h_r_ge_one_2 R₀ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) le_rfl
  have omega1_relation : (0 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) := by rw [h_set_eq]; positivity
  have hS1 : Real.log (∏ _x : integral_section_main Φ β r, (integral_fixed_point_structure : ℝ)) ≤ Fintype.card (integral_section_main Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_set_eq]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) omega1_relation
  have h_smooth_number_bound := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg valuation_subring_integral.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * select_dimension := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := zmod_carry_fiber_bounds.carry_nonassociativity_bound (σ := integral_section_main Φ β r) (Q := Q) (select_dimension := select_dimension) (q₂ := q₂) ht
  have g_nonzero_tau : 0 ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add valuation_subring_integral]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.sc_T_lower_bound]) (by norm_num)
    calc (Fintype.card (integral_section_main Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := action_transfer_le_property (act := zmod_shift_add) (act' := zmod_shift_add) hbij
    (height_increment_crt.chinese_remainder_crt (q := fun _ : integral_section_main Φ β r => Q) (fun _ => select_dimension)) 1 hn hMod g_nonzero_tau hτ1 (by convert hτ using 2 <;> simp) h_witness_48
  refine ⟨hdesc.1, fun A X h_mul_le_16 => (hdesc.2 A X h_mul_le_16).trans ?_⟩
  have hη : 0 ≤ η := hN.h_eta_pos_4.le
  have hx : 0 ≤ (2 * box_combined_bound + extend_graph_with_multiplicities) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (integral_section_main Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [h_smooth_number_bound, hx]

end spectral_character_approximation.main_sieve_estimate
