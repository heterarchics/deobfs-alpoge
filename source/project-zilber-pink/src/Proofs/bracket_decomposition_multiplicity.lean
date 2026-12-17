module
public import Proofs.submodularity_inequality
public import Proofs.integral_step_formula
public import Proofs.convolution_integral_superadd
public import Proofs.galois_ideal_short_vector
public import Proofs.matrix_map_height_identities
public import Proofs.projection_orth_decomp
public import Proofs.step_function_integration_2
public import Proofs.joint_measure_shifts
public import Proofs.ultrafilter_limit_coupling
public import Proofs.ball_truncation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.height_step_function
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

namespace bracket_decomposition

theorem bottom_is_zero_bracket_decomposition (ν : h.geometric_data) (s : Finset (transcendental_witness L)) (u : ∀ p : transcendental_witness L, (h.A.res p.1.P).M.F) :
    Z_F_family h ν s u ⊥ = 0 := by
  have hr : ∀ p : transcendental_witness L, (h.res p).red (⊥ : h.W.M.Sub Unit) = ⊥ := fun p =>
    valued_complete_lattice.nonpositive_implies_bot (by
      rw [finite_strict_complete_distance.val_unfold, (h.res p).preserves_lattice_configuration_box_element, finite_strict_complete_distance.rank_bot_zero])
  simp [Z_F_family, h.height_bot_submodule_zero, theory_with_continuous_lub.lattice_map_bot_is_bot, hr, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, ring_like_structure_on_relation.height_of_bot_is_zero (ν.n _).pt.2]

theorem top_is_zero_when_vanishing (ν : h.geometric_data) (s : Finset (transcendental_witness L)) (u : ∀ p : transcendental_witness L, (h.A.res p.1.P).M.F)
    (h_sieve_weight_2 : ∀ p, (u p).step_mean = 0) : Z_F_family h ν s u ⊤ = 0 := by
  have hb : ∀ p : transcendental_witness L, (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.limit_under_at_top_def ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).conjugate_tau ⊤) (ν.n p).pt.1 = 0 := fun p => by
    have h1 := ring_like_structure_on_relation.height_of_full_pow (ι := Unit) (ν.n p).pt.2
    have h2 := ν.atom_2 p
    simp only [theory_with_continuous_lub.atom_2] at h2
    have house_pow_le_pow_house : matroid_structure_entropy_decomposition_determinant_4.Sub.pow Unit (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.o = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.o := matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow]
      exact ⟨fun hx => hx (), fun hx _ => hx⟩
    rw [theory_with_continuous_lub.matrix_sub_top_eq_pow]
    rw [house_pow_le_pow_house] at h1
    simpa [h2] using h1
  simp [Z_F_family, h.height_top_submodule_zero, hb, (h.res _).red_top_is_top_ring_hom_reduction_properties, step_function_structure_entropy_decomposition_determinant.step_top_eq_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, h_sieve_weight_2]

theorem field_res_sub_unit_eq_one (p : transcendental_witness L) : lift_sum_formula ((h.A.res p.1.P).M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.val_eq_M_val]; exact (h.A.res p.1.P).mass

theorem bracket_decomposition_unit_multiplicity {𝔏 : Type} [valued_complete_lattice 𝔏] (hm : lift_sum_formula 𝔏 = 1) (x B : step_function_structure_entropy_decomposition_determinant 𝔏) :
    fin_sum_inclusion x B.is_rat_of = fin_sum_inclusion x B - x.step_mean * B.step_mean := by
  have h1 := step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm x B.is_rat_of
  have h2 := step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm x B
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, mul_zero, sub_zero] at h1
  linarith

theorem bracket_dual_decomposition {𝔏 : Type} [valued_complete_lattice 𝔏] (hm : lift_sum_formula 𝔏 = 1) (x B : step_function_structure_entropy_decomposition_determinant 𝔏) :
    fin_sum_inclusion x.is_rat_of B.is_rat_of = fin_sum_inclusion x B.is_rat_of := by
  have h1 := step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm x B.is_rat_of
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm, mul_zero, sub_zero] at h1
  exact h1

theorem norm_sq_action_identity {𝔏 : Type} [valued_complete_lattice 𝔏] (hm : lift_sum_formula 𝔏 = 1) (x y : step_function_structure_entropy_decomposition_determinant 𝔏) :
    p_adic_norm_formula (x ⊞₂ y).is_rat_of ^ 2 = fin_sum_inclusion x (x ⊞₂ y).is_rat_of + fin_sum_inclusion y (x ⊞₂ y).is_rat_of := by
  rw [bracket_decomposition_unit_multiplicity hm, bracket_decomposition_unit_multiplicity hm, step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm, ultrafilter_limit_structure.parallelogram_like_identity, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v,
    hermitian_trace_form_symmetric x, hermitian_trace_form_symmetric y]
  ring

def scaled_matrix (R : ℝ) : ℝ≥0 := Real.toNNReal (4 * R)⁻¹

theorem inverse_four_R_cast {R : ℝ} (hR : 0 < R) : (scaled_matrix R : ℝ) = (4 * R)⁻¹ :=
  Real.coe_toNNReal _ (by positivity)

theorem scaled_ball_step_is_top_then_bot {𝔏 : Type} [valued_complete_lattice 𝔏] {B : step_function_structure_entropy_decomposition_determinant 𝔏} {R : ℝ} (hR : 0 < R) (hB : step_function_threshold_probabilistic_independence_bounds B (R + R)) :
    (scaled_matrix R • B.is_rat_of).step ((-(2 * R) - B.step_mean) / (4 * R)) = ⊤ ∧
      ∀ a, (-(2 * R) - B.step_mean) / (4 * R) + 1 < a → (scaled_matrix R • B.is_rat_of).step a = ⊥ := by
  unfold step_function_threshold_probabilistic_independence_bounds at hB
  obtain ⟨hB1, etale_lifting_3⟩ := hB
  have kernel_nonzero : scaled_matrix R ≠ 0 := by
    intro h0
    have h1 := inverse_four_R_cast hR
    rw [h0, NNReal.coe_zero] at h1
    have h2 : (0 : ℝ) < (4 * R)⁻¹ := by positivity
    linarith
  have reduce_polynomial_identity_to_S : ∀ a, (scaled_matrix R • B.is_rat_of).step a = B.step (a * (4 * R) + B.step_mean) := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply kernel_nonzero, step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, inverse_four_R_cast hR, div_inv_eq_mul, sub_neg_eq_add]
  have h4 : (0 : ℝ) < 4 * R := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [reduce_polynomial_identity_to_S]
    have he : (-(2 * R) - B.step_mean) / (4 * R) * (4 * R) + B.step_mean = -(R + R) := by
      rw [div_mul_cancel₀ _ h4.ne']; ring
    rw [he]; exact hB1
  · rw [reduce_polynomial_identity_to_S]
    apply etale_lifting_3
    have hm := mul_lt_mul_of_pos_right ha h4
    rw [add_mul, div_mul_cancel₀ _ h4.ne'] at hm
    linarith

def scaled_pair_join (y z : h.W.M.F) (R : ℝ) (p : transcendental_witness L) : (h.A.res p.1.P).M.F :=
  scaled_matrix R • (h.field_map p y ⊞₂ h.field_map p z).is_rat_of

theorem parallelogram_law_bound (p : transcendental_witness L) (y z : h.W.M.F) {R : ℝ} (hR : 0 < R) :
    h.local_cross_term p y z R = fin_sum_inclusion (h.field_map p y) (scaled_pair_join h y z R p) + fin_sum_inclusion (h.field_map p z) (scaled_pair_join h y z R p) -
      fin_sum_inclusion (h.field_map p (y ⊞₂ z)) (scaled_pair_join h y z R p) := by
  have hm := field_res_sub_unit_eq_one h p
  unfold masking_structure.local_cross_term scaled_pair_join
  rw [inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, inverse_four_R_cast hR, bracket_dual_decomposition hm, norm_sq_action_identity hm]
  rw [div_eq_mul_inv]; ring

end bracket_decomposition

theorem uniform_measure_on_symmetric_interval : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.triangle_and_distance_bounds supported_by_K_only := by
  refine ⟨96, fun supported_by_K_only supported_by_k_3 => ?_⟩
  intro y z δ R hδ h_iterated_derivations successor_x frobenius_lift_degree_bound_result my lifting_with_ring_hom ν s hs
  have hR : 0 < R := lt_of_lt_of_le hδ h_iterated_derivations
  have h_sieve_weight_2 : ∀ p, (bracket_decomposition.scaled_pair_join h y z R p).step_mean = 0 := fun p => by
    unfold bracket_decomposition.scaled_pair_join
    rw [step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (bracket_decomposition.field_res_sub_unit_eq_one h p), mul_zero]
  have alg_independent_y : step_function_threshold_probabilistic_independence_bounds y R := by unfold step_function_threshold_probabilistic_independence_bounds; exact ⟨my.2.1, my.2.2⟩
  have int_seq_to_bounded_denom : step_function_threshold_probabilistic_independence_bounds z R := by unfold step_function_threshold_probabilistic_independence_bounds; exact ⟨lifting_with_ring_hom.2.1, lifting_with_ring_hom.2.2⟩
  have h_span_eq_2 := fun p : transcendental_witness L => bracket_decomposition.scaled_ball_step_is_top_then_bot hR
    (step_function_threshold_probabilistic_independence_bounds.box ((masking_structure.field_ext_map_preserves_and h p (y := y) (δ := δ) (R := R)).1 alg_independent_y)
      ((masking_structure.field_ext_map_preserves_and h p (y := z) (δ := δ) (R := R)).1 int_seq_to_bounded_denom))
  have hsup : ∀ S ∈ {S | h.W.sub_module_closure_inductive S}, ∀ S' ∈ {S | h.W.sub_module_closure_inductive S},
      Z_F_family h ν s (bracket_decomposition.scaled_pair_join h y z R) S + Z_F_family h ν s (bracket_decomposition.scaled_pair_join h y z R) S' - 4 ≤
        Z_F_family h ν s (bracket_decomposition.scaled_pair_join h y z R) (S ⊔ S') + Z_F_family h ν s (bracket_decomposition.scaled_pair_join h y z R) (S ⊓ S') :=
    fun S hS S' hS' => aggregated_submodularity_inequality h ν s (bracket_decomposition.scaled_pair_join h y z R) hs
      (fun p => (-(2 * R) - (h.field_map p y ⊞₂ h.field_map p z).step_mean) / (4 * R)) (fun p => (h_span_eq_2 p).1)
      (fun p a ha => (h_span_eq_2 p).2 a ha) h_sieve_weight_2 hS hS'
  have h_sum_pow_bound := additive_combinatorics_sieve.Field.superadditivity_integral_convolution (Z_F_family h ν s (bracket_decomposition.scaled_pair_join h y z R)) {S | h.W.sub_module_closure_inductive S}
    (fun a ha b hb => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup ha hb) (fun a ha b hb => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf ha hb)
    (bracket_decomposition.bottom_is_zero_bracket_decomposition h ν s _) (bracket_decomposition.top_is_zero_when_vanishing h ν s _ h_sieve_weight_2) (by norm_num : (0 : ℝ) ≤ 4)
    hsup (fun a => successor_x.2 a) (fun a => frobenius_lift_degree_bound_result.2 a) hδ h_iterated_derivations my lifting_with_ring_hom
  rw [integral_step_formula h ν s _ h_sieve_weight_2 successor_x, integral_step_formula h ν s _ h_sieve_weight_2 frobenius_lift_degree_bound_result,
    integral_step_formula h ν s _ h_sieve_weight_2 (h.subadditivity_of_evaluation successor_x frobenius_lift_degree_bound_result)] at h_sum_pow_bound
  have hsum : ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * h.local_cross_term p y z R =
      ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * fin_sum_inclusion (h.field_map p y) (bracket_decomposition.scaled_pair_join h y z R p) +
        ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * fin_sum_inclusion (h.field_map p z) (bracket_decomposition.scaled_pair_join h y z R p) -
        ∑ p ∈ s, h.normalized_log_norm_field_ext_galois_submodule p * fin_sum_inclusion (h.field_map p (y ⊞₂ z)) (bracket_decomposition.scaled_pair_join h y z R p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [bracket_decomposition.parallelogram_law_bound h p y z hR]; ring
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg hR.le (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ supported_by_K_only * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right supported_by_k_3 hl
  rw [hsum]
  nlinarith

end additive_combinatorics_sieve.Field.height_step_function
