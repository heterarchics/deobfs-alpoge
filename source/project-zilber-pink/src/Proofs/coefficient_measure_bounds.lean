import Proofs.bounded_set_implication_chain
import Proofs.q_power_monotonicity_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions bounded_height_framework.E
open bounded_height_framework.G (partition_block seminorm_structure)

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem good_function_structure_probabilistic_independence_bounds.log_bound_between_prime_and_double (hN : K.parameter_constraints_scaled_element_existence) (hS : CoefficientData K dep τ) (hR : dependency_structure K dep τ) {R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : good_function_structure_probabilistic_independence_bounds R q m) (l : ι) :
    τ l * K.J ≤ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ∧ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ideal_span_implies_ker_membership l
  have hcast : ((m * threshold_count K τ l : ℕ) : ℝ) * Real.log (q : ℕ) = (threshold_count K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_weight_eq_2 := hN.span_inclusion.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.q_pow_thirteen_times_l_equals_j
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 := hN.power_shift_identity K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L := hN.scaled_power_inequality_parameter_bounds_inequalities hN.j_positive.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have l_pos : 0 ≤ K.L := hN.L_pos.le
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have main_hypothesis_bundle_instance : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_threshold_count_nonneg : (0 : ℝ) ≤ threshold_count K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (threshold_count K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have corollary_Q : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_analytic_on_ball_2 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_threshold_count_nonneg, mul_le_mul_of_nonneg_right h3 h_analytic_on_ball_2,
      mul_le_of_le_one_left corollary_Q main_hypothesis_bundle_instance]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) main_hypothesis_bundle_instance
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_threshold_count_nonneg, mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) l_pos,
      mul_le_mul_of_nonneg_right hp l_pos]

theorem bijection_between_sum_types (hR : dependency_structure K dep τ) :
    good_element_structure_valuation_integral_closure_convergence (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) fun β => (Sum.inr (β, true) : separating_model_data K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.fin3_embedding_injective h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.fin3_embedding_injective (show lift_to_extended_index K dep τ (β, false) = lift_to_extended_index K dep τ (β', true) from h))).2

theorem good_function_structure_probabilistic_independence_bounds.exponential_bound_on_coefficients (hN : K.parameter_constraints_scaled_element_existence) (hR : dependency_structure K dep τ) {R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ} {q : Nat.Primes} {m : ℕ}
    (hg : good_function_structure_probabilistic_independence_bounds R q m) {z : ι → ℤ} (hz : coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) z) (β : partition_block dep) :
    |(z (G.partition_block.b_matrix_equality_from_gamma β) : ℝ)| * Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (Sum.inr (β, true)) + K.growth_rate_param) ≤
      Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ (β, false))) := by
  have hX : weight_function_sieve_bilinear_intersection_axioms K dep (Sum.inr (β, true)) = K.growth_rate_param := rfl
  have hW : weight_function_sieve_bilinear_intersection_axioms K dep (lift_to_extended_index K dep τ (β, false)) = K.bound_value + (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) * K.L :=
    hR.weight_formula β _ (hR.ideal_span_implies_ker_membership _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_weight_eq_2 := hN.span_inclusion.1
  have hzs := hN.span_inclusion.2.2.2.1
  have hhi := hg.hi
  have hr1 : (1 : ℝ) ≤ (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) := by exact_mod_cast (hR.ideal_span_implies_ker_membership _).1
  have house_pow_le_pow_house : ((q : ℕ) : ℝ) ^ (m * threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) ≤ Real.exp ((threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤ (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc |(z (G.partition_block.b_matrix_equality_from_gamma β) : ℝ)| * Real.exp (K.growth_rate_param + K.growth_rate_param)
      ≤ Real.exp ((threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) * K.L) * Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.growth_rate_param + K.growth_rate_param) :=
        mul_le_mul_of_nonneg_right ((hz _).trans (mul_le_mul_of_nonneg_right house_pow_le_pow_house (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp ((threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 + (K.growth_rate_param + K.growth_rate_param)) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (K.bound_value + (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

theorem pi_approximation_property (hN : K.parameter_constraints_scaled_element_existence) (Z : separating_model_data K dep → integer_valued_function) : bounded_prime_predicate (transformed_process 1 Z) (primrec_fst_of_tuple (build_index_map K dep τ 0) Z) K.π := by
  have e1 : transformed_process 1 Z = Z := rfl
  have e2 : primrec_fst_of_tuple (build_index_map K dep τ 0) Z = Z := by
    funext x ω
    simp [primrec_fst_of_tuple, build_index_map, flow_update]
  rw [e1, e2]
  simp [bounded_prime_predicate, entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x, hN.normalized_squared_norm.1.le]

theorem implication_chain_b_holds_unconditionally : prop_implication_chain_b_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance h_intro_111 h_finite_dim_field hSM A d n ι _ _ K dep τ hN hS R q m hg
  have hR := h_intro_111 K dep τ hN hS
  have h_intro_126 := h_finite_dim_field K dep τ hN hS
  refine ⟨fun l => hg.log_bound_between_prime_and_double hN hS hR l, ?_⟩
  have hex : ∀ z : ι → ℤ, ∃ g : exists_renaming_subgroup, coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) z →
      bounded_prime_predicate (transformed_process g R.Z) (primrec_fst_of_tuple (build_index_map K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) z
    · obtain ⟨g, hg'⟩ := hSM K hN (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.partition_block.b_matrix_equality_from_gamma β)) R.Z (weight_function_sieve_bilinear_intersection_axioms K dep) (bijection_between_sum_types hR) hS.card R.indexed_family_indep (hg.exponential_bound_on_coefficients hN hR hz)
      refine ⟨g, fun _ => ?_⟩
      unfold bounded_prime_predicate at hg' ⊢
      exact hg'.trans (by linarith [hN.normalized_squared_norm.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), if_pos rfl, fun z hz => ?_⟩
  have key : bounded_prime_predicate (transformed_process (if z = 0 then 1 else Classical.choose (hex z)) R.Z) (primrec_fst_of_tuple (build_index_map K dep τ z) R.Z) K.π := by
    by_cases h0 : z = 0
    · subst h0
      rw [if_pos rfl]
      exact pi_approximation_property hN R.Z
    · rw [if_neg h0]
      exact Classical.choose_spec (hex z) hz
  refine ⟨key, ?_⟩
  have is_unit_preserved_under_ring_map := trivial_opaque_structure_instance.var.2.2.2.2.1 _ _ _ key (fun α v => v (lift_to_extended_index K dep τ α))
  have e : (fun (α : seminorm_structure dep) (ω : saturation_set) => primrec_fst_of_tuple (build_index_map K dep τ z) R.Z (lift_to_extended_index K dep τ α) ω) = G.apply_group_element_at_index dep z R.F := by
    funext α ω
    have h := congrFun (h_intro_126.embed_compat z fun x => R.Z x ω) α
    simp only [Function.comp_apply] at h
    rw [show primrec_fst_of_tuple (build_index_map K dep τ z) R.Z (lift_to_extended_index K dep τ α) ω = build_index_map K dep τ z (fun x => R.Z x ω) (lift_to_extended_index K dep τ α) from rfl, h]
    rcases α with ⟨β, _ | _⟩ <;> rfl
  rw [← e]
  exact is_unit_preserved_under_ring_map

end bounded_height_framework.E.sieve_parameter_context
