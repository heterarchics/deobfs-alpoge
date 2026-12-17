import Proofs.counting_function_bounds
import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open bounded_height_framework.E.scale_params (canonical_choice separates_points_by_algebra_maps)
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : valuation_system_axioms A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem log_bound_between_prime_and_double (hN : K.arithmetic_intersection_structure) (hS : hyperbolic_graph_data K dep τ) (hR : dependency_structure K dep τ)
    {R : main_structure_main_estimates_and_descent K dep τ} {q : Nat.Primes} {m : ℕ} (hg : good_function_structure_probabilistic_independence_bounds R q m) (l : ι) :
    τ l * K.J ≤ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ideal_span_implies_ker_membership l
  have hcast : ((m * threshold_count K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (threshold_count K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have h_weight_eq_2 := hN.root_in_subfield.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.hundred_q_pow_i_le_q_pow_j (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.q_pow_thirteen_times_l_equals_j
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.power_shift_identity K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.scaled_power_inequality_parameter_bounds_inequalities hN.j_positive.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.j_positive.le (hN.q_pow_pos 60).le
  have l_pos : 0 ≤ K.L := hN.L_pos.le
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have height_eq_one_when_in_ring : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have h_threshold_count_nonneg : (0 : ℝ) ≤ threshold_count K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (threshold_count K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have corollary_Q : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have h_analytic_on_ball : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo h_threshold_count_nonneg, mul_le_mul_of_nonneg_right h3 h_analytic_on_ball,
      mul_le_of_le_one_left corollary_Q height_eq_one_when_in_ring]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) height_eq_one_when_in_ring
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL h_threshold_count_nonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) l_pos,
      mul_le_mul_of_nonneg_right hp l_pos]

omit [DecidableEq ι] in
private theorem bijection_between_sum_types (hR : dependency_structure K dep τ) :
    separates_points_by_algebra_maps (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) fun β => (Sum.inr (β, true) : extended_index_type_sieve_bilinear_intersection_axioms K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.fin3_embedding_injective h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.fin3_embedding_injective
    (show lift_to_extended_index K dep τ (β, false) = lift_to_extended_index K dep τ (β', true) from h))).2

private theorem exponential_weighted_coefficient_bound (hN : K.arithmetic_intersection_structure) (hR : dependency_structure K dep τ) {R : main_structure_main_estimates_and_descent K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : good_function_structure_probabilistic_independence_bounds R q m) {z : ι → K.C → ℤ}
    (hz : bounded_by_exponential K q (fun l => m * threshold_count K τ l) 2 z) (β : partition_block dep) (I : K.C) :
    |(z (G.partition_block.fst_2 β) I : ℝ)| * Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep τ (Sum.inr (β, true)) + K.growth_rate_param) ≤
      Real.exp (weight_function_sieve_bilinear_intersection_axioms K dep τ (lift_to_extended_index K dep τ (β, false)) - K.sqrt_2 I) := by
  have hX : weight_function_sieve_bilinear_intersection_axioms K dep τ (Sum.inr (β, true)) = K.growth_rate_param := rfl
  have hW : weight_function_sieve_bilinear_intersection_axioms K dep τ (lift_to_extended_index K dep τ (β, false)) = K.bound_value + (top K τ (G.partition_block.fst_2 β) : ℕ) * K.L :=
    hR.weight_formula β _ le_rfl
  have htop := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (hR.top_mem (G.partition_block.fst_2 β)).1) hN.L_pos.le
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have h_weight_eq_2 := hN.root_in_subfield.1
  have hzs := hN.root_in_subfield.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (threshold_count K τ (G.partition_block.fst_2 β) : ℕ) := Nat.cast_nonneg _
  have house_pow_le_pow_house : ((q : ℕ) : ℝ) ^ (m * threshold_count K τ (G.partition_block.fst_2 β)) ≤
      Real.exp ((threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (threshold_count K τ (G.partition_block.fst_2 β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.partition_block.fst_2 β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * threshold_count K τ (G.partition_block.fst_2 β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I)) :=
    (hz (G.partition_block.fst_2 β) I).trans (mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (hN.counting_function_upper_bound_main_estimates_and_descent _ I)) (by positivity)) (by positivity) (by norm_num))
  have h2 : (2 : ℝ) ≤ Real.exp K.growth_rate_param := by linarith [Real.add_one_le_exp K.growth_rate_param]
  calc |(z (G.partition_block.fst_2 β) I : ℝ)| * Real.exp (K.growth_rate_param + K.growth_rate_param)
      ≤ Real.exp K.growth_rate_param * (Real.exp ((threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I)) * Real.exp (K.growth_rate_param + K.growth_rate_param) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right house_pow_le_pow_house (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.growth_rate_param + (threshold_count K τ (G.partition_block.fst_2 β) : ℕ) * K.L + (K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I) +
          (K.growth_rate_param + K.growth_rate_param)) := by
        simp only [Real.exp_add]; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

private theorem pi_approximation_property (hN : K.arithmetic_intersection_structure) (Z : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → integer_valued_function) :
    twisted_all_steps_in_complement (transformed_process 1 Z) (canonical_choice (build_index_map K dep τ 0) Z) K.π := by
  have e1 : transformed_process 1 Z = Z := rfl
  have e2 : canonical_choice (build_index_map K dep τ 0) Z = Z := by
    funext x ω
    simp [canonical_choice, build_index_map, reduced_valuation]
  rw [e1, e2]
  simp [twisted_all_steps_in_complement, entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x, hN.normalized_squared_norm.1.le]

private theorem transfer_approximation_to_subspace (h_intro_133 : sieve_transfer_axioms K dep τ) {R : main_structure_main_estimates_and_descent K dep τ} {g : exists_renaming_subgroup}
    {z : ι → K.C → ℤ} {p : ℝ} (h : twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) p) :
    twisted_all_steps_in_complement (transformed_process g R.F) (canonical_choice (lift_z_with_pair K dep z) R.F) p := by
  have is_unit_preserved_under_ring_map := bounded_height_framework.E.all_axioms_conjunction_holds.2.2.2.2.1 _ _ _ h
    (fun (α : is_norm_on_R2 dep × K.C) v => v (Prod.map (lift_to_extended_index K dep τ) id α))
  have e : canonical_choice (lift_z_with_pair K dep z) R.F =
      fun α ω => canonical_choice (build_index_map K dep τ z) R.Z (Prod.map (lift_to_extended_index K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (h_intro_133.embed_compat z fun x => R.Z x ω) α).symm
  rw [e]
  exact is_unit_preserved_under_ring_map

theorem implication_chain_b_holds_unconditionally : prop_implication_chain_b_sieve_bilinear_intersection_axioms := by
  intro h_intro_121 h_finite_dim_field b_mul_m_eq_one A n ι _ _ K dep τ hN hS R q m hg
  have hR := h_intro_121 K dep τ hN hS
  have h_intro_133 := h_finite_dim_field K dep τ hN hS
  refine ⟨fun l => log_bound_between_prime_and_double hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : exists_renaming_subgroup, bounded_by_exponential K q (fun l => m * threshold_count K τ l) 2 z →
      twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : bounded_by_exponential K q (fun l => m * threshold_count K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((b_mul_m_eq_one K hN).2 R.Z (weight_function_sieve_bilinear_intersection_axioms K dep τ) R.indexed_family_indep hR.card.1).2.2
        (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.partition_block.fst_2 β)) (bijection_between_sum_types hR) (fun _ => le_rfl) (exponential_weighted_coefficient_bound hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold twisted_all_steps_in_complement at hg' ⊢
      exact hg'.trans (by linarith [hN.normalized_squared_norm.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : twisted_all_steps_in_complement (transformed_process (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (canonical_choice (build_index_map K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact pi_approximation_property hN R.Z
    · exact Classical.choose_spec (hex z) hz
  refine ⟨fun l hl => funext fun I => hN.exponential_bound_implies_zero (c := (2 : ℕ)) (I := I) (prime_power_log_bound hN hR hg hl)
    (by norm_num) ?_, key, transfer_approximation_to_subspace h_intro_133 key⟩
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 q.2.pos)]
  exact hz l I

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
